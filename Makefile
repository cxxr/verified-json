CC ?= cc
CFLAGS ?= -O2 -Wall -Wextra
ARCH ?= $(shell uname -m | sed 's/arm64/aarch64/')
BUILD := build/$(ARCH)
# Building for another Linux architecture uses its cross compiler and QEMU.
CROSS := $(if $(filter Linux,$(shell uname)),$(if $(filter $(ARCH),$(shell uname -m)),,1))
ifeq ($(ARCH),x86_64)
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch x86_64,)
  ifdef CROSS
    CC := x86_64-linux-gnu-gcc
    RUN ?= qemu-x86_64 -L /usr/x86_64-linux-gnu
  endif
else ifeq ($(ARCH),armv7)
  # ARMv7-A, A32, hard-float. Off an ARMv7 host, run under qemu-arm.
  CC := arm-linux-gnueabihf-gcc
  TARGET := -march=armv7-a -mfpu=vfpv3-d16 -mfloat-abi=hard
  RUN ?= $(if $(filter armv7%,$(shell uname -m)),,qemu-arm -L /usr/arm-linux-gnueabihf)
else ifeq ($(ARCH),i686)
  # 32-bit x86 Linux. Off an i686 host, run under qemu-i386.
  CC := i686-linux-gnu-gcc
  MODEL_FLAGS := -static -no-pie -fno-pic
  RUN ?= $(if $(filter i686 i386,$(shell uname -m)),,qemu-i386 -L /usr/i686-linux-gnu)
else
  TARGET := $(if $(filter Darwin,$(shell uname)),-arch arm64,)
  ifdef CROSS
    CC := aarch64-linux-gnu-gcc
    RUN ?= qemu-aarch64 -L /usr/aarch64-linux-gnu
  endif
endif
ASM := asm/$(ARCH).S

# Decided by the compiler, so MinGW cross builds work from any host.
WINDOWS := $(if $(findstring mingw,$(shell $(CC) -dumpmachine))$(findstring windows,$(shell $(CC) -dumpmachine)),1)
PIC := -fPIC
ifdef WINDOWS
  BUILD := build/windows-$(ARCH)
  TARGET :=
  PIC :=
  EXE := .exe
  TEST_LDFLAGS := -static
  SHARED := $(BUILD)/vjson.dll
  SHARED_FLAGS := -shared src/vjson.def -Wl,--out-implib,$(BUILD)/libvjson.dll.a
else ifeq ($(shell uname),Darwin)
  SHARED := $(BUILD)/libvjson.dylib
  SHARED_FLAGS := -dynamiclib -install_name @rpath/libvjson.dylib
else
  SHARED := $(BUILD)/libvjson.so
  SHARED_FLAGS := -shared -Wl,-soname,libvjson.so
endif

# One object without the note turns branch protection off for the whole program.
# GCC knows the option from version 8 on x86-64 and 9 on AArch64.
PROTECT_aarch64 := -mbranch-protection=standard
PROTECT_x86_64 := -fcf-protection=full
PROTECT := $(if $(filter Linux,$(shell uname)),$(if $(WINDOWS),,$(PROTECT_$(ARCH))))
PROTECT := $(if $(PROTECT),$(shell $(CC) $(PROTECT) -E -x c /dev/null >/dev/null 2>&1 && echo $(PROTECT)))

LIB_OBJS := $(BUILD)/asm.o $(BUILD)/dispatch.o

.PHONY: all shared test test-asan test-assembly bench fuzz fuzz-regress fuzz-packages fuzz-go fuzz-py fuzz-ts fuzz-compare fuzz-py-asan model-vectors test-model test-model-wasm go-test sync-go check-go py-test ts-test sync-ts check-ts java-test sync-java check-java test-model-java check-wat proofs asm check-asm clean
all: $(BUILD)/libvjson.a
shared: $(SHARED)

$(BUILD)/asm.o: $(ASM) | $(BUILD)
	$(CC) $(TARGET) -c $< -o $@
$(BUILD)/dispatch.o: src/dispatch.c include/vjson.h | $(BUILD)
	$(CC) $(TARGET) $(PROTECT) $(CFLAGS) $(PIC) -Iinclude -c $< -o $@
$(BUILD)/libvjson.a: $(LIB_OBJS)
	$(AR) rcs $@ $^
$(SHARED): $(LIB_OBJS)
	$(CC) $(TARGET) $(SHARED_FLAGS) -o $@ $^
$(BUILD)/test$(EXE): tests/test.c tests/ref.h $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ tests/test.c $(BUILD)/libvjson.a $(TEST_LDFLAGS)
$(BUILD)/changing: tests/changing.c $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -pthread -Iinclude -o $@ $^
$(BUILD)/registers: tests/registers.c tests/registers.S $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ $^
$(BUILD)/bench$(EXE): bench/bench.c tests/ref.h $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -Itests -o $@ bench/bench.c $(BUILD)/libvjson.a $(TEST_LDFLAGS)
$(BUILD):
	mkdir -p $@

# These two need POSIX threads and memory, and the System V calling convention.
POSIX_TESTS := $(if $(WINDOWS),,$(BUILD)/registers $(BUILD)/changing)
test: $(BUILD)/test$(EXE) $(POSIX_TESTS) test-assembly
	$(RUN) $(BUILD)/test$(EXE)
	$(foreach t,$(POSIX_TESTS),$(RUN) $(t) &&) true
test-assembly:
	CC="$(CC)" sh tests/assembly.sh
# Instrument the C code. The assembly is checked by guard pages either way.
# GCC 13.3 on AArch64 never frees the frames that this option allocates, which takes minutes.
test-asan: $(BUILD)/asm.o
	$(CC) $(TARGET) -g -O1 -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all \
	  -Iinclude -o $(BUILD)/test-asan tests/test.c src/dispatch.c $<
	VJSON_TEST_QUICK=1 ASAN_OPTIONS=detect_stack_use_after_return=0:$$ASAN_OPTIONS $(RUN) $(BUILD)/test-asan
bench: $(BUILD)/bench$(EXE)
	$(RUN) $(BUILD)/bench$(EXE)

# Fuzzing needs a Clang with libFuzzer, which Apple's is not. The C code is
# instrumented by the compiler and a second copy of the assembly by cover.awk.
# FUZZ_SECONDS is for each target. What it learns is kept in build/.
FUZZ_CC ?= $(firstword $(wildcard /opt/homebrew/opt/llvm/bin/clang /usr/local/opt/llvm/bin/clang) clang)
FUZZ_SECONDS ?= 60
FUZZ_TARGETS ?= parse unescape
FUZZ_FLAGS ?=
FUZZ := $(BUILD)/fuzz
FUZZ_SEEDS_parse := fuzz/corpus/parse
FUZZ_SEEDS_unescape := fuzz/corpus/unescape
FUZZ_SEEDS_simdjson = fuzz/corpus/parse $(wildcard $(FUZZ)/corpus/parse)
FUZZ_SANITIZE := -fsanitize=address,undefined -fno-sanitize-recover=all
FUZZ_HEADERS := fuzz/fuzz.h tests/ref.h include/vjson.h
$(FUZZ)/cover.S: $(ASM) fuzz/cover.awk | $(FUZZ)
	awk -f fuzz/cover.awk $(ASM) > $@ || { rm -f $@; exit 1; }
$(FUZZ)/cover.c: src/dispatch.c | $(FUZZ)
	sed 's/vjson_/cover_/g; s/cover_entry/vjson_entry/g' $< > $@
$(FUZZ)/parse $(FUZZ)/unescape: $(FUZZ)/%: fuzz/%.c fuzz/mutate.c $(FUZZ)/cover.S $(FUZZ)/cover.c src/dispatch.c $(ASM) $(FUZZ_HEADERS)
	$(FUZZ_CC) $(TARGET) -g -O2 -Wall -Wextra -fsanitize=fuzzer -fno-sanitize-coverage=trace-cmp $(FUZZ_SANITIZE) -DFUZZ_COVER -Iinclude \
	  -o $@ $(filter-out %.h,$^)
# Only on request: make fuzz FUZZ_TARGETS=simdjson. It must be installed.
$(FUZZ)/simdjson: fuzz/simdjson.cpp fuzz/mutate.c $(BUILD)/libvjson.a $(FUZZ_HEADERS) | $(FUZZ)
	$(FUZZ_CC) $(TARGET) -g -O1 -Wall -Wextra -fsanitize=fuzzer $(FUZZ_SANITIZE) -Iinclude $$(pkg-config --cflags simdjson) \
	  -o $@ $(filter-out %.h,$^) $$(pkg-config --libs simdjson)
fuzz: $(FUZZ_TARGETS:%=fuzz-%)
fuzz-%: $(FUZZ)/%
	mkdir -p $(FUZZ)/corpus/$* $(FUZZ)/found
	$< -max_total_time=$(FUZZ_SECONDS) -timeout=60 -len_control=0 -dict=fuzz/json.dict -print_final_stats=1 \
	  -artifact_prefix=$(FUZZ)/found/$*- $(FUZZ_FLAGS) $(FUZZ)/corpus/$* $(FUZZ_SEEDS_$*)
# The same checks without libFuzzer, on any target. FUZZ_ROUNDS adds that many
# mutations of each input, always the same ones.
FUZZ_ROUNDS ?= 0
$(FUZZ)/parse-replay $(FUZZ)/unescape-replay: $(FUZZ)/%-replay: fuzz/%.c fuzz/replay.c fuzz/mutate.c $(BUILD)/libvjson.a $(FUZZ_HEADERS) | $(FUZZ)
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ $(filter-out %.h,$^)
fuzz-regress: $(FUZZ)/parse-replay $(FUZZ)/unescape-replay
	$(RUN) $(FUZZ)/parse-replay $(FUZZ)/parse-failed $(FUZZ_ROUNDS) fuzz/corpus/parse/*
	$(RUN) $(FUZZ)/unescape-replay $(FUZZ)/unescape-failed $(FUZZ_ROUNDS) fuzz/corpus/unescape/*
$(FUZZ):
	mkdir -p $@

# Compare the Lean instruction models with a real processor. The vectors need
# Lean, but can be generated once and tested on other machines.
model-vectors:
	cd lean && lake build modeltest && lake exe modeltest ../build/model
$(BUILD)/model: tests/model.c tests/model.S build/model/$(ARCH).vec | $(BUILD)
	$(CC) $(TARGET) $(CFLAGS) $(MODEL_FLAGS) -Ibuild/model -DCASES='"$(ARCH)_cases.inc"' -o $@ tests/model.c tests/model.S
test-model: $(BUILD)/model
	$(RUN) $(BUILD)/model build/model/$(ARCH).vec build/model/$(ARCH).txt
test-model-wasm:
	node tests/model.mjs build/model

# Interpreted, and compiled by both of HotSpot's compilers.
test-model-java:
	mkdir -p build/model/java
	javac -d build/model/java build/model/Cases.java tests/Model.java
	java -Xint -cp build/model/java Model build/model
	java -Xcomp -XX:TieredStopAtLevel=1 -cp build/model/java Model build/model
	java -Xcomp -cp build/model/java Model build/model

GOARCH_x86_64 := amd64
GOARCH_aarch64 := arm64
GOARCH_armv7 := arm
GOARCH_i686 := 386
go-test: check-go
	cd go && $(if $(WINDOWS),GOOS=windows )CGO_ENABLED=1 GOARCH=$(GOARCH_$(ARCH)) GOARM=7 CC="$(CC) $(TARGET)" \
	  go test -count=1 $(if $(RUN),-exec "$(RUN)") ./...

# Go compiles only the files inside its package, so go/ holds copies.
GO_COPIES := include/vjson.h:go/vjson.h src/dispatch.c:go/dispatch.c \
  asm/aarch64.S:go/vjson_arm64.S asm/x86_64.S:go/vjson_amd64.S \
  asm/armv7.S:go/vjson_arm.S asm/i686.S:go/vjson_386.S
sync-go:
	$(foreach p,$(GO_COPIES),cp $(subst :, ,$(p)) &&) true
check-go:
	@$(foreach p,$(GO_COPIES),cmp $(subst :, ,$(p)) &&) true || \
	  { echo "go/ has stale copies: run make sync-go" >&2; exit 1; }

# Builds the CPython extension in place (no setuptools needed) and runs its tests.
PYTHON ?= python3
PY_EXT := python/verified_json/_verified_json$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_LINK := $(if $(filter Darwin,$(shell uname)),-bundle -undefined dynamic_lookup,-shared)
PY_INCLUDE = -I$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("INCLUDEPY"))')
$(PY_EXT): python/verified_json/_verified_json.c include/vjson.h $(LIB_OBJS)
	$(CC) $(TARGET) $(CFLAGS) -fPIC $(PY_LINK) -Iinclude $(PY_INCLUDE) -o $@ python/verified_json/_verified_json.c $(LIB_OBJS)
py-test: $(PY_EXT)
	cd python && $(RUN) $(PYTHON) -m unittest discover -s tests -v

# The TypeScript package carries the WebAssembly module as a base64 string, so
# it loads the same way in Node, in browsers and through bundlers.
define WASM_TS
printf '// GENERATED by `make sync-ts` from asm/vjson.wasm. Do not edit.\nexport const wasm: string =\n  "%s";\n' \
  "$$(base64 < asm/vjson.wasm | tr -d '\n')"
endef
sync-ts:
	$(WASM_TS) > typescript/src/wasm.ts
check-ts:
	@$(WASM_TS) | cmp - typescript/src/wasm.ts || \
	  { echo "typescript/src/wasm.ts is stale: run make sync-ts" >&2; exit 1; }
# Another assembler must turn the readable text into the same bytes. Needs wabt.
check-wat: | $(BUILD)
	wat2wasm asm/vjson.wat -o $(BUILD)/vjson.wasm
	cmp asm/vjson.wasm $(BUILD)/vjson.wasm
ts-test: check-ts
	cd typescript && npm test

# The generated class belongs into the Java package. Needs a JDK from 11 on and Maven.
JAVA := java/src/main/java/me/seancassidy/verifiedjson
sync-java:
	cp asm/Parser.java $(JAVA)/Parser.java
check-java:
	@cmp asm/Parser.java $(JAVA)/Parser.java || \
	  { echo "$(JAVA) has a stale copy: run make sync-java" >&2; exit 1; }
java-test: check-java
	cd java && mvn -q -B verify

# Fuzz each package against its language's own parser, then all of them against
# each other. FUZZ_SECONDS is the time for the target you call, so fuzz-packages
# shares it out. To repeat a failure, set FUZZ_ARGS as the report says.
FUZZ_ARGS ?= --seconds $(FUZZ_SECONDS)
fuzz-packages:
	$(MAKE) -k fuzz-go fuzz-py fuzz-ts fuzz-compare FUZZ_SECONDS=$$(($(FUZZ_SECONDS) / 4))
fuzz-go: check-go
	cd go && for target in FuzzParse FuzzDocument; do \
	  CGO_ENABLED=1 go test -run=- -fuzz=$$target -fuzzminimizetime=1x -fuzztime=$$(($(FUZZ_SECONDS) / 2 + 1))s . || exit 1; done
# The debug allocator notices writes past the end of a buffer.
fuzz-py: $(PY_EXT)
	PYTHONPATH=python PYTHONMALLOC=debug $(PYTHON) python/tests/fuzz.py $(FUZZ_ARGS)
fuzz-ts: check-ts
	node typescript/test/fuzz.ts $(FUZZ_ARGS)
fuzz-compare: check-go check-ts check-java $(PY_EXT)
	cd go && CGO_ENABLED=1 go build -o ../$(BUILD)/canon ./internal/canon
	mkdir -p build/java
	javac -d build/java $(JAVA)/*.java java/src/test/java/me/seancassidy/verifiedjson/Canon.java
	PYTHONPATH=python $(PYTHON) python/tests/compare.py $(BUILD)/canon build/java $(FUZZ_ARGS)
# Needs GCC on Linux. Python is not instrumented, so it must load the runtime first.
fuzz-py-asan: $(LIB_OBJS)
	mkdir -p $(BUILD)/asan/verified_json
	cp python/verified_json/__init__.py $(BUILD)/asan/verified_json/
	$(CC) -g -O1 -fPIC -shared -fsanitize=address,undefined -fno-sanitize-recover=all -Iinclude $(PY_INCLUDE) \
	  -o $(BUILD)/asan/verified_json/_verified_json.so python/verified_json/_verified_json.c $(LIB_OBJS)
	PYTHONPATH=$(BUILD)/asan PYTHONMALLOC=malloc ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:quarantine_size_mb=32 UBSAN_OPTIONS=abort_on_error=1 \
	  LD_PRELOAD=$$($(CC) -print-file-name=libasan.so) $(PYTHON) python/tests/fuzz.py $(FUZZ_ARGS)

proofs:
	cd lean && lake build
asm:
	cd lean && lake build && lake exe emit ../asm
	$(MAKE) sync-go sync-ts sync-java
# Fails if the checked-in code is not what the proven Lean programs print, both
# compiled and as computed by Lean's kernel, or a second run of the kernel does not
# accept the finished proofs. Lake would use a build product that someone checked in
# instead of the source.
check-asm:
	@! git ls-files -ci --exclude-standard | grep .
	rm -rf build/asm-check
	cd lean && lake build && lake exe emit ../build/asm-check
	diff -r asm build/asm-check
	cd lean && lake env lean Shipped.lean && lake env leanchecker VJson Axioms
clean:
	rm -rf build
