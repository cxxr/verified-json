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

LIB_OBJS := $(BUILD)/asm.o $(BUILD)/dispatch.o

.PHONY: all shared test test-asan test-assembly bench model-vectors test-model test-model-wasm go-test sync-go check-go py-test ts-test sync-ts check-ts check-wat proofs asm check-asm clean
all: $(BUILD)/libvjson.a
shared: $(SHARED)

$(BUILD)/asm.o: $(ASM) | $(BUILD)
	$(CC) $(TARGET) -c $< -o $@
$(BUILD)/dispatch.o: src/dispatch.c include/vjson.h | $(BUILD)
	$(CC) $(TARGET) $(CFLAGS) $(PIC) -Iinclude -c $< -o $@
$(BUILD)/libvjson.a: $(LIB_OBJS)
	$(AR) rcs $@ $^
$(SHARED): $(LIB_OBJS)
	$(CC) $(TARGET) $(SHARED_FLAGS) -o $@ $^
$(BUILD)/test$(EXE): tests/test.c tests/ref.h $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -o $@ tests/test.c $(BUILD)/libvjson.a $(TEST_LDFLAGS)
$(BUILD)/bench$(EXE): bench/bench.c tests/ref.h $(BUILD)/libvjson.a
	$(CC) $(TARGET) $(CFLAGS) -Iinclude -Itests -o $@ bench/bench.c $(BUILD)/libvjson.a $(TEST_LDFLAGS)
$(BUILD):
	mkdir -p $@

test: $(BUILD)/test$(EXE) test-assembly
	$(RUN) $(BUILD)/test$(EXE)
test-assembly:
	CC="$(CC)" sh tests/assembly.sh
# Instrument the C code. The assembly is checked by guard pages either way.
test-asan: $(BUILD)/asm.o
	$(CC) $(TARGET) -g -O1 -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all \
	  -Iinclude -o $(BUILD)/test-asan tests/test.c src/dispatch.c $<
	VJSON_TEST_QUICK=1 $(RUN) $(BUILD)/test-asan
bench: $(BUILD)/bench$(EXE)
	$(RUN) $(BUILD)/bench$(EXE)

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
PY_EXT := python/vjson/_vjson$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_LINK := $(if $(filter Darwin,$(shell uname)),-bundle -undefined dynamic_lookup,-shared)
$(PY_EXT): python/vjson/_vjson.c include/vjson.h $(LIB_OBJS)
	$(CC) $(TARGET) $(CFLAGS) -fPIC $(PY_LINK) -Iinclude \
	  -I$(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("INCLUDEPY"))') \
	  -o $@ python/vjson/_vjson.c $(LIB_OBJS)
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

proofs:
	cd lean && lake build
asm:
	cd lean && lake build && lake exe emit ../asm
	$(MAKE) sync-go sync-ts
# Fails if the checked-in code is not what the proven Lean programs print.
check-asm:
	rm -rf build/asm-check
	cd lean && lake build && lake exe emit ../build/asm-check
	diff -r asm build/asm-check
clean:
	rm -rf build
