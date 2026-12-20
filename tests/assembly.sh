#!/bin/sh
# Unsupported targets must fail to build instead of misbehaving.
set -eu

check_rejection() {
  expected=$1
  shift
  if output=$("$@" 2>&1); then
    echo "accepted unsupported target with $*" >&2
    exit 1
  fi
  echo "$output" | grep -q "$expected" || {
    echo "$output" >&2
    exit 1
  }
}

# GCC and Clang accept different assembly, so try every file with Clang too.
# Nothing is run.
if ${CC:-cc} --version 2>/dev/null | grep -qi clang; then
  for target in aarch64:aarch64 armv7:armv7a-linux-gnueabihf i686:i686 x86_64:x86_64 aarch64:aarch64-w64-mingw32 x86_64:x86_64-w64-mingw32; do
    triple=${target#*:}
    case $triple in *-*) ;; *) triple=$triple-linux-gnu ;; esac
    ${CC:-cc} -target "$triple" -c "asm/${target%%:*}.S" -o /dev/null
  done
fi

# The linker makes every stack executable if one object does not say that it does
# not need that. The Python package links all four files, three of them empty.
if ${CC:-cc} --version 2>/dev/null | grep -qi clang; then linux='-target x86_64-linux-gnu'
elif ${CC:-cc} -dumpmachine | grep -q linux; then linux=
else linux=none; fi
if [ "$linux" != none ]; then
  object=$(mktemp "${TMPDIR:-/tmp}/vjson.XXXXXX")
  trap 'rm -f "$object"' EXIT
  for file in asm/*.S; do
    ${CC:-cc} $linux -c "$file" -o "$object"
    grep -q GNU-stack "$object" || { echo "$file does not say that it needs no executable stack" >&2; exit 1; }
  done

  # One object without this note turns branch protection and shadow stacks off for
  # the whole program, and with the note but no landing pads the program crashes.
  check_protection() {
    file=$1; pad=$2; note=$3; shift 3
    [ "$(grep -c '^SYM(.*):$' "$file")" = "$(grep -A1 '^SYM(.*):$' "$file" | grep -c "^    $pad")" ] ||
      { echo "a routine in $file has no landing pad" >&2; exit 1; }
    "$@" -c "$file" -o "$object"
    grep -q '\.note\.gnu\.property' "$object" && od -An -v -tx1 "$object" | tr -d ' \n' | grep -q "040000001000000005000000474e5500$note" ||
      { echo "$file does not say which protections it supports" >&2; exit 1; }
  }
  machine=$(${CC:-cc} $linux -dumpmachine)
  case $linux$machine in
    -target*) check_protection asm/aarch64.S 'hint #34' 000000c00400000007000000 ${CC:-cc} -target aarch64-linux-gnu
      check_protection asm/x86_64.S endbr64 020000c00400000003000000 ${CC:-cc} -target x86_64-linux-gnu ;;
    aarch64*) check_protection asm/aarch64.S 'hint #34' 000000c00400000007000000 ${CC:-cc} ;;
    x86_64*) check_protection asm/x86_64.S endbr64 020000c00400000003000000 ${CC:-cc} ;;
  esac
fi

# Use the host preprocessor so the negative tests need no cross toolchain.
endian_error='vjson requires little-endian'
for endian in __ARMEB__ __AARCH64EB__; do
  check_rejection "$endian_error" ${CC:-cc} -E -D"$endian" -Iinclude src/dispatch.c -o /dev/null
done
check_rejection "$endian_error" ${CC:-cc} -E -D__arm__ -D__ARMEB__ asm/armv7.S -o /dev/null
check_rejection "$endian_error" ${CC:-cc} -E -D__aarch64__ -D__AARCH64EB__ asm/aarch64.S -o /dev/null
check_rejection 'vjson requires VFP' ${CC:-cc} -E -U__x86_64__ -U__aarch64__ -U__ARM_FP -D__arm__ -Iinclude src/dispatch.c -o /dev/null
check_rejection 'vjson on Windows needs' ${CC:-cc} -E -D_WIN32 -U__x86_64__ -U__aarch64__ -Iinclude src/dispatch.c -o /dev/null
