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

# Use the host preprocessor so the negative tests need no cross toolchain.
endian_error='vjson requires little-endian'
for endian in __ARMEB__ __AARCH64EB__; do
  check_rejection "$endian_error" ${CC:-cc} -E -D"$endian" -Iinclude src/dispatch.c -o /dev/null
done
check_rejection "$endian_error" ${CC:-cc} -E -D__arm__ -D__ARMEB__ asm/armv7.S -o /dev/null
check_rejection "$endian_error" ${CC:-cc} -E -D__aarch64__ -D__AARCH64EB__ asm/aarch64.S -o /dev/null
check_rejection 'vjson does not support Windows' ${CC:-cc} -E -D_WIN32 -Iinclude src/dispatch.c -o /dev/null
