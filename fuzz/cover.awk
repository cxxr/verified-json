# Copies the AArch64 or x86-64 assembly, renames vjson_ to cover_, and counts
# every basic block and every table entry read, in the sections where Clang keeps
# the counters of -fsanitize=fuzzer. libFuzzer then sees into the assembly as it
# does into C. The tables drive the parser, so their entries are its transitions.
#
# The counting changes registers that the generated code never uses, and the
# flags where nothing needs them, because each comparison comes right before its
# branch. Code that breaks either rule stops the build.
function fail(why) { print FILENAME ":" FNR ": " why > "/dev/stderr"; bad = 1; exit 1 }
function count(symbol, offset) {
  if (arm) {
    print "    adrp x16, PAGE(" symbol ", " offset ")\n    add x16, x16, LOW(" symbol ", " offset ")"
    print "    ldrb w17, [x16]\n    add w17, w17, #1\n    strb w17, [x16]"
  } else print "    inc byte ptr [rip + " symbol " + " offset "]"
}
function block() {
  print "Lcover_block_" blocks ":"
  count("Lcover_blocks", blocks++)
  if (arm) print "    adrp x16, PAGE(SYM(cover_steps), 0)\n    add x16, x16, LOW(SYM(cover_steps), 0)\n    ldr x17, [x16]\n    add x17, x17, #1\n    str x17, [x16]"
  else print "    inc qword ptr [rip + SYM(cover_steps)]"
  fresh = 0
}
function table_read(index_register) {
  if (arm) {
    print "    adrp x16, PAGE(Lcover_" table ", 0)\n    add x16, x16, LOW(Lcover_" table ", 0)\n    add x16, x16, " index_register ", uxtw"
    print "    ldrb w17, [x16]\n    add w17, w17, #1\n    strb w17, [x16]"
  } else print "    movq xmm15, r13\n    lea r13, [rip + Lcover_" table "]\n    inc byte ptr [r13 + " index_register "]\n    movq r13, xmm15"
}

BEGIN {
  blocks = 0
  print "#ifdef __APPLE__\n#define PAGE(x, n) x@PAGE+n\n#define LOW(x, n) x@PAGEOFF+n"
  print "#define COUNTERS .section __DATA,__sancov_cntrs\n#define PCS .section __DATA,__sancov_pcs"
  print "#else\n#define PAGE(x, n) x+n\n#define LOW(x, n) :lo12:x+n"
  print "#define COUNTERS .section __sancov_cntrs,\"aw\",%progbits\n#define PCS .section __sancov_pcs,\"aw\",%progbits\n#endif"
}
{ gsub(/vjson_/, "cover_") }
/^#if defined\(__aarch64__\)/ { arm = 1 }
/^#if defined\(__x86_64__\)/ { x86 = 1 }
/^#|^\/\/|^$/ { print; next }
/^Ltable_.*:$/ { table = substr($0, 1, length($0) - 1); tables[++ntables] = table; print; next }
/^\.byte/ { size[table] += NF - 1; print; next }
/^\./ { print; next }
/^(SYM\(.*\)|L[a-z0-9_]*):$/ { fresh = 1; last = ""; print; next }
/^[A-Z]+\(.*\)$/ { print; next }
!/^    / { fail("cannot read this line") }
/[xw]1[4-9]|xmm1[1-5]|r1[345]/ { fail("uses a register that should be free") }
{
  conditional = arm ? $1 ~ /^(b\.|cbn?z|tbn?z)/ : $1 ~ /^j/ && $1 != "jmp"
  if (conditional && last != "cmp") fail("branches without a comparison right before")
  if (fresh) block()
  if ($1 == "adr" || $1 == "lea") table = $1 == "adr" ? $3 : substr($5, 1, length($5) - 1)
  if (arm ? /\[x12, w[0-9]+, uxtw\]$/ : /\[r12 \+ r[a-z0-9]+\]$/) table_read(arm ? substr($4, 1, length($4) - 1) : substr($NF, 1, length($NF) - 1))
  else if (arm ? /\[x12/ : /\[r12/) fail("reads a table in an unknown way")
  print
  fresh = conditional
  last = $1
}
END {
  if (bad) exit 1
  if (!(arm || x86) || !blocks || !ntables) { print "cover.awk: nothing to count" > "/dev/stderr"; exit 1 }
  # One counter each, and in the same order the address it stands for.
  print ".data\n.p2align 3\n.globl SYM(cover_steps)\nSYM(cover_steps): .quad 0\nCOUNTERS\nLcover_blocks: .space " blocks
  for (i = 1; i <= ntables; i++) print "Lcover_" tables[i] ": .space " size[tables[i]]
  print "PCS\n.p2align 3"
  for (i = 0; i < blocks; i++) print ".quad Lcover_block_" i ", 0"
  for (i = 1; i <= ntables; i++) for (j = 0; j < size[tables[i]]; j++) print ".quad " tables[i] " + " j ", 0"
}
