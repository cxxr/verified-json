// Runs one instruction, comparison or program per case with chosen register
// contents. See tests/model.c and lean/ModelTest.lean, which writes the cases.
#ifdef __APPLE__
#define SYM(x) _##x
.macro TABLE_SECTION
.section __DATA,__const
.endm
#else
#define SYM(x) x
.macro TABLE_SECTION
.section .data.rel.ro,"aw"
.endm
#endif

#if defined(__aarch64__)
#define WORD .quad
// x28 holds the register array, x27 and x26 record the two branches.
.macro ENTER
  stp x29, x30, [sp, #-96]!
  stp x19, x20, [sp, #16]
  stp x21, x22, [sp, #32]
  stp x23, x24, [sp, #48]
  stp x25, x26, [sp, #64]
  stp x27, x28, [sp, #80]
  mov x28, x0
  ldp x0, x1, [x28, #0]
  ldp x2, x3, [x28, #16]
  ldp x4, x5, [x28, #32]
  ldp x6, x7, [x28, #48]
  ldp x8, x9, [x28, #64]
  ldp x10, x11, [x28, #80]
  ldp x12, x13, [x28, #96]
  ldp x14, x15, [x28, #112]
  ldp x16, x17, [x28, #128]
  .irp i, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26
  ldr q\i, [x28, #16 * \i]
  .endr
.endm
.macro LEAVE
  stp x0, x1, [x28, #0]
  stp x2, x3, [x28, #16]
  stp x4, x5, [x28, #32]
  stp x6, x7, [x28, #48]
  stp x8, x9, [x28, #64]
  stp x10, x11, [x28, #80]
  stp x12, x13, [x28, #96]
  stp x14, x15, [x28, #112]
  stp x16, x17, [x28, #128]
  .irp i, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26
  str q\i, [x28, #16 * \i]
  .endr
  str x27, [x28, #512]
  str x26, [x28, #520]
  ldp x19, x20, [sp, #16]
  ldp x21, x22, [sp, #32]
  ldp x23, x24, [sp, #48]
  ldp x25, x26, [sp, #64]
  ldp x27, x28, [sp, #80]
  ldp x29, x30, [sp], #96
  ret
.endm
.macro SET_IF value
  mov x27, #\value
.endm
.macro SET_UNLESS value
  mov x26, #\value
.endm

#elif defined(__x86_64__)
.intel_syntax noprefix
#define WORD .quad
// r15 holds the register array, r14 and r13 record the two branches.
.macro ENTER
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  mov r15, rdi
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13
  movdqu xmm\i, xmmword ptr [r15 + 256 + 16 * \i]
  .endr
  mov rax, [r15]
  mov rcx, [r15 + 8]
  mov rdx, [r15 + 16]
  mov rbx, [r15 + 24]
  mov rbp, [r15 + 40]
  mov rsi, [r15 + 48]
  mov rdi, [r15 + 56]
  mov r8, [r15 + 64]
  mov r9, [r15 + 72]
  mov r10, [r15 + 80]
  mov r11, [r15 + 88]
  mov r12, [r15 + 96]
.endm
.macro LEAVE
  mov [r15], rax
  mov [r15 + 8], rcx
  mov [r15 + 16], rdx
  mov [r15 + 24], rbx
  mov [r15 + 40], rbp
  mov [r15 + 48], rsi
  mov [r15 + 56], rdi
  mov [r15 + 64], r8
  mov [r15 + 72], r9
  mov [r15 + 80], r10
  mov [r15 + 88], r11
  mov [r15 + 96], r12
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13
  movdqu xmmword ptr [r15 + 256 + 16 * \i], xmm\i
  .endr
  mov [r15 + 512], r14
  mov [r15 + 520], r13
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbp
  pop rbx
  ret
.endm
.macro SET_IF value
  mov r14, \value
.endm
.macro SET_UNLESS value
  mov r13, \value
.endm

#elif defined(__arm__)
.syntax unified
.arm
.fpu vfp
#define WORD .long
// lr holds the register array. Conditions never use r10 and r11, which record the branches.
.macro ENTER
  push {r4-r11, lr}
  mov lr, r0
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7
  vldr d\i, [lr, #128 + 8 * \i]
  .endr
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12
  ldr r\i, [lr, #8 * \i]
  .endr
.endm
.macro LEAVE
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12
  str r\i, [lr, #8 * \i]
  .endr
  .irp i, 0, 1, 2, 3, 4, 5, 6, 7
  vstr d\i, [lr, #128 + 8 * \i]
  .endr
  pop {r4-r11, pc}
.endm
.macro SET_IF value
  mov r10, #\value
.endm
.macro SET_UNLESS value
  mov r11, #\value
.endm

#elif defined(__i386__)
.intel_syntax noprefix
#define WORD .long
// Every register belongs to the case, esp too, so everything else is at a fixed address.
.macro ENTER
  push ebp
  push ebx
  push esi
  push edi
  mov dword ptr [model_sp], esp
  mov eax, dword ptr [model_regs]
  mov ecx, dword ptr [model_regs + 8]
  mov edx, dword ptr [model_regs + 16]
  mov ebx, dword ptr [model_regs + 24]
  mov esp, dword ptr [model_regs + 32]
  mov ebp, dword ptr [model_regs + 40]
  mov esi, dword ptr [model_regs + 48]
  mov edi, dword ptr [model_regs + 56]
.endm
.macro LEAVE
  mov dword ptr [model_regs], eax
  mov dword ptr [model_regs + 8], ecx
  mov dword ptr [model_regs + 16], edx
  mov dword ptr [model_regs + 24], ebx
  mov dword ptr [model_regs + 32], esp
  mov dword ptr [model_regs + 40], ebp
  mov dword ptr [model_regs + 48], esi
  mov dword ptr [model_regs + 56], edi
  mov esp, dword ptr [model_sp]
  pop edi
  pop esi
  pop ebx
  pop ebp
  ret
.endm
.macro SET_IF value
  mov dword ptr [model_regs + 512], \value
.endm
.macro SET_UNLESS value
  mov dword ptr [model_regs + 520], \value
.endm
.bss
.p2align 3
model_sp: .long 0
.text
#endif

.macro NOT_TAKEN_IF
  SET_IF 0
.endm
.macro TAKEN_IF
  SET_IF 1
.endm
.macro NOT_TAKEN_UNLESS
  SET_UNLESS 0
.endm
.macro TAKEN_UNLESS
  SET_UNLESS 1
.endm

TABLE_SECTION
.globl SYM(model_cases)
.p2align 3
SYM(model_cases):
.text
.macro ENTRY function, table, here
  TABLE_SECTION
  WORD \function, \table, \here
  .text
.endm
#include CASES
#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
