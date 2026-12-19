/* int32_t call_with_regs(void (*fn)(void), const uintptr_t arg[4], const void *before, void *after)
   Loads the registers a callee must preserve from `before`, calls fn with the
   C convention and stores them to `after`. The layouts are in registers.c. */
#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif
#if defined(__x86_64__) || defined(__i386__)
.intel_syntax noprefix
#endif
#ifdef __arm__
.syntax unified
.arm
.fpu vfpv3-d16
#endif
.text
.p2align 4
.globl SYM(call_with_regs)
#ifdef __ELF__
.type call_with_regs, %function
#endif
SYM(call_with_regs):
#if defined(__aarch64__)
  stp x29, x30, [sp, #-176]!
  stp x19, x20, [sp, #16]
  stp x21, x22, [sp, #32]
  stp x23, x24, [sp, #48]
  stp x25, x26, [sp, #64]
  stp x27, x28, [sp, #80]
  stp d8, d9, [sp, #96]
  stp d10, d11, [sp, #112]
  stp d12, d13, [sp, #128]
  stp d14, d15, [sp, #144]
  str x3, [sp, #160]
  mov x9, x0
  mov x10, x1
  ldp x19, x20, [x2, #0]
  ldp x21, x22, [x2, #16]
  ldp x23, x24, [x2, #32]
  ldp x25, x26, [x2, #48]
  ldp x27, x28, [x2, #64]
  ldp d8, d9, [x2, #80]
  ldp d10, d11, [x2, #96]
  ldp d12, d13, [x2, #112]
  ldp d14, d15, [x2, #128]
  ldr x29, [x2, #144]
  ldp x0, x1, [x10, #0]
  ldp x2, x3, [x10, #16]
  blr x9
  ldr x9, [sp, #160]
  stp x19, x20, [x9, #0]
  stp x21, x22, [x9, #16]
  stp x23, x24, [x9, #32]
  stp x25, x26, [x9, #48]
  stp x27, x28, [x9, #64]
  stp d8, d9, [x9, #80]
  stp d10, d11, [x9, #96]
  stp d12, d13, [x9, #112]
  stp d14, d15, [x9, #128]
  str x29, [x9, #144]
  ldp x19, x20, [sp, #16]
  ldp x21, x22, [sp, #32]
  ldp x23, x24, [sp, #48]
  ldp x25, x26, [sp, #64]
  ldp x27, x28, [sp, #80]
  ldp d8, d9, [sp, #96]
  ldp d10, d11, [sp, #112]
  ldp d12, d13, [sp, #128]
  ldp d14, d15, [sp, #144]
  ldp x29, x30, [sp], #176
  ret
#elif defined(__arm__)
  push {r3-r11, lr}
  vpush {d8-d15}
  mov r12, r0
  mov lr, r1
  ldm r2!, {r4-r11}
  vldm r2, {d8-d15}
  ldm lr, {r0-r3}
  blx r12
  ldr r12, [sp, #64]
  stm r12!, {r4-r11}
  vstm r12, {d8-d15}
  vpop {d8-d15}
  pop {r3-r11, pc}
#elif defined(__x86_64__)
  push rbx
  push rbp
  push r12
  push r13
  push r14
  push r15
  push rcx
  mov rax, rdi
  mov r10, rsi
  mov rbx, [rdx]
  mov rbp, [rdx + 8]
  mov r12, [rdx + 16]
  mov r13, [rdx + 24]
  mov r14, [rdx + 32]
  mov r15, [rdx + 40]
  mov rdi, [r10]
  mov rsi, [r10 + 8]
  mov rdx, [r10 + 16]
  mov rcx, [r10 + 24]
  call rax
  mov r11, [rsp]
  mov [r11], rbx
  mov [r11 + 8], rbp
  mov [r11 + 16], r12
  mov [r11 + 24], r13
  mov [r11 + 32], r14
  mov [r11 + 40], r15
  pop rcx
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbp
  pop rbx
  ret
#elif defined(__i386__)
  push ebx
  push ebp
  push esi
  push edi
  mov eax, [esp + 20]
  mov ecx, [esp + 24]
  mov edx, [esp + 28]
  sub esp, 12
  push dword ptr [ecx + 12]
  push dword ptr [ecx + 8]
  push dword ptr [ecx + 4]
  push dword ptr [ecx]
  mov ebx, [edx]
  mov ebp, [edx + 4]
  mov esi, [edx + 8]
  mov edi, [edx + 12]
  call eax
  mov ecx, [esp + 60]
  mov [ecx], ebx
  mov [ecx + 4], ebp
  mov [ecx + 8], esi
  mov [ecx + 12], edi
  add esp, 28
  pop edi
  pop esi
  pop ebp
  pop ebx
  ret
#endif
#ifdef __ELF__
.section .note.GNU-stack,"",%progbits
#endif
