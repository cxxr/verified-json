import VJson.Machine
import VJson.Mem
import VJson.Vec
import VJson.Print

/-
  x86-64 subset model and printer (TRUSTED).

  Registers are numbered as the hardware does: rax rcx rdx rbx rsp rbp rsi rdi
  r8–r15. Writing a 32-bit register clears the high half. Flags are not
  modeled: a comparison is always printed right before the branch that uses it.
-/

namespace VJson.X86

abbrev Reg := Fin 16

structure State where
  r : Reg → BitVec 64
  /-- xmm0–xmm15 -/
  q : Fin 16 → Vec
  mem : Mem 64
  /-- address of the function's table -/
  table : BitVec 64

inductive Instr where
  /-- `mov r32, imm` -/
  | movi (d : Reg) (imm : Nat)
  /-- `mov r32, r32` -/
  | mov (d n : Reg)
  | addi (d : Reg) (imm : Nat)
  | subi (d : Reg) (imm : Nat)
  | add (d n : Reg)
  | sub (d n : Reg)
  | shl (d : Reg) (k : Nat)
  | shr (d : Reg) (k : Nat)
  /-- `and r32, 2^k - 1` -/
  | low (d : Reg) (k : Nat)
  /-- `lea r64, [rip + table]` -/
  | lea (d : Reg)
  /-- `movzx r32, byte ptr [b + i]` -/
  | loadb (d b i : Reg)
  /-- `mov r32, dword ptr [b + 8*i + off]` -/
  | load (d b i : Reg) (off : Nat)
  /-- `mov dword ptr [b + 8*i + off], r32` -/
  | store (b i : Reg) (off : Nat) (n : Reg)
  /-- `mov byte ptr [b + i + off], r8` -/
  | storeb (b i : Reg) (off : Nat) (n : Reg)
  /-- `movq xmm, r64`, which clears the rest of the register -/
  | save (x : Fin 16) (n : Reg)
  /-- `movq r64, xmm` -/
  | restore (d : Reg) (x : Fin 16)
  /-- `movd xmm, r32`, which clears the rest of the register -/
  | park (x : Fin 16) (n : Reg)
  /-- `movd r32, xmm` -/
  | fetch (d : Reg) (x : Fin 16)
  /-- `movdqu xmm, [b + i]`, from any address -/
  | movdqu (x : Fin 16) (b i : Reg)
  /-- `movdqa xmm, xmm` -/
  | movdqa (d n : Fin 16)
  /-- `pshufd xmm, xmm, 0`: four copies of the lowest 4 bytes -/
  | splat (d n : Fin 16)
  /-- `pcmpgtb xmm, xmm`, of signed bytes -/
  | pcmpgtb (d n : Fin 16)
  /-- `pcmpeqb xmm, xmm` -/
  | pcmpeqb (d n : Fin 16)
  /-- `pandn xmm, xmm`, which inverts the first operand -/
  | pandn (d n : Fin 16)
  /-- `pmovmskb r32, xmm` -/
  | pmovmskb (d : Reg) (x : Fin 16)
  /-- `bsf r32, r32`, only for a number that is not 0 -/
  | bsf (d n : Reg)

/-- Unsigned comparisons of 32-bit registers. -/
inductive Cond where
  | lt (a b : Reg)
  | lti (a : Reg) (imm : Nat)
  | eqi (a : Reg) (imm : Nat)

def State.e (s : State) (n : Reg) : BitVec 32 := (s.r n).setWidth 32
def State.set (s : State) (d : Reg) (v : BitVec 64) : State := { s with r := fun x => if x = d then v else s.r x }
def State.set32 (s : State) (d : Reg) (v : BitVec 32) : State := s.set d (v.setWidth 64)
def State.setQ (s : State) (x : Fin 16) (v : Vec) : State := { s with q := fun y => if y = x then v else s.q y }

def step : Instr → State → State
  | .movi d imm, s => s.set32 d (.ofNat 32 imm)
  | .mov d n, s => s.set32 d (s.e n)
  | .addi d imm, s => s.set32 d (s.e d + .ofNat 32 imm)
  | .subi d imm, s => s.set32 d (s.e d - .ofNat 32 imm)
  | .add d n, s => s.set32 d (s.e d + s.e n)
  | .sub d n, s => s.set32 d (s.e d - s.e n)
  | .shl d k, s => s.set32 d (s.e d <<< k)
  | .shr d k, s => s.set32 d (s.e d >>> k)
  | .low d k, s => s.set32 d (s.e d &&& .ofNat 32 (2 ^ k - 1))
  | .lea d, s => s.set d s.table
  | .loadb d b i, s => s.set32 d ((s.mem (s.r b + s.r i)).setWidth 32)
  | .load d b i off, s => s.set32 d (s.mem.load32 (s.r b + s.r i <<< 3 + .ofNat 64 off))
  | .store b i off n, s => { s with mem := s.mem.store32 (s.r b + s.r i <<< 3 + .ofNat 64 off) (s.e n) }
  | .storeb b i off n, s => { s with mem := s.mem.store8 (s.r b + s.r i + .ofNat 64 off) ((s.e n).setWidth 8) }
  | .save x n, s => s.setQ x (.ofNat (s.r n).toNat)
  | .restore d x, s => s.set d (s.q x).low64
  | .park x n, s => s.setQ x (.ofNat (s.e n).toNat)
  | .fetch d x, s => s.set32 d (s.q x).low32
  | .movdqu x b i, s => s.setQ x fun j => s.mem (s.r b + s.r i + .ofNat 64 j.val)
  | .movdqa d n, s => s.setQ d (s.q n)
  | .splat d n, s => s.setQ d fun j => s.q n (.ofNat 16 (j.val % 4))
  | .pcmpgtb d n, s => s.setQ d (.mask fun j => (s.q n j).slt (s.q d j))
  | .pcmpeqb d n, s => s.setQ d (.mask fun j => s.q d j == s.q n j)
  | .pandn d n, s => s.setQ d fun j => ~~~(s.q d j) &&& s.q n j
  | .pmovmskb d x, s => s.set32 d (.ofNat 32 ((s.q x).topBits 16))
  | .bsf d n, s => s.set32 d (.ofNat 32 (lowestBit (s.e n)))

def test : Cond → State → Bool
  | .lt a b, s => decide (s.e a < s.e b)
  | .lti a imm, s => decide (s.e a < .ofNat 32 imm)
  | .eqi a imm, s => s.e a == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- The memory each instruction touches must be allowed. -/
def ok (L : Layout 64) : Instr → State → Prop
  | .loadb _ b i, s => L.CanRead (s.r b + s.r i).toNat 1
  | .load _ b i off, s => L.CanRead (s.r b + s.r i <<< 3 + .ofNat 64 off).toNat 4
  | .store b i off _, s => L.CanWrite (s.r b + s.r i <<< 3 + .ofNat 64 off).toNat 4
  | .storeb b i off _, s => L.CanWrite (s.r b + s.r i + .ofNat 64 off).toNat 1
  | .movdqu _ b i, s => L.Readable (s.r b + s.r i).toNat 16
  | .bsf _ n, s => s.e n ≠ 0
  | _, _ => True

/-- The general registers an instruction names. -/
def names : Instr → List Reg
  | .movi d _ | .addi d _ | .subi d _ | .shl d _ | .shr d _ | .low d _ | .lea d | .save _ d | .restore d _ | .park _ d | .fetch d _ | .pmovmskb d _ => [d]
  | .mov d n | .add d n | .sub d n | .bsf d n | .movdqu _ d n => [d, n]
  | .loadb d b i | .load d b i _ | .store b i _ d | .storeb b i _ d => [d, b, i]
  | .movdqa .. | .splat .. | .pcmpgtb .. | .pcmpeqb .. | .pandn .. => []

/-- rsp and r13–r15 may not be read or written, not even for a moment. The
    caller expects nothing of the vector registers. -/
def confined (i : Instr) : Bool := (names i).all fun r => r != 4 && r.val < 13

def confinedCond : Cond → Bool
  | .lt a b => a != 4 && a.val < 13 && b != 4 && b.val < 13
  | .lti a _ | .eqi a _ => a != 4 && a.val < 13

/-- What every single step of a routine has to respect. -/
def safe (L : Layout 64) (i : Instr) (s : State) : Prop := ok L i s ∧ confined i = true

/-- Immediates the encodings can hold, and no use of rsp as an index. -/
def encodable : Instr → Bool
  | .movi _ imm => imm < 2 ^ 32
  | .addi _ imm | .subi _ imm => imm < 2 ^ 31
  | .shl _ k | .shr _ k => k < 32
  | .low _ k => k < 32
  | .loadb _ _ i | .movdqu _ _ i => i ≠ 4
  | .load _ _ i off | .store _ i off _ | .storeb _ i off _ => i ≠ 4 && off < 2 ^ 31
  | _ => true

def encodableCond : Cond → Bool
  | .lt .. => true
  | .lti _ imm | .eqi _ imm => imm < 2 ^ 31

abbrev P := Prog Instr Cond

/-! ## Printer (Intel syntax) -/

def r64 (r : Reg) : String :=
  ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"].getD r.val ""
def r32 (r : Reg) : String :=
  ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"].getD r.val ""
def r8 (r : Reg) : String :=
  ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"].getD r.val ""

def printInstr (table : String) : Instr → List String
  | .movi d imm => [s!"mov {r32 d}, {imm}"]
  | .mov d n => [s!"mov {r32 d}, {r32 n}"]
  | .addi d imm => [s!"add {r32 d}, {imm}"]
  | .subi d imm => [s!"sub {r32 d}, {imm}"]
  | .add d n => [s!"add {r32 d}, {r32 n}"]
  | .sub d n => [s!"sub {r32 d}, {r32 n}"]
  | .shl d k => [s!"shl {r32 d}, {k}"]
  | .shr d k => [s!"shr {r32 d}, {k}"]
  | .low d k => [s!"and {r32 d}, {2 ^ k - 1}"]
  | .lea d => [s!"lea {r64 d}, [rip + {table}]"]
  | .loadb d b i => [s!"movzx {r32 d}, byte ptr [{r64 b} + {r64 i}]"]
  | .load d b i off => [s!"mov {r32 d}, dword ptr [{r64 b} + 8*{r64 i} + {off}]"]
  | .store b i off n => [s!"mov dword ptr [{r64 b} + 8*{r64 i} + {off}], {r32 n}"]
  | .storeb b i off n => [s!"mov byte ptr [{r64 b} + {r64 i} + {off}], {r8 n}"]
  | .save x n => [s!"movq xmm{x.val}, {r64 n}"]
  | .restore d x => [s!"movq {r64 d}, xmm{x.val}"]
  | .park x n => [s!"movd xmm{x.val}, {r32 n}"]
  | .fetch d x => [s!"movd {r32 d}, xmm{x.val}"]
  | .movdqu x b i => [s!"movdqu xmm{x.val}, xmmword ptr [{r64 b} + {r64 i}]"]
  | .movdqa d n => [s!"movdqa xmm{d.val}, xmm{n.val}"]
  | .splat d n => [s!"pshufd xmm{d.val}, xmm{n.val}, 0"]
  | .pcmpgtb d n => [s!"pcmpgtb xmm{d.val}, xmm{n.val}"]
  | .pcmpeqb d n => [s!"pcmpeqb xmm{d.val}, xmm{n.val}"]
  | .pandn d n => [s!"pandn xmm{d.val}, xmm{n.val}"]
  | .pmovmskb d x => [s!"pmovmskb {r32 d}, xmm{x.val}"]
  | .bsf d n => [s!"bsf {r32 d}, {r32 n}"]

def compare : Cond → String
  | .lt a b => s!"cmp {r32 a}, {r32 b}"
  | .lti a imm | .eqi a imm => s!"cmp {r32 a}, {imm}"

def printer (table : String) : Print.Printer Instr Cond where
  jump := "jmp"
  instr := printInstr table
  branchIf c l := [compare c, match c with | .eqi .. => s!"je {l}" | _ => s!"jb {l}"]
  branchUnless c l := [compare c, match c with | .eqi .. => s!"jne {l}" | _ => s!"jae {l}"]

def printFunction (name : String) (p : P) (tab : List Byte) : List String :=
  Print.function (printer s!"Ltable_{name}") name "ret" p tab ["endbr64"]

end VJson.X86
