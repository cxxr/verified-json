import VJson.Machine
import VJson.Mem
import VJson.Print

/-
  32-bit x86 subset model and printer (TRUSTED). Integer instructions only,
  so it runs on every i686.

  Registers are numbered as the hardware does: eax ecx edx ebx esp ebp esi edi.
  Flags are not modeled: a comparison is always printed right before the
  branch that uses it.
-/

namespace VJson.X86_32

abbrev Reg := Fin 8

structure State where
  r : Reg → BitVec 32
  mem : Mem 32
  /-- address of the function's table -/
  table : BitVec 32
  /-- address of the instruction after the `call` that `getTable` prints -/
  here : BitVec 32

inductive Instr where
  | movi (d : Reg) (imm : Nat)
  | mov (d n : Reg)
  | addi (d : Reg) (imm : Nat)
  | subi (d : Reg) (imm : Nat)
  | add (d n : Reg)
  | sub (d n : Reg)
  | shl (d : Reg) (k : Nat)
  | shr (d : Reg) (k : Nat)
  /-- `and r32, 2^k - 1` -/
  | low (d : Reg) (k : Nat)
  /-- Position-independent table address: `call` the next instruction, `pop`
      the return address and add the distance to the table. The call writes
      the word just below the stack pointer. -/
  | getTable (d : Reg)
  /-- `lea d, [d + 8*i]` -/
  | lea (d i : Reg)
  /-- `movzx r32, byte ptr [b + i]` -/
  | loadb (d b i : Reg)
  /-- `mov r32, dword ptr [b + off]` -/
  | load (d b : Reg) (off : Nat)
  /-- `mov dword ptr [b + off], r32` -/
  | store (b : Reg) (off : Nat) (n : Reg)
  /-- `mov byte ptr [b + off], r8` -/
  | storeb (b : Reg) (off : Nat) (n : Reg)

/-- Unsigned comparisons. -/
inductive Cond where
  | lt (a b : Reg)
  | lti (a : Reg) (imm : Nat)
  | eqi (a : Reg) (imm : Nat)

def State.set (s : State) (d : Reg) (v : BitVec 32) : State := { s with r := fun x => if x = d then v else s.r x }

def step : Instr → State → State
  | .movi d imm, s => s.set d (.ofNat 32 imm)
  | .mov d n, s => s.set d (s.r n)
  | .addi d imm, s => s.set d (s.r d + .ofNat 32 imm)
  | .subi d imm, s => s.set d (s.r d - .ofNat 32 imm)
  | .add d n, s => s.set d (s.r d + s.r n)
  | .sub d n, s => s.set d (s.r d - s.r n)
  | .shl d k, s => s.set d (s.r d <<< k)
  | .shr d k, s => s.set d (s.r d >>> k)
  | .low d k, s => s.set d (s.r d &&& .ofNat 32 (2 ^ k - 1))
  | .getTable d, s => { s.set d s.table with mem := s.mem.store32 (s.r 4 - .ofNat 32 4) s.here }
  | .lea d i, s => s.set d (s.r d + s.r i <<< 3)
  | .loadb d b i, s => s.set d ((s.mem (s.r b + s.r i)).setWidth 32)
  | .load d b off, s => s.set d (s.mem.load32 (s.r b + .ofNat 32 off))
  | .store b off n, s => { s with mem := s.mem.store32 (s.r b + .ofNat 32 off) (s.r n) }
  | .storeb b off n, s => { s with mem := s.mem.store8 (s.r b + .ofNat 32 off) ((s.r n).setWidth 8) }

def test : Cond → State → Bool
  | .lt a b, s => decide (s.r a < s.r b)
  | .lti a imm, s => decide (s.r a < .ofNat 32 imm)
  | .eqi a imm, s => s.r a == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- A signal handler may overwrite whatever is below the stack pointer, so an
    access to the frame has to be at or above it. -/
def live (L : Layout 32) (s : State) (a k : Nat) : Prop := L.frame.Has a k → (s.r 4).toNat ≤ a

/-- The stack pointer never leaves the space between the bottom of the frame and the return address. -/
def inFrame (L : Layout 32) (d : Reg) (v : BitVec 32) : Prop :=
  d = 4 → L.frame.base.toNat ≤ v.toNat ∧ v.toNat ≤ L.frame.base.toNat + L.frame.size

/-- The memory each instruction touches must be allowed. `call` pushes and
    `pop` takes back one word below the stack pointer. -/
def ok (L : Layout 32) : Instr → State → Prop
  | .addi d imm, s => inFrame L d (s.r d + .ofNat 32 imm)
  | .subi d imm, s => inFrame L d (s.r d - .ofNat 32 imm)
  | .getTable _, s => L.CanWrite (s.r 4 - .ofNat 32 4).toNat 4
  | .loadb _ b i, s => L.CanRead (s.r b + s.r i).toNat 1 ∧ live L s (s.r b + s.r i).toNat 1
  | .load _ b off, s => L.CanRead (s.r b + .ofNat 32 off).toNat 4 ∧ live L s (s.r b + .ofNat 32 off).toNat 4
  | .store b off _, s => L.CanWrite (s.r b + .ofNat 32 off).toNat 4 ∧ live L s (s.r b + .ofNat 32 off).toNat 4
  | .storeb b off _, s => L.CanWrite (s.r b + .ofNat 32 off).toNat 1 ∧ live L s (s.r b + .ofNat 32 off).toNat 1
  | _, _ => True

/-- esp may only move by a constant, for which `ok` says how far, and be the
    base of an address. It is never copied. -/
def confined : Instr → Bool
  | .addi _ _ | .subi _ _ => true
  | .movi d _ | .shl d _ | .shr d _ | .low d _ | .getTable d | .load d _ _ | .store _ _ d | .storeb _ _ d => d != 4
  | .mov d n | .add d n | .sub d n | .lea d n => d != 4 && n != 4
  | .loadb d b i => d != 4 && b != 4 && i != 4

def confinedCond : Cond → Bool
  | .lt a b => a != 4 && b != 4
  | .lti a _ | .eqi a _ => a != 4

/-- What every single step of a routine has to respect. -/
def safe (L : Layout 32) (i : Instr) (s : State) : Prop := ok L i s ∧ confined i = true

/-- Only the first four registers have a low-byte name, and esp cannot be an index. -/
def encodable : Instr → Bool
  | .movi _ imm | .addi _ imm | .subi _ imm => imm < 2 ^ 32
  | .shl _ k | .shr _ k | .low _ k => k < 32
  | .lea _ i | .loadb _ _ i => i ≠ 4
  | .load _ _ off | .store _ off _ => off < 2 ^ 31
  | .storeb _ off n => off < 2 ^ 31 && n.val < 4
  | _ => true

def encodableCond : Cond → Bool
  | .lt .. => true
  | .lti _ imm | .eqi _ imm => imm < 2 ^ 32

abbrev P := Prog Instr Cond

/-! ## Printer (Intel syntax) -/

def r32 (r : Reg) : String := ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"].getD r.val ""
def r8 (r : Reg) : String := ["al", "cl", "dl", "bl"].getD r.val "no_byte_register"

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
  | .getTable d => [s!"call {table}_here", s!"{table}_here:", s!"pop {r32 d}",
      -- a named difference, because clang does not accept two symbols in one operand
      s!".set {table}_offset, {table} - {table}_here", s!"add {r32 d}, offset {table}_offset"]
  | .lea d i => [s!"lea {r32 d}, [{r32 d} + 8*{r32 i}]"]
  | .loadb d b i => [s!"movzx {r32 d}, byte ptr [{r32 b} + {r32 i}]"]
  | .load d b off => [s!"mov {r32 d}, dword ptr [{r32 b} + {off}]"]
  | .store b off n => [s!"mov dword ptr [{r32 b} + {off}], {r32 n}"]
  | .storeb b off n => [s!"mov byte ptr [{r32 b} + {off}], {r8 n}"]

def compare : Cond → String
  | .lt a b => s!"cmp {r32 a}, {r32 b}"
  | .lti a imm | .eqi a imm => s!"cmp {r32 a}, {imm}"

def printer (table : String) : Print.Printer Instr Cond where
  jump := "jmp"
  instr := printInstr table
  branchIf c l := [compare c, match c with | .eqi .. => s!"je {l}" | _ => s!"jb {l}"]
  branchUnless c l := [compare c, match c with | .eqi .. => s!"jne {l}" | _ => s!"jae {l}"]

def printFunction (name : String) (p : P) (tab : List Byte) : List String :=
  Print.function (printer s!"Ltable_{name}") name "ret" p tab

end VJson.X86_32
