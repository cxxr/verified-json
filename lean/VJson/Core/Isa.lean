import VJson.Machine
import VJson.Lanes

/-!
  A small portable instruction set (untrusted: each target's translation of it
  is proven against that target's own model).

  Registers are 32 bits. There are no pointers. Instructions name one of three
  memories: the input bytes, a read-only table and the output bytes. Every
  access must be in bounds.
-/

namespace VJson

/-- Four bytes at `a`, least significant first. -/
def rd32 (m : Nat → Byte) (a : Nat) : BitVec 32 := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

def wr8 (m : Nat → Byte) (a : Nat) (v : BitVec 32) : Nat → Byte :=
  fun x => if x = a then v.setWidth 8 else m x

def wr32 (m : Nat → Byte) (a : Nat) (v : BitVec 32) : Nat → Byte := fun x =>
  if x = a then v.extractLsb' 0 8 else if x = a + 1 then v.extractLsb' 8 8
  else if x = a + 2 then v.extractLsb' 16 8 else if x = a + 3 then v.extractLsb' 24 8 else m x

namespace Core

abbrev Reg := Fin 9
/-- Extra storage for values that are not needed all the time. -/
abbrev Var := Fin 8

structure State where
  r : Reg → BitVec 32
  v : Var → BitVec 32
  src : List Byte
  tab : List Byte
  /-- output memory, of which the first `size` bytes may be used -/
  out : Nat → Byte
  size : Nat

inductive Instr where
  | li (d : Reg) (imm : Nat)
  | mov (d a : Reg)
  | addi (d : Reg) (imm : Nat)
  | subi (d : Reg) (imm : Nat)
  | add (d a : Reg)
  | sub (d a : Reg)
  | shl (d : Reg) (k : Nat)
  | shr (d : Reg) (k : Nat)
  /-- keep the low `k` bits -/
  | low (d : Reg) (k : Nat)
  /-- `d := src[i]` -/
  | ldsrc (d i : Reg)
  /-- `d := tab[i]` -/
  | ldtab (d i : Reg)
  /-- `d := ` word `f` (0 or 1) of tape entry `k` -/
  | ldw (d k : Reg) (f : Fin 2)
  | stw (k : Reg) (f : Fin 2) (v : Reg)
  /-- `out[j + off] := ` low byte of `v` -/
  | stb (j : Reg) (off : Fin 4) (v : Reg)
  | ldv (d : Reg) (i : Var)
  | stv (i : Var) (a : Reg)
  /-- `d := ` how many of the 16 bytes from `src[i]` are ordinary before one that is not. Only for targets with vectors. -/
  | plain (d i : Reg)
  /-- Nothing, and nothing in the translation either. It only counts as a step, so that a program can say how long
      `plain` takes. -/
  | tick

inductive Cond where
  | lt (a b : Reg)
  | lti (a : Reg) (imm : Nat)
  | eqi (a : Reg) (imm : Nat)

def State.set (s : State) (d : Reg) (v : BitVec 32) : State :=
  { s with r := fun x => if x = d then v else s.r x }

def State.setV (s : State) (i : Var) (x : BitVec 32) : State :=
  { s with v := fun j => if j = i then x else s.v j }

def step : Instr → State → State
  | .li d imm, s => s.set d (.ofNat 32 imm)
  | .mov d a, s => s.set d (s.r a)
  | .addi d imm, s => s.set d (s.r d + .ofNat 32 imm)
  | .subi d imm, s => s.set d (s.r d - .ofNat 32 imm)
  | .add d a, s => s.set d (s.r d + s.r a)
  | .sub d a, s => s.set d (s.r d - s.r a)
  | .shl d k, s => s.set d (s.r d <<< k)
  | .shr d k, s => s.set d (s.r d >>> k)
  | .low d k, s => s.set d (s.r d &&& .ofNat 32 (2 ^ k - 1))
  | .ldsrc d i, s => s.set d ((s.src.getD (s.r i).toNat 0).setWidth 32)
  | .ldtab d i, s => s.set d ((s.tab.getD (s.r i).toNat 0).setWidth 32)
  | .ldw d k f, s => s.set d (rd32 s.out (8 * (s.r k).toNat + 4 * f.val))
  | .stw k f v, s => { s with out := wr32 s.out (8 * (s.r k).toNat + 4 * f.val) (s.r v) }
  | .stb j off v, s => { s with out := wr8 s.out ((s.r j).toNat + off.val) (s.r v) }
  | .ldv d i, s => s.set d (s.v i)
  | .stv i a, s => s.setV i (s.r a)
  | .plain d i, s => s.set d (.ofNat 32 (run (fun k => plainByte (s.src.getD ((s.r i).toNat + k) 0)) 16))
  | .tick, s => s

def test : Cond → State → Bool
  | .lt a b, s => decide (s.r a < s.r b)
  | .lti a imm, s => decide (s.r a < .ofNat 32 imm)
  | .eqi a imm, s => s.r a == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- Every access stays inside its memory. -/
def ok : Instr → State → Prop
  | .ldsrc _ i, s => (s.r i).toNat < s.src.length
  | .ldtab _ i, s => (s.r i).toNat < s.tab.length
  | .ldw _ k _, s | .stw k _ _, s => 8 * (s.r k).toNat + 8 ≤ s.size
  | .stb j off _, s => (s.r j).toNat + off.val < s.size
  | .plain _ i, s => (s.r i).toNat + 16 ≤ s.src.length
  | _, _ => True

/-- How many instructions this may become, in units of what the other instructions may. -/
def cost : Instr → Nat
  | .plain .. => 19
  | .tick => 0
  | _ => 1

/-- Whether an instruction exists on targets without vectors. -/
def scalar : Instr → Bool
  | .plain .. => false
  | _ => true

abbrev P := Prog Instr Cond

end Core
end VJson
