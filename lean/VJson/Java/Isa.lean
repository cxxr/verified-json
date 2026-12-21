import VJson.Machine
import VJson.Mem

/-
  A small part of Java, and its printer (TRUSTED).

  One method with `int` variables and arrays. An `Instr` is one assignment and a `Cond` one condition, both as the
  Java Language Specification defines them: `int` arithmetic wraps around, a `byte` is signed and widened to an `int`
  before anything is done with it, comparisons are signed, and an index is wrong if it is negative or not below the
  length. Java checks that itself, with an exception. `ok` says that it never has to.
-/

namespace VJson.Java

/-- `r0`–`r8`, then `v0`–`v7`. -/
abbrev Local := Fin 17

structure State where
  l : Local → BitVec 32
  /-- the elements of two `byte[]`, which are only read -/
  src : List Byte
  tab : List Byte
  /-- two `int[]` of the same length -/
  starts : Nat → BitVec 32
  stops : Nat → BitVec 32
  entries : Nat
  /-- a `byte[]` and its length -/
  dst : Nat → Byte
  room : Nat

inductive Instr where
  | const (d : Local) (imm : Nat)
  | copy (d a : Local)
  | addi (d : Local) (imm : Nat)
  | subi (d : Local) (imm : Nat)
  | add (d a : Local)
  | sub (d a : Local)
  | shl (d : Local) (k : Nat)
  | ushr (d : Local) (k : Nat)
  | andi (d : Local) (imm : Nat)
  /-- `d = src[i] & 0xFF` -/
  | src (d i : Local)
  | tab (d i : Local)
  | start (d k : Local)
  | stop (d k : Local)
  | setStart (k a : Local)
  | setStop (k a : Local)
  /-- `dst[j + off] = (byte) a` -/
  | setDst (j : Local) (off : Nat) (a : Local)

/-- Unsigned comparisons, made of signed ones. -/
inductive Cond where
  /-- `a + MIN < b + MIN` -/
  | lt (a b : Local)
  | lti (a : Local) (imm : Nat)
  | eqi (a : Local) (imm : Nat)

/-- `Integer.MIN_VALUE` -/
def minValue : BitVec 32 := .ofNat 32 (2 ^ 31)

def State.set (s : State) (d : Local) (v : BitVec 32) : State := { s with l := fun x => if x = d then v else s.l x }

/-- A `byte` as an `int`, and without its sign again. -/
def unsigned (b : Byte) : BitVec 32 := b.signExtend 32 &&& .ofNat 32 0xFF

def step : Instr → State → State
  | .const d imm, s => s.set d (.ofNat 32 imm)
  | .copy d a, s => s.set d (s.l a)
  | .addi d imm, s => s.set d (s.l d + .ofNat 32 imm)
  | .subi d imm, s => s.set d (s.l d - .ofNat 32 imm)
  | .add d a, s => s.set d (s.l d + s.l a)
  | .sub d a, s => s.set d (s.l d - s.l a)
  | .shl d k, s => s.set d (s.l d <<< (k % 32))
  | .ushr d k, s => s.set d (s.l d >>> (k % 32))
  | .andi d imm, s => s.set d (s.l d &&& .ofNat 32 imm)
  | .src d i, s => s.set d (unsigned (s.src.getD (s.l i).toNat 0))
  | .tab d i, s => s.set d (unsigned (s.tab.getD (s.l i).toNat 0))
  | .start d k, s => s.set d (s.starts (s.l k).toNat)
  | .stop d k, s => s.set d (s.stops (s.l k).toNat)
  | .setStart k a, s => { s with starts := fun x => if x = (s.l k).toNat then s.l a else s.starts x }
  | .setStop k a, s => { s with stops := fun x => if x = (s.l k).toNat then s.l a else s.stops x }
  | .setDst j off a, s => { s with dst := fun x => if x = (s.l j + .ofNat 32 off).toNat then (s.l a).setWidth 8 else s.dst x }

def test : Cond → State → Bool
  | .lt a b, s => (s.l a + minValue).slt (s.l b + minValue)
  | .lti a imm, s => (s.l a + minValue).slt (.ofNat 32 imm + minValue)
  | .eqi a imm, s => s.l a == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- The index is right, so there is no `ArrayIndexOutOfBoundsException`. -/
def Inside (i : BitVec 32) (length : Nat) : Prop := 0 ≤ i.toInt ∧ i.toInt < length

def ok : Instr → State → Prop
  | .src _ i, s => Inside (s.l i) s.src.length
  | .tab _ i, s => Inside (s.l i) s.tab.length
  | .start _ k, s | .stop _ k, s | .setStart k _, s | .setStop k _, s => Inside (s.l k) s.entries
  | .setDst j off _, s => Inside (s.l j + .ofNat 32 off) s.room
  | _, _ => True

abbrev P := Prog Instr Cond

/-! ## Printer -/

def name (x : Local) : String := if x.val < 9 then s!"r{x.val}" else s!"v{x.val - 9}"
def int (v : BitVec 32) : String := toString v.toInt

def printInstr : Instr → String
  | .const d imm => s!"{name d} = {int (.ofNat 32 imm)};"
  | .copy d a => s!"{name d} = {name a};"
  | .addi d imm => s!"{name d} += {int (.ofNat 32 imm)};"
  | .subi d imm => s!"{name d} -= {int (.ofNat 32 imm)};"
  | .add d a => s!"{name d} += {name a};"
  | .sub d a => s!"{name d} -= {name a};"
  | .shl d k => s!"{name d} <<= {k};"
  | .ushr d k => s!"{name d} >>>= {k};"
  | .andi d imm => s!"{name d} &= {int (.ofNat 32 imm)};"
  | .src d i => s!"{name d} = src[{name i}] & 0xFF;"
  | .tab d i => s!"{name d} = table[{name i}] & 0xFF;"
  | .start d k => s!"{name d} = start[{name k}];"
  | .stop d k => s!"{name d} = stop[{name k}];"
  | .setStart k a => s!"start[{name k}] = {name a};"
  | .setStop k a => s!"stop[{name k}] = {name a};"
  | .setDst j off a => s!"dst[{name j} + {off}] = (byte) {name a};"

def printCond : Cond → String
  | .lt a b => s!"{name a} + MIN < {name b} + MIN"
  | .lti a imm => s!"{name a} + MIN < {int (.ofNat 32 imm + minValue)}"
  | .eqi a imm => s!"{name a} == {int (.ofNat 32 imm)}"

def indent (l : String) : String := "  " ++ l

/-- `if` and `while` are Java's own. -/
def print : P → List String
  | .block is => is.map printInstr
  | .seq p q => print p ++ print q
  | .ite c p (.block []) => [s!"if ({printCond c}) \{"] ++ (print p).map indent ++ ["}"]
  | .ite c p q => [s!"if ({printCond c}) \{"] ++ (print p).map indent ++ ["} else {"] ++ (print q).map indent ++ ["}"]
  | .while c p => [s!"while ({printCond c}) \{"] ++ (print p).map indent ++ ["}"]

/-- A method. Every variable that is not in `params` starts as 0, since Java wants a value. The result is `r2`. -/
def method (comment head table : String) (params : List (Local × String)) (p : P) : List String :=
  let start (x : Local) := s!"{name x} = {((params.find? (·.1 = x)).map (·.2)).getD "0"}"
  ["", s!"/** {comment} */", head ++ " {", s!"  final byte[] table = {table};",
   "  int " ++ ", ".intercalate ((List.finRange 17).map start) ++ ";"] ++ (print p).map indent ++ ["  return r2;", "}"]

/-- A `byte[]`, as the characters of a string: three octal digits for each. -/
def bytes (l : List Byte) : String :=
  String.ofList (l.flatMap fun b => ['\\', digit (b.toNat / 64), digit (b.toNat / 8 % 8), digit (b.toNat % 8)])
where digit (n : Nat) : Char := .ofNat (48 + n)

end VJson.Java
