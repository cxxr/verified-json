import VJson.Machine
import VJson.Spec

/-!
  Turning structured programs into assembly text, shared by the assembly
  targets (TRUSTED). Labels are `L<function>_<n>`.
-/

namespace VJson.Print

structure PState where
  next : Nat := 0
  text : List String := []

abbrev Gen := StateM PState

def fresh (pfx : String) : Gen String := do
  let s ← get; set { s with next := s.next + 1 }; pure s!"L{pfx}_{s.next}"

def emit (ls : List String) : Gen Unit := modify fun s => { s with text := ls.reverse ++ s.text }

/-- How a target spells an instruction, a jump, and a branch taken when a condition holds or fails. -/
structure Printer (I C : Type) where
  jump : String
  instr : I → List String
  branchIf : C → String → List String
  branchUnless : C → String → List String

variable {I C : Type} (p : Printer I C) (pfx : String)

def indent (l : String) : String := "    " ++ l
def code (ls : List String) : Gen Unit := emit (ls.map indent)

def isEmpty : Prog I C → Bool
  | .block [] => true
  | _ => false

def prog : Prog I C → Gen Unit
  | .block is => is.forM fun i => code (p.instr i)
  | .seq a b => do prog a; prog b
  | .ite c a b => do
      let other ← fresh pfx
      code (p.branchUnless c other); prog a
      if isEmpty b then emit [s!"{other}:"]
      else
        let done ← fresh pfx
        code [s!"{p.jump} {done}"]; emit [s!"{other}:"]; prog b; emit [s!"{done}:"]
  | .while c b => do
      let body ← fresh pfx; let test ← fresh pfx
      code [s!"{p.jump} {test}"]; emit [".p2align 4", s!"{body}:"]; prog b
      emit [s!"{test}:"]; code (p.branchIf c body)

def hexByte (b : Byte) : List Char := '0' :: 'x' :: Nat.toDigits 16 b.toNat

def rows (l : List Byte) : Nat → List (List Byte)
  | 0 => []
  | n + 1 => if l.isEmpty then [] else l.take 16 :: rows (l.drop 16) n

def table (label : String) (l : List Byte) : List String :=
  [".p2align 6", s!"{label}:"] ++ (rows l l.length).map fun r => ".byte " ++ String.ofList (", ".toList.intercalate (r.map hexByte))

/-- The lines of one function followed by its table. Only the C entry points call it, so its
    symbol stays inside the library. `Ltable_<name>` labels the table. `landing`
    marks the entry as a valid target of an indirect call. It does nothing
    else, and is not part of the program that is proven. -/
def function (name : String) (ret : String) (body : Prog I C) (tab : List Byte) (landing : List String := []) : List String :=
  [".text", ".p2align 4", s!".globl SYM({name})", s!"HIDDEN({name})", s!"FUNCTION({name})", s!"SYM({name}):"] ++ landing.map indent ++
    ((prog p name body).run {}).2.text.reverse ++ [indent ret] ++ table s!"Ltable_{name}" tab ++ [""]

end VJson.Print
