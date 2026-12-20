import VJson.Machine
import VJson.Mem
import VJson.Print

/-
  ARMv7-A (A32 encoding) subset model and printer (TRUSTED).

  `r` holds r0–r15 and `d` the VFP registers d0–d15, each as a low and a high
  word, which are also called s0–s31. `confined` rules out any use of sp, lr,
  pc and d8–d15.
-/

namespace VJson.Arm32

abbrev Reg := Fin 16

structure State where
  r : Reg → BitVec 32
  d : Fin 16 → BitVec 32 × BitVec 32
  mem : Mem 32
  /-- address of the function's table -/
  table : BitVec 32

inductive Instr where
  /-- `movw rd, #imm` -/
  | movi (d : Reg) (imm : Nat)
  | mov (d n : Reg)
  | addi (d n : Reg) (imm : Nat)
  | subi (d n : Reg) (imm : Nat)
  | add (d n m : Reg)
  | sub (d n m : Reg)
  | lsl (d n : Reg) (k : Nat)
  | lsr (d n : Reg) (k : Nat)
  /-- `and rd, rn, #(2^k - 1)` -/
  | low (d n : Reg) (k : Nat)
  /-- address of the table, relative to pc -/
  | adr (d : Reg)
  /-- `add rd, rn, rm, lsl #k` -/
  | lea (d n m : Reg) (k : Nat)
  /-- `ldrb rd, [rn, rm]` -/
  | ldrb (d n m : Reg)
  /-- `ldr rd, [rn, #off]` -/
  | ldr (d n : Reg) (off : Nat)
  /-- `str rt, [rn, #off]` -/
  | str (t n : Reg) (off : Nat)
  /-- `strb rt, [rn, #off]` -/
  | strb (t n : Reg) (off : Nat)
  /-- `vmov dd, rn, rm` -/
  | save (d : Fin 16) (n m : Reg)
  /-- `vmov rn, rm, dd` (`n ≠ m`) -/
  | restore (n m : Reg) (d : Fin 16)
  /-- `vmov s(2d + h), rn`: `h` picks the low or the high word of `d` -/
  | park (d : Fin 16) (h : Bool) (n : Reg)
  /-- `vmov rn, s(2d + h)` -/
  | fetch (n : Reg) (d : Fin 16) (h : Bool)

/-- Unsigned comparisons. -/
inductive Cond where
  | lt (n m : Reg)
  | lti (n : Reg) (imm : Nat)
  | eqi (n : Reg) (imm : Nat)

def State.set (s : State) (d : Reg) (v : BitVec 32) : State := { s with r := fun x => if x = d then v else s.r x }

def step : Instr → State → State
  | .movi d imm, s => s.set d (.ofNat 32 imm)
  | .mov d n, s => s.set d (s.r n)
  | .addi d n imm, s => s.set d (s.r n + .ofNat 32 imm)
  | .subi d n imm, s => s.set d (s.r n - .ofNat 32 imm)
  | .add d n m, s => s.set d (s.r n + s.r m)
  | .sub d n m, s => s.set d (s.r n - s.r m)
  | .lsl d n k, s => s.set d (s.r n <<< k)
  | .lsr d n k, s => s.set d (s.r n >>> k)
  | .low d n k, s => s.set d (s.r n &&& .ofNat 32 (2 ^ k - 1))
  | .adr d, s => s.set d s.table
  | .lea d n m k, s => s.set d (s.r n + s.r m <<< k)
  | .ldrb d n m, s => s.set d ((s.mem (s.r n + s.r m)).setWidth 32)
  | .ldr d n off, s => s.set d (s.mem.load32 (s.r n + .ofNat 32 off))
  | .str t n off, s => { s with mem := s.mem.store32 (s.r n + .ofNat 32 off) (s.r t) }
  | .strb t n off, s => { s with mem := s.mem.store8 (s.r n + .ofNat 32 off) ((s.r t).setWidth 8) }
  | .save d n m, s => { s with d := fun x => if x = d then (s.r n, s.r m) else s.d x }
  | .restore n m d, s => (s.set n (s.d d).1).set m (s.d d).2
  | .park d h n, s => { s with d := fun x => if x = d then (if h then ((s.d d).1, s.r n) else (s.r n, (s.d d).2)) else s.d x }
  | .fetch n d h, s => s.set n (if h then (s.d d).2 else (s.d d).1)

def test : Cond → State → Bool
  | .lt n m, s => decide (s.r n < s.r m)
  | .lti n imm, s => decide (s.r n < .ofNat 32 imm)
  | .eqi n imm, s => s.r n == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- The memory each instruction touches must be allowed. -/
def ok (L : Layout 32) : Instr → State → Prop
  | .ldrb _ n m, s => L.CanRead (s.r n + s.r m).toNat 1
  | .ldr _ n off, s => L.CanRead (s.r n + .ofNat 32 off).toNat 4
  | .str _ n off, s => L.CanWrite (s.r n + .ofNat 32 off).toNat 4
  | .strb _ n off, s => L.CanWrite (s.r n + .ofNat 32 off).toNat 1
  | _, _ => True

/-- sp, lr and pc may not be named, because reading or writing them does more
    than the model says, and neither may the callee-saved d8–d15. -/
def confined : Instr → Bool
  | .movi d _ | .adr d => d.val < 13
  | .mov d n | .addi d n _ | .subi d n _ | .lsl d n _ | .lsr d n _ | .low d n _ | .ldr d n _ | .str d n _ | .strb d n _ => d.val < 13 && n.val < 13
  | .add d n m | .sub d n m | .lea d n m _ | .ldrb d n m => d.val < 13 && n.val < 13 && m.val < 13
  | .save d n m => d.val < 8 && n.val < 13 && m.val < 13
  | .restore n m d => n.val < 13 && m.val < 13 && d.val < 8
  | .park d _ n => d.val < 8 && n.val < 13
  | .fetch n d _ => n.val < 13 && d.val < 8

def confinedCond : Cond → Bool
  | .lt n m => n.val < 13 && m.val < 13
  | .lti n _ | .eqi n _ => n.val < 13

/-- What every single step of a routine has to respect. -/
def safe (L : Layout 32) (i : Instr) (s : State) : Prop := ok L i s ∧ confined i = true

/-- An immediate operand is eight bits rotated right by an even amount. -/
def rotated (imm : Nat) : Bool :=
  (List.range 16).any fun i => let k := 2 * i; (imm % 2 ^ (32 - k)) * 2 ^ k + imm / 2 ^ (32 - k) < 256

def encodable : Instr → Bool
  | .movi _ imm => imm < 2 ^ 16
  | .addi _ _ imm | .subi _ _ imm => rotated imm
  | .lsl _ _ k => k < 32
  | .lsr _ _ k => 0 < k && k ≤ 32
  | .low _ _ k => k ≤ 8
  | .lea _ _ _ k => k < 32
  | .ldr _ _ off | .str _ _ off | .strb _ _ off => off < 2 ^ 12
  | .restore n m _ => n ≠ m
  | _ => true

def encodableCond : Cond → Bool
  | .lt .. => true
  | .lti _ imm | .eqi _ imm => rotated imm

abbrev P := Prog Instr Cond

/-! ## Printer -/

def r (x : Reg) : String := s!"r{x.val}"

def printInstr (table : String) : Instr → List String
  | .movi d imm => [s!"movw {r d}, #{imm}"]
  | .mov d n => [s!"mov {r d}, {r n}"]
  | .addi d n imm => [s!"add {r d}, {r n}, #{imm}"]
  | .subi d n imm => [s!"sub {r d}, {r n}, #{imm}"]
  | .add d n m => [s!"add {r d}, {r n}, {r m}"]
  | .sub d n m => [s!"sub {r d}, {r n}, {r m}"]
  | .lsl d n k => [s!"lsl {r d}, {r n}, #{k}"]
  | .lsr d n k => [s!"lsr {r d}, {r n}, #{k}"]
  | .low d n k => [s!"and {r d}, {r n}, #{2 ^ k - 1}"]
  -- pc reads as the address of the instruction plus 8
  | .adr d => [s!"movw {r d}, #:lower16:({table} - ({table}_pc + 8))", s!"movt {r d}, #:upper16:({table} - ({table}_pc + 8))",
      s!"{table}_pc:", s!"add {r d}, pc, {r d}"]
  | .lea d n m k => [s!"add {r d}, {r n}, {r m}, lsl #{k}"]
  | .ldrb d n m => [s!"ldrb {r d}, [{r n}, {r m}]"]
  | .ldr d n off => [s!"ldr {r d}, [{r n}, #{off}]"]
  | .str t n off => [s!"str {r t}, [{r n}, #{off}]"]
  | .strb t n off => [s!"strb {r t}, [{r n}, #{off}]"]
  | .save d n m => [s!"vmov d{d.val}, {r n}, {r m}"]
  | .restore n m d => [s!"vmov {r n}, {r m}, d{d.val}"]
  | .park d h n => [s!"vmov s{2 * d.val + h.toNat}, {r n}"]
  | .fetch n d h => [s!"vmov {r n}, s{2 * d.val + h.toNat}"]

def compare : Cond → String
  | .lt n m => s!"cmp {r n}, {r m}"
  | .lti n imm | .eqi n imm => s!"cmp {r n}, #{imm}"

def printer (table : String) : Print.Printer Instr Cond where
  jump := "b"
  instr := printInstr table
  branchIf c l := [compare c, match c with | .eqi .. => s!"beq {l}" | _ => s!"blo {l}"]
  branchUnless c l := [compare c, match c with | .eqi .. => s!"bne {l}" | _ => s!"bhs {l}"]

def printFunction (name : String) (p : P) (tab : List Byte) : List String :=
  Print.function (printer s!"Ltable_{name}") name "bx lr" p tab

end VJson.Arm32
