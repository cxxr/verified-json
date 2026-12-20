import VJson.Machine
import VJson.Mem
import VJson.Vec
import VJson.Print

/-
  AArch64 subset model and printer (TRUSTED).

  `x` holds the 64-bit registers and `q` the vector registers v0–v31. An
  instruction that names a `w` register works on its low 32 bits and clears the
  high 32 when it writes one. One that writes less than a whole vector register
  clears the rest of it.
-/

namespace VJson.Arm

abbrev Reg := Fin 32

structure State where
  x : Reg → BitVec 64
  q : Fin 32 → Vec
  mem : Mem 64
  /-- address of the function's table -/
  table : BitVec 64

inductive Instr where
  /-- `mov wd, #imm` -/
  | movi (d : Reg) (imm : Nat)
  /-- `mov wd, wn` -/
  | mov (d n : Reg)
  /-- `add wd, wn, #imm` -/
  | addi (d n : Reg) (imm : Nat)
  /-- `sub wd, wn, #imm` -/
  | subi (d n : Reg) (imm : Nat)
  /-- `add wd, wn, wm` -/
  | add (d n m : Reg)
  /-- `sub wd, wn, wm` -/
  | sub (d n m : Reg)
  /-- `lsl wd, wn, #k` -/
  | lsl (d n : Reg) (k : Nat)
  /-- `lsr wd, wn, #k` -/
  | lsr (d n : Reg) (k : Nat)
  /-- `and wd, wn, #(2^k - 1)` -/
  | low (d n : Reg) (k : Nat)
  /-- `adr xd, table` -/
  | adr (d : Reg)
  /-- `add xd, xn, wm, uxtw #k` -/
  | lea (d n m : Reg) (k : Nat)
  /-- `ldrb wd, [xn, wm, uxtw]` -/
  | ldrb (d n m : Reg)
  /-- `ldr wd, [xn, #off]` -/
  | ldr (d n : Reg) (off : Nat)
  /-- `str wt, [xn, #off]` -/
  | str (t n : Reg) (off : Nat)
  /-- `strb wt, [xn, #off]` -/
  | strb (t n : Reg) (off : Nat)
  /-- `fmov sv, wn` -/
  | park (v : Fin 32) (n : Reg)
  /-- `fmov wd, sv` -/
  | fetch (d : Reg) (v : Fin 32)
  /-- `ldr qv, [xn, wm, uxtw]`, from any address -/
  | ldrq (v : Fin 32) (n m : Reg)
  /-- `movi vd.16b, #imm` -/
  | movb (d : Fin 32) (imm : Nat)
  /-- `cmgt vd.16b, vn.16b, vm.16b`, of signed bytes -/
  | cmgt (d n m : Fin 32)
  /-- `cmeq vd.16b, vn.16b, vm.16b` -/
  | cmeq (d n m : Fin 32)
  /-- `bic vd.16b, vn.16b, vm.16b` -/
  | bic (d n m : Fin 32)
  /-- `shrn vd.8b, vn.8h, #4`: each pair of bytes, as one number, without its lowest 4 bits and then cut to 8 -/
  | shrn (d n : Fin 32)
  /-- `fmov xd, dv` -/
  | fmovx (d : Reg) (v : Fin 32)
  /-- `add xd, xn, #imm` -/
  | addx (d n : Reg) (imm : Nat)
  /-- `rbit xd, xn` and `clz xd, xd`, which together find the lowest set bit -/
  | ctz (d n : Reg)

/-- Unsigned comparisons of `w` registers. -/
inductive Cond where
  | lt (n m : Reg)
  | lti (n : Reg) (imm : Nat)
  | eqi (n : Reg) (imm : Nat)

def State.w (s : State) (n : Reg) : BitVec 32 := (s.x n).setWidth 32
def State.setX (s : State) (d : Reg) (v : BitVec 64) : State := { s with x := fun r => if r = d then v else s.x r }
def State.setW (s : State) (d : Reg) (v : BitVec 32) : State := s.setX d (v.setWidth 64)

def State.setQ (s : State) (v : Fin 32) (x : Vec) : State := { s with q := fun u => if u = v then x else s.q u }

/-- Zero-extended index, shifted: the `uxtw #k` operand. -/
def State.index (s : State) (m : Reg) (k : Nat) : BitVec 64 := (s.w m).setWidth 64 <<< k

def step : Instr → State → State
  | .movi d imm, s => s.setW d (.ofNat 32 imm)
  | .mov d n, s => s.setW d (s.w n)
  | .addi d n imm, s => s.setW d (s.w n + .ofNat 32 imm)
  | .subi d n imm, s => s.setW d (s.w n - .ofNat 32 imm)
  | .add d n m, s => s.setW d (s.w n + s.w m)
  | .sub d n m, s => s.setW d (s.w n - s.w m)
  | .lsl d n k, s => s.setW d (s.w n <<< k)
  | .lsr d n k, s => s.setW d (s.w n >>> k)
  | .low d n k, s => s.setW d (s.w n &&& .ofNat 32 (2 ^ k - 1))
  | .adr d, s => s.setX d s.table
  | .lea d n m k, s => s.setX d (s.x n + s.index m k)
  | .ldrb d n m, s => s.setW d ((s.mem (s.x n + s.index m 0)).setWidth 32)
  | .ldr d n off, s => s.setW d (s.mem.load32 (s.x n + .ofNat 64 off))
  | .str t n off, s => { s with mem := s.mem.store32 (s.x n + .ofNat 64 off) (s.w t) }
  | .strb t n off, s => { s with mem := s.mem.store8 (s.x n + .ofNat 64 off) ((s.w t).setWidth 8) }
  | .park v n, s => s.setQ v (.ofNat (s.w n).toNat)
  | .fetch d v, s => s.setW d (s.q v).low32
  | .ldrq v n m, s => s.setQ v fun j => s.mem (s.x n + s.index m 0 + .ofNat 64 j.val)
  | .movb d imm, s => s.setQ d fun _ => .ofNat 8 imm
  | .cmgt d n m, s => s.setQ d (.mask fun j => (s.q m j).slt (s.q n j))
  | .cmeq d n m, s => s.setQ d (.mask fun j => s.q n j == s.q m j)
  | .bic d n m, s => s.setQ d fun j => s.q n j &&& ~~~(s.q m j)
  | .shrn d n, s => s.setQ d fun j => if j.val < 8 then ((s.q n (.ofNat 16 (2 * j.val + 1)) ++ s.q n (.ofNat 16 (2 * j.val))) >>> 4).setWidth 8 else 0
  | .fmovx d v, s => s.setX d (s.q v).low64
  | .addx d n imm, s => s.setX d (s.x n + .ofNat 64 imm)
  | .ctz d n, s => s.setX d (.ofNat 64 (lowestBit (s.x n)))

def test : Cond → State → Bool
  | .lt n m, s => decide (s.w n < s.w m)
  | .lti n imm, s => decide (s.w n < .ofNat 32 imm)
  | .eqi n imm, s => s.w n == .ofNat 32 imm

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

/-- The memory each instruction touches must be allowed. -/
def ok (L : Layout 64) : Instr → State → Prop
  | .ldrb _ n m, s => L.CanRead (s.x n + s.index m 0).toNat 1
  | .ldr _ n off, s => L.CanRead (s.x n + .ofNat 64 off).toNat 4
  | .str _ n off, s => L.CanWrite (s.x n + .ofNat 64 off).toNat 4
  | .strb _ n off, s => L.CanWrite (s.x n + .ofNat 64 off).toNat 1
  | .ldrq _ n m, s => L.Readable (s.x n + s.index m 0).toNat 16
  | _, _ => True

/-- The register an instruction writes. Number 31 would mean sp or xzr. -/
def dest : Instr → Option Reg
  | .movi d _ | .mov d _ | .addi d _ _ | .subi d _ _ | .add d _ _ | .sub d _ _ | .lsl d _ _ | .lsr d _ _
  | .low d _ _ | .adr d | .lea d _ _ _ | .ldrb d _ _ | .ldr d _ _ | .fetch d _ | .fmovx d _ | .addx d _ _ | .ctz d _ => some d
  | _ => none

/-- The general registers an instruction names. -/
def names : Instr → List Reg
  | .movi d _ | .adr d | .park _ d | .fetch d _ | .fmovx d _ => [d]
  | .mov d n | .addi d n _ | .subi d n _ | .lsl d n _ | .lsr d n _ | .low d n _ | .ldr d n _ | .str d n _ | .strb d n _
  | .addx d n _ | .ctz d n | .ldrq _ d n => [d, n]
  | .add d n m | .sub d n m | .lea d n m _ | .ldrb d n m => [d, n, m]
  | .movb .. | .cmgt .. | .cmeq .. | .bic .. | .shrn .. => []

/-- The vector registers an instruction names. -/
def vectors : Instr → List (Fin 32)
  | .park v _ | .fetch _ v | .ldrq v _ _ | .movb v _ | .fmovx _ v => [v]
  | .shrn d n => [d, n]
  | .cmgt d n m | .cmeq d n m | .bic d n m => [d, n, m]
  | _ => []

/-- Only x0–x17 may be read or written: not the platform register x18, the
    callee-saved x19–x28, the frame pointer, the link register or sp. Of the
    vector registers only v16–v31, which are all caller-saved. -/
def confined (i : Instr) : Bool := (names i).all (·.val < 18) && (vectors i).all (16 ≤ ·.val)

def confinedCond : Cond → Bool
  | .lt n m => n.val < 18 && m.val < 18
  | .lti n _ | .eqi n _ => n.val < 18

/-- What every single step of a routine has to respect. -/
def safe (L : Layout 64) (i : Instr) (s : State) : Prop := ok L i s ∧ confined i = true

/-- Immediates the encodings can hold. -/
def encodable : Instr → Bool
  | .movi _ imm => imm < 2 ^ 16
  | .addi _ _ imm | .subi _ _ imm | .addx _ _ imm => imm < 2 ^ 12
  | .movb _ imm => imm < 2 ^ 8
  | .lsl _ _ k | .lsr _ _ k => k < 32
  | .low _ _ k => 0 < k && k < 32
  | .lea _ _ _ k => k ≤ 4
  | .ldr _ _ off | .str _ _ off => off % 4 == 0 && off < 2 ^ 14
  | .strb _ _ off => off < 2 ^ 12
  | _ => true

def encodableCond : Cond → Bool
  | .lt .. => true
  | .lti _ imm | .eqi _ imm => imm < 2 ^ 12 || (imm % 2 ^ 12 == 0 && imm < 2 ^ 24)

abbrev P := Prog Instr Cond

/-! ## Printer -/

def w (r : Reg) : String := s!"w{r.val}"
def x (r : Reg) : String := s!"x{r.val}"
def b (v : Fin 32) : String := s!"v{v.val}.16b"

def printInstr (table : String) : Instr → List String
  | .movi d imm => [s!"mov {w d}, #{imm}"]
  | .mov d n => [s!"mov {w d}, {w n}"]
  | .addi d n imm => [s!"add {w d}, {w n}, #{imm}"]
  | .subi d n imm => [s!"sub {w d}, {w n}, #{imm}"]
  | .add d n m => [s!"add {w d}, {w n}, {w m}"]
  | .sub d n m => [s!"sub {w d}, {w n}, {w m}"]
  | .lsl d n k => [s!"lsl {w d}, {w n}, #{k}"]
  | .lsr d n k => [s!"lsr {w d}, {w n}, #{k}"]
  | .low d n k => [s!"and {w d}, {w n}, #{2 ^ k - 1}"]
  | .adr d => [s!"adr {x d}, {table}"]
  | .lea d n m k => [s!"add {x d}, {x n}, {w m}, uxtw #{k}"]
  | .ldrb d n m => [s!"ldrb {w d}, [{x n}, {w m}, uxtw]"]
  | .ldr d n off => [s!"ldr {w d}, [{x n}, #{off}]"]
  | .str t n off => [s!"str {w t}, [{x n}, #{off}]"]
  | .strb t n off => [s!"strb {w t}, [{x n}, #{off}]"]
  | .park v n => [s!"fmov s{v.val}, {w n}"]
  | .fetch d v => [s!"fmov {w d}, s{v.val}"]
  | .ldrq v n m => [s!"ldr q{v.val}, [{x n}, {w m}, uxtw]"]
  | .movb d imm => [s!"movi {b d}, #{imm}"]
  | .cmgt d n m => [s!"cmgt {b d}, {b n}, {b m}"]
  | .cmeq d n m => [s!"cmeq {b d}, {b n}, {b m}"]
  | .bic d n m => [s!"bic {b d}, {b n}, {b m}"]
  | .shrn d n => [s!"shrn v{d.val}.8b, v{n.val}.8h, #4"]
  | .fmovx d v => [s!"fmov {x d}, d{v.val}"]
  | .addx d n imm => [s!"add {x d}, {x n}, #{imm}"]
  | .ctz d n => [s!"rbit {x d}, {x n}", s!"clz {x d}, {x d}"]

def compare : Cond → String
  | .lt n m => s!"cmp {w n}, {w m}"
  | .lti n imm | .eqi n imm => s!"cmp {w n}, #{imm}"

def printer (table : String) : Print.Printer Instr Cond where
  jump := "b"
  instr := printInstr table
  branchIf c l := [compare c, match c with | .eqi .. => s!"b.eq {l}" | _ => s!"b.lo {l}"]
  branchUnless c l := [compare c, match c with | .eqi .. => s!"b.ne {l}" | _ => s!"b.hs {l}"]

def printFunction (name : String) (p : P) (tab : List Byte) : List String :=
  Print.function (printer s!"Ltable_{name}") name "ret" p tab ["hint #34"] -- bti c, for assemblers that do not know it

end VJson.Arm
