import VJson.Machine
import VJson.Mem
import VJson.Vec

/-
  WebAssembly subset model, text printer and binary encoder (TRUSTED).

  WebAssembly is a stack machine. Each `Instr` here is one complete statement:
  a few pushes, an operation, and a pop into a local or a store. Nothing is
  left on the stack in between.

  An address is a 32-bit sum plus a constant offset that is added without
  wrapping. `ok` bounds that exact sum, so it cannot wrap in `step` either.
  The engine also traps on any access outside the module's memory.
-/

namespace VJson.Wasm

/-- The `i32` locals. They come first. -/
abbrev Local := Fin 20
/-- The `v128` locals, which come after them. -/
abbrev VLocal := Fin 2

structure State where
  l : Local → BitVec 32
  q : VLocal → Vec
  mem : Mem 32
  /-- where the module placed this function's table -/
  table : BitVec 32
  /-- Current extent of linear memory in 64 KiB pages. -/
  pages : Nat

inductive Op | add | sub | and | shl | shr
  deriving DecidableEq

inductive Instr where
  | const (d : Local) (imm : Nat)
  | copy (d a : Local)
  /-- `d := a op b` -/
  | op (o : Op) (d a b : Local)
  /-- `d := a op imm` -/
  | opi (o : Op) (d a : Local) (imm : Nat)
  /-- `d := ` address of the table -/
  | tableAt (d : Local)
  /-- `d := byte [b + i]` -/
  | loadb (d b i : Local)
  /-- `d := word [b + (i << 3) + off]` -/
  | load (d b i : Local) (off : Nat)
  /-- `word [b + (i << 3) + off] := v` -/
  | store (b i : Local) (off : Nat) (v : Local)
  /-- `byte [b + i + off] := v` -/
  | storeb (b i : Local) (off : Nat) (v : Local)
  /-- `d := 16 bytes [b + i]`, from any address -/
  | vload (d : VLocal) (b i : Local)
  /-- `d := ` lanes of `a` greater than `imm`, as signed bytes -/
  | vgt (d a : VLocal) (imm : Nat)
  /-- `d := d` without the lanes of `a` that equal `imm` -/
  | vdrop (d a : VLocal) (imm : Nat)
  /-- `d := ` the top bits of the lanes of `v` -/
  | bitmask (d : Local) (v : VLocal)
  /-- `d := ` the position of the lowest set bit of `a`, or 32 -/
  | ctz (d a : Local)

/-- Unsigned comparisons. -/
inductive Cond where
  | lt (a b : Local)
  | lti (a : Local) (imm : Nat)
  | eqi (a : Local) (imm : Nat)
  /-- Does a byte buffer or an eight-byte entry array exceed current linear memory? -/
  | pastEnd (base count : Local) (tape : Bool)

def State.set (s : State) (d : Local) (v : BitVec 32) : State := { s with l := fun x => if x = d then v else s.l x }
def State.setQ (s : State) (d : VLocal) (v : Vec) : State := { s with q := fun x => if x = d then v else s.q x }

/-- Shifts use their count modulo 32. -/
def Op.eval : Op → BitVec 32 → BitVec 32 → BitVec 32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .shl, a, b => a <<< (b.toNat % 32)
  | .shr, a, b => a >>> (b.toNat % 32)

def step : Instr → State → State
  | .const d imm, s => s.set d (.ofNat 32 imm)
  | .copy d a, s => s.set d (s.l a)
  | .op o d a b, s => s.set d (o.eval (s.l a) (s.l b))
  | .opi o d a imm, s => s.set d (o.eval (s.l a) (.ofNat 32 imm))
  | .tableAt d, s => s.set d s.table
  | .loadb d b i, s => s.set d ((s.mem (s.l b + s.l i)).setWidth 32)
  | .load d b i off, s => s.set d (s.mem.load32 (s.l b + s.l i <<< 3 + .ofNat 32 off))
  | .store b i off v, s => { s with mem := s.mem.store32 (s.l b + s.l i <<< 3 + .ofNat 32 off) (s.l v) }
  | .storeb b i off v, s => { s with mem := s.mem.store8 (s.l b + s.l i + .ofNat 32 off) ((s.l v).setWidth 8) }
  | .vload d b i, s => s.setQ d fun j => s.mem (s.l b + s.l i + .ofNat 32 j.val)
  | .vgt d a imm, s => s.setQ d (.mask fun j => (BitVec.ofNat 8 imm).slt (s.q a j))
  | .vdrop d a imm, s => s.setQ d fun j => s.q d j &&& ~~~(Vec.mask (fun j => s.q a j == .ofNat 8 imm) j)
  | .bitmask d v, s => s.set d (.ofNat 32 ((s.q v).topBits 16))
  | .ctz d a, s => s.set d (.ofNat 32 (lowestBit (s.l a)))

def test : Cond → State → Bool
  | .lt a b, s => decide (s.l a < s.l b)
  | .lti a imm, s => decide (s.l a < .ofNat 32 imm)
  | .eqi a imm, s => s.l a == .ofNat 32 imm
  | .pastEnd base count tape, s =>
    decide (s.pages * 65536 < (s.l base).toNat + (if tape then 8 else 1) * (s.l count).toNat)

abbrev isa : Isa := ⟨State, Instr, Cond, step, test⟩

def ok (L : Layout 32) : Instr → State → Prop
  | .loadb _ b i, s => L.CanRead (s.l b + s.l i).toNat 1
  | .load _ b i off, s => L.CanRead ((s.l b + s.l i <<< 3).toNat + off) 4
  | .store b i off _, s => L.CanWrite ((s.l b + s.l i <<< 3).toNat + off) 4
  | .storeb b i off _, s => L.CanWrite ((s.l b + s.l i).toNat + off) 1
  | .vload _ b i, s => L.Readable (s.l b + s.l i).toNat 16
  | _, _ => True

abbrev P := Prog Instr Cond

/-! ## Code -/

/-- One WebAssembly instruction, as text and as bytes. -/
structure Code where
  text : String
  bytes : List UInt8

def uleb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: uleb (n / 128)

/-- Signed encoding of the 32-bit value `n`. -/
def sleb (n : Int) : List UInt8 :=
  let low := (n % 128).toNat
  let rest := n / 128
  if (rest = 0 ∧ low < 64) ∨ (rest = -1 ∧ low ≥ 64) then [low.toUInt8] else (low + 128).toUInt8 :: sleb rest
termination_by n.natAbs

def signed (n : Nat) : Int := (BitVec.ofNat 32 n).toInt

def get (l : Local) : Code := ⟨s!"local.get {l.val}", 0x20 :: uleb l.val⟩
def set (l : Local) : Code := ⟨s!"local.set {l.val}", 0x21 :: uleb l.val⟩
def const (n : Nat) : Code := ⟨s!"i32.const {signed n}", 0x41 :: sleb (signed n)⟩

def getV (v : VLocal) : Code := ⟨s!"local.get {20 + v.val}", 0x20 :: uleb (20 + v.val)⟩
def setV (v : VLocal) : Code := ⟨s!"local.set {20 + v.val}", 0x21 :: uleb (20 + v.val)⟩
/-- A vector instruction has a prefix and its own number. -/
def simd (name : String) (number : Nat) (operands : List UInt8 := []) : Code := ⟨name, 0xFD :: uleb number ++ operands⟩
/-- The same byte in every lane. -/
def splat (imm : Nat) : Code := simd s!"v128.const i8x16{String.join (List.replicate 16 s!" {imm}")}" 12 (List.replicate 16 imm.toUInt8)

def opCode : Op → Code
  | .add => ⟨"i32.add", [0x6A]⟩
  | .sub => ⟨"i32.sub", [0x6B]⟩
  | .and => ⟨"i32.and", [0x71]⟩
  | .shl => ⟨"i32.shl", [0x74]⟩
  | .shr => ⟨"i32.shr_u", [0x76]⟩

/-- `align` is the logarithm of an alignment hint, which never changes the result. -/
def access (name : String) (opcode : UInt8) (align off : Nat) : Code :=
  ⟨s!"{name} offset={off} align={2 ^ align}", opcode :: uleb align ++ uleb off⟩

def instr (table : Nat) : Instr → List Code
  | .const d imm => [const imm, set d]
  | .copy d a => [get a, set d]
  | .op o d a b => [get a, get b, opCode o, set d]
  | .opi o d a imm => [get a, const imm, opCode o, set d]
  | .tableAt d => [const table, set d]
  | .loadb d b i => [get b, get i, opCode .add, access "i32.load8_u" 0x2D 0 0, set d]
  | .load d b i off => [get b, get i, const 3, opCode .shl, opCode .add, access "i32.load" 0x28 2 off, set d]
  | .store b i off v => [get b, get i, const 3, opCode .shl, opCode .add, get v, access "i32.store" 0x36 2 off]
  | .storeb b i off v => [get b, get i, opCode .add, get v, access "i32.store8" 0x3A 0 off]
  | .vload d b i => [get b, get i, opCode .add, simd "v128.load align=1" 0 [0, 0], setV d]
  | .vgt d a imm => [getV a, splat imm, simd "i8x16.gt_s" 39, setV d]
  | .vdrop d a imm => [getV d, getV a, splat imm, simd "i8x16.eq" 35, simd "v128.andnot" 79, setV d]
  | .bitmask d v => [getV v, simd "i8x16.bitmask" 100, set d]
  | .ctz d a => [get a, ⟨"i32.ctz", [0x68]⟩, set d]

def widen : Code := ⟨"i64.extend_i32_u", [0xAD]⟩

def cond : Cond → List Code
  | .lt a b => [get a, get b, ⟨"i32.lt_u", [0x49]⟩]
  | .lti a imm => [get a, const imm, ⟨"i32.lt_u", [0x49]⟩]
  | .eqi a imm => [get a, const imm, ⟨"i32.eq", [0x46]⟩]
  | .pastEnd base count tape =>
    -- Widen before scaling or adding. The exclusive end can legitimately be 2^32.
    [get base, widen, get count, widen] ++
    (if tape then [⟨"i64.const 3", [0x42, 3]⟩, ⟨"i64.shl", [0x86]⟩] else []) ++
    [⟨"i64.add", [0x7C]⟩, ⟨"memory.size", [0x3F, 0]⟩, widen, ⟨"i64.const 16", [0x42, 16]⟩,
     ⟨"i64.shl", [0x86]⟩, ⟨"i64.gt_u", [0x56]⟩]

def endCode : Code := ⟨"end", [0x0B]⟩

def prog (table : Nat) : P → List Code
  | .block is => is.flatMap (instr table)
  | .seq p q => prog table p ++ prog table q
  | .ite c p q => cond c ++ [⟨"if", [0x04, 0x40]⟩] ++ prog table p ++
      (match q with
       | .block [] => []
       | q => ⟨"else", [0x05]⟩ :: prog table q) ++ [endCode]
  -- `br 1` leaves the `if` and restarts the loop
  | .while c b => [⟨"loop", [0x03, 0x40]⟩] ++ cond c ++ [⟨"if", [0x04, 0x40]⟩] ++ prog table b ++
      [⟨"br 1", [0x0C, 1]⟩, endCode, endCode]

/-- An exported function with `params` parameters. Its result is local 0. -/
structure Func where
  name : String
  params : Nat
  body : P
  table : List Byte

def body (f : Func) (table : Nat) : List Code := prog table f.body ++ [get 0, endCode]

/-- Tables are placed one after another from address 0. -/
def tableOffsets : List Func → Nat → List (Func × Nat)
  | [], _ => []
  | f :: fs, a => (f, a) :: tableOffsets fs (a + f.table.length)

def vec (items : List (List UInt8)) : List UInt8 := uleb items.length ++ items.flatten
def section' (id : UInt8) (content : List UInt8) : List UInt8 := id :: uleb content.length ++ content
def name (s : String) : List UInt8 := uleb s.utf8ByteSize ++ s.toUTF8.toList
def i32 : UInt8 := 0x7F
def v128 : UInt8 := 0x7B

/-- The module: the types in use, the functions, one exported memory, and the tables as data. Only the model tests use
    other `code` than `body`. -/
def encodeModule (fs : List Func) (code : Func → Nat → List Code := body) : List UInt8 :=
  let placed := tableOffsets fs 0
  let types := (fs.map (·.params)).eraseDups
  let functions := placed.map fun (f, a) =>
    let c := vec [uleb (20 - f.params) ++ [i32], uleb 2 ++ [v128]] ++ (code f a).flatMap Code.bytes
    uleb c.length ++ c
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++
  section' 1 (vec (types.map fun params => 0x60 :: vec (List.replicate params [i32]) ++ vec [[i32]])) ++
  section' 3 (vec (fs.map fun f => uleb (types.idxOf f.params))) ++
  section' 5 (vec [0x00 :: uleb 1]) ++
  section' 7 (vec ((name "memory" ++ [0x02, 0x00]) :: fs.zipIdx.map fun (f, i) => name f.name ++ 0x00 :: uleb i)) ++
  section' 10 (vec functions) ++
  section' 11 (vec (placed.map fun (f, a) => 0x00 :: (const a).bytes ++ [0x0B] ++ uleb f.table.length ++
    f.table.map fun b => b.toNat.toUInt8))

def indent : List Code → Nat → List String
  | [], _ => []
  | c :: cs, d =>
    let here := if c.text == "end" || c.text == "else" then d - 1 else d
    let next := if c.text == "end" then d - 1 else if c.text == "if" || c.text == "loop" then d + 1 else d
    ("".pushn ' ' (2 * here) ++ c.text) :: indent cs next

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
def escaped (l : List Byte) : String :=
  String.join (l.map fun b => String.ofList ['\\', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- The same module as text, for reading. `make check-wat` checks that it assembles to the binary. -/
def printModule (fs : List Func) : String :=
  let placed := tableOffsets fs 0
  "\n".intercalate (
    [";; GENERATED by `lake exe emit` from the Lean sources. Do not edit.", "(module",
     "  (memory (export \"memory\") 1)"] ++
    placed.flatMap (fun (f, a) =>
      [s!"  (func (export \"{f.name}\") (param{String.join (List.replicate f.params " i32")}) (result i32)",
       s!"    (local{String.join (List.replicate (20 - f.params) " i32")} v128 v128)"] ++
      indent ((body f a).dropLast) 2 ++ ["  )"]) ++
    placed.map (fun (f, a) => s!"  (data (i32.const {a}) \"{escaped f.table}\")") ++ [")", ""])

end VJson.Wasm
