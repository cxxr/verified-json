import Std.Data.HashSet
import VJson.Eval
import VJson.Arm.Code
import VJson.Arm32.Code
import VJson.X86.Code
import VJson.X86_32.Code
import VJson.Wasm.Code
import VJson.Java.Code

/-!
  Test vectors for the instruction models. For each target this writes the
  instructions as assembly and, for many random machine states, what the model
  says each one does. `tests/model.c`, `tests/model.mjs` and `tests/Model.java`
  run the real instructions and compare every register that a shipped program uses and every
  byte of memory.

  Covered: every distinct instruction and condition in the shipped programs,
  random variants of every kind of instruction, and random structured programs,
  which test how branches and loops are printed. The expected results come from
  `Isa.eval`, which is proven to agree with the semantics in the theorems.
-/

open VJson

abbrev Gen := StateM UInt64

def bits : Gen UInt64 := do
  let mut x ← get
  x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
  set x; pure (x * 0x2545F4914F6CDD1D)

def below (n : Nat) : Gen Nat := do pure (((← bits) >>> 11).toNat % n)
def pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := do pure xs[← below xs.size]!

/-- Random, small, or near an edge. -/
def word : Gen UInt64 := do
  match ← below 8 with
  | 0 => pure (← below 256).toUInt64
  | 1 => pick #[0, 1, 0x7F, 0x80, 0xFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF]
  | 2 => pure ((← bits) &&& 0xFFFFFFFF)
  | _ => bits

/-- Eight lanes, many of them near what the comparisons look for. -/
def lanes : Gen UInt64 := do
  let mut x : UInt64 := 0
  for _ in [0 : 8] do
    let b ← if (← below 4) == 0 then bits else pick #[0, 0x1E, 0x1F, 0x20, 0x21, 0x22, 0x23, 0x5B, 0x5C, 0x5D, 0x7F, 0x80, 0xFF]
    x := (x <<< 8) ||| (b &&& 0xFF)
  pure x

/-- A number with any count of zero bits at the end, or 0. -/
def zeros : Gen UInt64 := do
  let k ← below 65
  if k == 64 then pure 0 else pure (((← bits) ||| 1) <<< k.toUInt64)

/-- Memory the tests may touch: `size` bytes at `base`, inside a larger mapping. -/
def size : Nat := 256
/-- General registers come first, and vector registers from slot 32 on, in two slots each. -/
def slots : Nat := 64

/-- Stands for the address of the table, which only the linker knows. -/
def tableMark : UInt64 := 0x7AB1E0007AB1E000
/-- Stands for the return address that i686 `getTable` stores. Its bytes differ, so it cannot overlap itself. -/
def hereMark : UInt32 := 0x7D6C5B4E

def window {w : Nat} (base : Nat) : Layout w := { src := ⟨0, 0⟩, out := ⟨.ofNat w base, size⟩, tab := ⟨0, 0⟩ }

instance {w : Nat} (r : Region w) (a k : Nat) : Decidable (r.Has a k) := inferInstanceAs (Decidable (_ ∧ _))
instance {w : Nat} (L : Layout w) (a k : Nat) : Decidable (L.CanRead a k) := inferInstanceAs (Decidable ((_ → _) ∧ (_ ∨ (_ ∧ _) ∨ _ ∨ _ ∨ _)))
instance {w : Nat} (L : Layout w) (a k : Nat) : Decidable (L.Readable a k) := inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ _ ∨ _ ∨ _))
instance {w : Nat} (L : Layout w) (a k : Nat) : Decidable (L.CanWrite a k) := inferInstanceAs (Decidable ((_ → _) ∧ (_ ∨ _)))

/-- What the generator needs to know about a target. -/
structure Target (I C S : Type) where
  name : String
  isa : Isa := ⟨S, I, C, fun _ s => s, fun _ _ => false⟩
  step : I → S → S
  test : C → S → Bool
  allowed : I → S → Bool
  base : Nat
  /-- build a state from register slots and the memory window -/
  make : Array UInt64 → Array UInt8 → S
  regs : S → Array UInt64
  read : S → Nat → UInt8
  used : List I
  usedConds : List C
  instr : Gen I
  cond : Gen C
  /-- change the registers so that a memory operand falls in the window -/
  aim : I → Array UInt64 → Gen (Array UInt64)
  /-- the register a comparison looks at, and what it is compared with -/
  sides : C → Array UInt64 → Nat × UInt64
  /-- a loop of `n` turns around a body, using a register the body leaves alone -/
  loop : Nat → Prog I C → Prog I C
  /-- instructions the random programs may use -/
  plain : I → Bool

def programInstrs {I C : Type} : Prog I C → List I
  | .block is => is
  | .seq p q | .ite _ p q => programInstrs p ++ programInstrs q
  | .while _ b => programInstrs b
def programConds {I C : Type} : Prog I C → List C
  | .block _ => []
  | .seq p q => programConds p ++ programConds q
  | .ite c p q => c :: programConds p ++ programConds q
  | .while c b => c :: programConds b

inductive Case (I C : Type)
  | instr (i : I)
  | cond (c : C)
  | prog (p : Prog I C)

variable {I C S : Type}

def Target.eval (t : Target I C S) (p : Prog I C) (s : S) : Option S :=
  (Isa.eval ⟨S, I, C, t.step, t.test⟩ t.allowed 1000 p s).map (·.1)

instance : Inhabited (Prog I C) := ⟨.block []⟩

partial def Target.program (t : Target I C S) (depth : Nat) : Gen (Prog I C) := do
  let block : Gen (Prog I C) := do
    let mut is := []
    for _ in [0 : ← below 4] do
      let mut i ← t.instr
      while !t.plain i do i ← t.instr
      is := i :: is
    pure (.block is)
  if depth == 0 then block
  else match ← below 6 with
    | 0 => block
    | 1 | 2 => pure (.seq (← t.program (depth - 1)) (← t.program (depth - 1)))
    | 3 | 4 => pure (.ite (← t.cond) (← t.program (depth - 1)) (← t.program (depth - 1)))
    -- one level of loops: each needs a register of its own
    | _ => pure (t.loop (← below 4) (← block))

def u32 (n : Nat) : ByteArray := ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩
def u64 (n : UInt64) : ByteArray := u32 (n &&& 0xFFFFFFFF).toNat ++ u32 (n >>> 32).toNat

/-- One vector: case, taken, registers before and after, memory before and after. -/
structure Sample where
  case : Nat
  taken : Nat
  before : Array UInt64
  after : Array UInt64
  memBefore : Array UInt8
  memAfter : Array UInt8

def Sample.bytes (v : Sample) : ByteArray :=
  u32 v.case ++ u32 v.taken ++ v.before.foldl (· ++ u64 ·) .empty ++ v.after.foldl (· ++ u64 ·) .empty ++ ⟨v.memBefore⟩ ++ ⟨v.memAfter⟩

def Target.vectors (t : Target I C S) (cases : Array (Case I C)) (trials : Nat) : Gen (Array Sample × Array Nat) := do
  let mut out := #[]
  let mut missing := #[]
  for h : k in [0 : cases.size] do
    let mut found : Nat := 0
    for _ in [0 : trials * 4] do
      if found == trials then break
      let mut regs := #[]
      for i in [0 : slots] do regs := regs.push (← if i < 32 then word else lanes)
      let mut mem := #[]
      for _ in [0 : size] do mem := mem.push (← bits).toUInt8
      if let .instr i := cases[k] then regs ← t.aim i regs
      if let .cond c := cases[k] then
        -- random numbers are rarely equal or one apart, so every other sample is one below, equal or one above
        if found % 2 == 0 then
          let (n, v) := t.sides c regs
          regs := regs.set! n (v + (found / 2 % 3).toUInt64 - 1)
      let s := t.make regs mem
      let before := t.regs s
      let done (u : S) (taken : Nat) : Sample :=
        ⟨k, taken, before, t.regs u, mem, (Array.range size).map fun i => t.read u (t.base + i)⟩
      match cases[k] with
      | .instr i => if let some u := t.eval (.block [i]) s then out := out.push (done u 0); found := found + 1
      | .cond c => out := out.push (done s (if t.test c s then 1 else 0)); found := found + 1
      | .prog p => if let some u := t.eval p s then out := out.push (done u 0); found := found + 1
    if found == 0 && (cases[k] matches .instr _) then
      -- random variants may use one register for base and index, which cannot be aimed
      missing := missing.push k
  pure (out, missing)

-- Case identity must be independent of the printer under test.
deriving instance BEq, Hashable for Wasm.Op
deriving instance BEq, Hashable for Arm.Instr
deriving instance BEq, Hashable for Arm.Cond
deriving instance BEq, Hashable for Arm32.Instr
deriving instance BEq, Hashable for Arm32.Cond
deriving instance BEq, Hashable for X86.Instr
deriving instance BEq, Hashable for X86.Cond
deriving instance BEq, Hashable for X86_32.Instr
deriving instance BEq, Hashable for X86_32.Cond
deriving instance BEq, Hashable for Wasm.Instr
deriving instance BEq, Hashable for Wasm.Cond
deriving instance BEq, Hashable for Java.Instr
deriving instance BEq, Hashable for Java.Cond

def dedupe {α : Type} [BEq α] [Hashable α] (xs : List α) : Array α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut out := #[]
  for x in xs do
    if !seen.contains x then seen := seen.insert x; out := out.push x
  out

/-- Fail visibly if the printer collapses distinct shipped cases. -/
def checkPrinter {α : Type} [BEq α] [Hashable α] (name : String) (used : List α) (render : α → String) : IO Unit := do
  let mut seen : Std.HashSet String := {}
  for x in dedupe used do
    let line := render x
    if seen.contains line then throw (IO.userError s!"{name}: distinct cases print as {line}")
    seen := seen.insert line

def Target.cases [BEq I] [Hashable I] [BEq C] [Hashable C] (t : Target I C S) : Gen (Array (Case I C)) := do
  let mut is := t.used
  let mut cs := t.usedConds
  for _ in [0 : 250] do is := (← t.instr) :: is
  for _ in [0 : 40] do cs := (← t.cond) :: cs
  let mut ps := #[]
  for _ in [0 : 150] do ps := ps.push (Case.prog (← t.program 4))
  pure ((dedupe is.reverse).map .instr ++ (dedupe cs.reverse).map .cond ++ ps)

/-- Every instruction of the shipped programs must have been tested. They come first. -/
def checkCovered (name : String) (used : Nat) (missing : Array Nat) : IO Unit :=
  if let some k := missing.find? (· < used) then throw (IO.userError s!"{name}: no vectors for shipped instruction {k}")
  else IO.println s!"{name}: all {used} shipped instructions covered"

/-- Assembly for one case, between the harness's `ENTER` and `LEAVE`. -/
def caseText (p : String → Print.Printer I C) (k : Nat) (c : Case I C) : List String :=
  let table := s!"Ltable_c{k}"
  let q := p table
  let body := match c with
    | .instr i => q.instr i
    | .prog r => ((Print.prog q s!"p{k}" r).run {}).2.text.reverse
    | .cond c => q.branchIf c s!"Lif{k}" ++ [s!"NOT_TAKEN_IF", s!"{q.jump} Ljoin{k}", s!"Lif{k}:", "TAKEN_IF", s!"Ljoin{k}:"] ++
        q.branchUnless c s!"Lun{k}" ++ [s!"NOT_TAKEN_UNLESS", s!"{q.jump} Lend{k}", s!"Lun{k}:", "TAKEN_UNLESS", s!"Lend{k}:"]
  let here := if body.contains s!"{table}_here:" then s!"{table}_here" else "0"
  [".p2align 4", s!"case_{k}:", "ENTER"] ++ body ++ ["LEAVE", ".p2align 2", s!"{table}:", ".byte 0", s!"ENTRY case_{k}, {table}, {here}"]

def Target.write [BEq I] [Hashable I] [BEq C] [Hashable C] (t : Target I C S) (dir : String) (p : String → Print.Printer I C) : IO Unit := do
  let showI (i : I) := " ; ".intercalate ((p "T").instr i)
  let showC (c : C) := " ; ".intercalate ((p "T").branchIf c "L")
  checkPrinter t.name t.used showI
  checkPrinter t.name t.usedConds showC
  checkPrinter t.name t.usedConds (fun c => " ; ".intercalate ((p "T").branchUnless c "L"))
  let ((cases, vectors, missing), _) := (do
    let cases ← t.cases
    let vectors ← t.vectors cases 40
    pure (cases, vectors) : Gen _).run 0x9E3779B97F4A7C15
  checkCovered t.name (dedupe t.used).size missing
  let text := (cases.mapIdx fun k c => caseText p k c).toList.flatten
  IO.FS.writeFile s!"{dir}/{t.name}_cases.inc" ("\n".intercalate text ++ "\n")
  IO.FS.writeBinFile s!"{dir}/{t.name}.vec" (vectors.foldl (fun b v => b ++ v.bytes) (u32 cases.size ++ u32 vectors.size))
  let label : Case I C → String
    | .instr i => showI i
    | .cond c => "cond " ++ showC c
    | .prog _ => "program"
  IO.FS.writeFile s!"{dir}/{t.name}.txt" ("\n".intercalate (cases.map label).toList ++ "\n")
  let count (f : Case I C → Bool) := (cases.filter f).size
  IO.println s!"{t.name}: {count (· matches .instr _)} instructions, {count (· matches .cond _)} conditions, {count (· matches .prog _)} programs, {vectors.size} vectors"

/-! ## The targets -/

def at' (r : Array UInt64) (i : Nat) : UInt64 := r.getD i 0
def memOf {w : Nat} (base : Nat) (mem : Array UInt8) : Mem w := fun a =>
  if base ≤ a.toNat ∧ a.toNat < base + size then (mem.getD (a.toNat - base) 0).toBitVec else 0

def vecOf (r : Array UInt64) (i : Nat) : Vec := fun j => (at' r (32 + 2 * i + j.val / 8) >>> (8 * (j.val % 8)).toUInt64).toUInt8.toBitVec
/-- What slot `32 + i` holds, if `q` are the vector registers. -/
def vecSlot (q : Nat → Vec) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun k x => (x <<< 8) ||| (⟨q (i / 2) (.ofNat 16 (8 * (i % 2) + k))⟩ : UInt8).toUInt64) 0

def small : Gen UInt64 := do pure (← below 64).toUInt64
/-- A signed index in -8 … 7 as a 64-bit value. -/
def signedIndex : Gen UInt64 := do pure ((← below 16).toUInt64 - 8)

namespace ArmT
open Arm
def base : Nat := 0x800000400
def reg : Gen Reg := do pure (Fin.ofNat 32 (← below 18))
def vector : Gen (Fin 32) := do pure (Fin.ofNat 32 (16 + (← below 11)))
def imm12 : Gen Nat := do pick #[0, 1, 63, 64, 128, 255, 256, ← below 4096]
def instr : Gen Instr := do
  let d ← reg; let n ← reg; let m ← reg
  match ← below 28 with
  | 0 => pure (.movi d (← below 65536))
  | 1 => pure (.mov d n)
  | 2 => pure (.addi d n (← imm12))
  | 3 => pure (.subi d n (← imm12))
  | 4 => pure (.add d n m)
  | 5 => pure (.sub d n m)
  | 6 => pure (.lsl d n (← below 32))
  | 7 => pure (.lsr d n (← below 32))
  | 8 => pure (.low d n (1 + (← below 31)))
  | 9 => pure (.lea d n m (← below 5))
  | 10 | 11 => pure (.ldrb d n m)
  | 12 => pure (.ldr d n (4 * (← below 16)))
  | 13 => pure (.str d n (4 * (← below 16)))
  | 14 => pure (.strb d n (← below 64))
  | 15 => pure (.park (← vector) n)
  | 16 => pure (.fetch d (← vector))
  | 17 => pure (.ldrq (← vector) n m)
  | 18 => pure (.movb (← vector) (← below 256))
  | 19 => pure (.cmgt (← vector) (← vector) (← vector))
  | 20 => pure (.cmeq (← vector) (← vector) (← vector))
  | 21 => pure (.bic (← vector) (← vector) (← vector))
  | 22 => pure (.shrn (← vector) (← vector))
  | 23 => pure (.fmovx d (← vector))
  | 24 => pure (.addx d n (← imm12))
  | 25 | 26 => pure (.ctz d n)
  | _ => pure (.adr d)
def cond : Gen Cond := do
  let n ← reg
  match ← below 3 with
  | 0 => pure (.lt n (← reg))
  | 1 => pure (.lti n (← pick #[0, 1, 64, 128, 0x400, 0x800, 0x10000, ← below 4096]))
  | _ => pure (.eqi n (← pick #[0, 1, 0x5C, 255, ← below 4096]))
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  let b := (base + 64 + (← below 64)).toUInt64
  match i with
  | .ldrb _ n m | .ldrq _ n m => do let i ← bits; pure ((r.set! m.val i).set! n.val (b - (i &&& 0xFFFFFFFF)))
  | .ctz _ n => pure (r.set! n.val (← zeros))
  | .ldr _ n _ | .str _ n _ | .strb _ n _ => pure (r.set! n.val b)
  | _ => pure r
instance (L : Layout 64) (i : Instr) (s : State) : Decidable (ok L i s) := by cases i <;> (simp only [ok]; infer_instance)
/-- The vector slots are v16–v26. -/
def target : Target Instr Cond State where
  name := "aarch64"
  step := step
  test := test
  allowed i s := decide (ok (window base) i s)
  base := base
  make r mem := { x := fun i => (at' r i.val).toBitVec, q := fun v => vecOf r (v.val - 16), mem := memOf base mem, table := tableMark.toBitVec }
  regs s := (Array.range slots).map fun i => if i < 18 then ⟨s.x (Fin.ofNat 32 i)⟩ else if 32 ≤ i && i < 54 then vecSlot (fun k => s.q (Fin.ofNat 32 (16 + k))) (i - 32) else 0
  read s a := ⟨s.mem (.ofNat 64 a)⟩
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
  loop n b := .seq (.block [.movi 17 0]) (.while (.lti 17 n) (.seq b (.block [.addi 17 17 1])))
  plain i := match i with
    | .adr _ | .ldrb .. | .ldr .. | .str .. | .strb .. | .ldrq .. => false
    | i => dest i ≠ some 17
end ArmT

namespace X86T
open X86
def base : Nat := 0x800000400
def reg : Gen Reg := pick #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
def vector : Gen (Fin 16) := do pure (Fin.ofNat 16 (← below 14))
def imm : Gen Nat := do pick #[0, 1, 63, 64, 127, 128, 255, 256, 0x7FFFFFFF, ← below (2 ^ 31)]
def instr : Gen Instr := do
  let d ← reg; let n ← reg; let m ← reg
  match ← below 28 with
  | 0 => pure (.movi d (← pick #[0, 1, 0xFFFFFFFF, 0x80000000, ← below (2 ^ 32)]))
  | 1 => pure (.mov d n)
  | 2 => pure (.addi d (← imm))
  | 3 => pure (.subi d (← imm))
  | 4 => pure (.add d n)
  | 5 => pure (.sub d n)
  | 6 => pure (.shl d (← below 32))
  | 7 => pure (.shr d (← below 32))
  | 8 => pure (.low d (← below 32))
  | 9 | 10 => pure (.loadb d n m)
  | 11 => pure (.load d n m (4 * (← below 8)))
  | 12 => pure (.store n m (4 * (← below 8)) d)
  | 13 => pure (.storeb n m (← below 32) d)
  | 14 => pure (.save (← vector) n)
  | 15 => pure (.restore d (← vector))
  | 16 => pure (.park (← vector) n)
  | 17 => pure (.fetch d (← vector))
  | 18 => pure (.movdqu (← vector) n m)
  | 19 => pure (.movdqa (← vector) (← vector))
  | 20 => pure (.splat (← vector) (← vector))
  | 21 => pure (.pcmpgtb (← vector) (← vector))
  | 22 => pure (.pcmpeqb (← vector) (← vector))
  | 23 => pure (.pandn (← vector) (← vector))
  | 24 => pure (.pmovmskb d (← vector))
  | 25 | 26 => pure (.bsf d n)
  | _ => pure (.lea d)
def cond : Gen Cond := do
  let n ← reg
  match ← below 3 with
  | 0 => pure (.lt n (← reg))
  | 1 => pure (.lti n (← imm))
  | _ => pure (.eqi n (← pick #[0, 1, 0x5C, 255, ← imm]))
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  let b := (base + 64 + (← below 64)).toUInt64
  match i with
  | .loadb _ n m | .storeb n m _ _ | .movdqu _ n m => do let i ← bits; pure ((r.set! m.val i).set! n.val (b - i))
  | .load _ n m _ | .store n m _ _ => do let i ← bits; pure ((r.set! m.val i).set! n.val (b - i * 8))
  | .bsf _ n => pure (r.set! n.val (← zeros))
  | _ => pure r
instance (L : Layout 64) (i : Instr) (s : State) : Decidable (ok L i s) := by cases i <;> (simp only [ok]; infer_instance)
/-- The vector slots are xmm0–xmm13. rsp, r13, r14 and r15 belong to the harness. -/
def live (i : Nat) : Bool := i < 13 && i != 4
def target : Target Instr Cond State where
  name := "x86_64"
  step := step
  test := test
  allowed i s := decide (ok (window base) i s)
  base := base
  make r mem := { r := fun i => (at' r i.val).toBitVec, q := fun i => vecOf r i.val, mem := memOf base mem, table := tableMark.toBitVec }
  regs s := (Array.range slots).map fun i =>
    if live i then ⟨s.r (Fin.ofNat 16 i)⟩ else if 32 ≤ i && i < 60 then vecSlot (fun k => s.q (Fin.ofNat 16 k)) (i - 32) else 0
  read s a := ⟨s.mem (.ofNat 64 a)⟩
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
  loop n b := .seq (.block [.movi 12 0]) (.while (.lti 12 n) (.seq b (.block [.addi 12 1])))
  plain i := match i with
    | .lea _ | .loadb .. | .load .. | .store .. | .storeb .. | .movdqu .. | .bsf .. => false
    | .movi d _ | .mov d _ | .addi d _ | .subi d _ | .add d _ | .sub d _ | .shl d _ | .shr d _ | .low d _ | .restore d _ | .fetch d _ | .pmovmskb d _ => d != 12
    | _ => true
end X86T

/-- The 32-bit targets use the low half of each slot. -/
def low32 (r : Array UInt64) (i : Nat) : BitVec 32 := (at' r i).toBitVec.setWidth 32
def wide (v : BitVec 32) : UInt64 := ⟨v.setWidth 64⟩

namespace Arm32T
open Arm32
def base : Nat := 0x20000400
def reg : Gen Reg := do pure (Fin.ofNat 16 (← below 13))
def vector : Gen (Fin 16) := do pure (Fin.ofNat 16 (← below 8))
def imm : Gen Nat := do pick #[0, 1, 63, 64, 128, 255, 256, 0x3FC, 0xFF00, 0x10000, 0xFF000000, 0xF000000F, ← below 256]
def instr : Gen Instr := do
  let d ← reg; let n ← reg; let m ← reg
  match ← below 20 with
  | 0 => pure (.movi d (← below 65536))
  | 1 => pure (.mov d n)
  | 2 => pure (.addi d n (← imm))
  | 3 => pure (.subi d n (← imm))
  | 4 => pure (.add d n m)
  | 5 => pure (.sub d n m)
  | 6 => pure (.lsl d n (← below 32))
  | 7 => pure (.lsr d n (1 + (← below 32)))
  | 8 => pure (.low d n (← below 9))
  | 9 => pure (.lea d n m (← below 32))
  | 10 | 11 => pure (.ldrb d n m)
  | 12 => pure (.ldr d n (← below 64))
  | 13 => pure (.str d n (← below 64))
  | 14 => pure (.strb d n (← below 64))
  | 15 => pure (.save (← vector) n m)
  | 16 => pure (.restore d (if n == d then (if d == 0 then 1 else 0) else n) (← vector))
  | 17 => pure (.park (← vector) (← pick #[true, false]) n)
  | 18 => pure (.fetch d (← vector) (← pick #[true, false]))
  | _ => pure (.adr d)
/-- r10 and r11 record which branch was taken. -/
def cond : Gen Cond := do
  let n := Fin.ofNat 16 (← below 10)
  match ← below 3 with
  | 0 => pure (.lt n (Fin.ofNat 16 (← below 10)))
  | 1 => pure (.lti n (← imm))
  | _ => pure (.eqi n (← imm))
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  let b := (base + 64 + (← below 64)).toUInt64
  match i with
  | .ldrb _ n m => pure ((r.set! m.val (← signedIndex)).set! n.val b)
  | .ldr _ n _ | .str _ n _ | .strb _ n _ => pure (r.set! n.val b)
  | _ => pure r
instance (L : Layout 32) (i : Instr) (s : State) : Decidable (ok L i s) := by cases i <;> (simp only [ok]; infer_instance)
/-- Slots 16–23 are d0–d7. -/
def target : Target Instr Cond State where
  name := "armv7"
  step := step
  test := test
  allowed i s := decide (ok (window base) i s)
  base := base
  make r mem := { r := fun i => low32 r i.val, mem := memOf base mem, table := tableMark.toBitVec.setWidth 32
                  d := fun i => let v := (at' r (16 + i.val)).toBitVec; (v.setWidth 32, v.extractLsb' 32 32) }
  regs s := (Array.range slots).map fun i =>
    if i < 13 then wide (s.r (Fin.ofNat 16 i))
    else if 16 ≤ i && i < 24 then let v := s.d (Fin.ofNat 16 (i - 16)); wide v.1 ||| (wide v.2 <<< 32) else 0
  read s a := ⟨s.mem (.ofNat 32 a)⟩
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
  loop n b := .seq (.block [.movi 12 0]) (.while (.lti 12 n) (.seq b (.block [.addi 12 12 1])))
  plain i := match i with
    | .adr _ | .ldrb .. | .ldr .. | .str .. | .strb .. => false
    | .movi d _ | .mov d _ | .addi d _ _ | .subi d _ _ | .add d _ _ | .sub d _ _ | .lsl d _ _ | .lsr d _ _ | .low d _ _ | .lea d _ _ _ => d != 12
    | .restore n m _ => n != 12 && m != 12
    | .fetch n _ _ => n != 12
    | .save .. | .park .. => true
end Arm32T

namespace X86_32T
open X86_32
def base : Nat := 0x20000400
def reg : Gen Reg := pick #[0, 1, 2, 3, 5, 6, 7]
def imm : Gen Nat := do pick #[0, 1, 63, 64, 127, 128, 255, 256, 0x7FFFFFFF, 0xFFFFFFFF, ← below (2 ^ 32)]
def instr : Gen Instr := do
  let d ← reg; let n ← reg; let m ← reg
  match ← below 17 with
  | 0 => pure (.movi d (← imm))
  | 1 => pure (.mov d n)
  | 2 => pure (.addi d (← imm))
  | 3 => pure (.subi d (← imm))
  | 4 => pure (.add d n)
  | 5 => pure (.sub d n)
  | 6 => pure (.shl d (← below 32))
  | 7 => pure (.shr d (← below 32))
  | 8 => pure (.low d (← below 32))
  | 9 => pure (.lea d n)
  | 10 | 11 => pure (.loadb d n m)
  | 12 => pure (.load d (← pick #[n, 4]) (← below 64))
  | 13 => pure (.store (← pick #[n, 4]) (← below 64) d)
  | 14 | 15 => pure (.storeb n (← below 64) (Fin.ofNat 8 (← below 4)))
  | _ => pure (.getTable d)
def cond : Gen Cond := do
  let n ← reg
  match ← below 3 with
  | 0 => pure (.lt n (← reg))
  | 1 => pure (.lti n (← imm))
  | _ => pure (.eqi n (← imm))
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  let b := (base + 64 + (← below 64)).toUInt64
  match i with
  | .loadb _ n m => pure ((r.set! m.val (← signedIndex)).set! n.val b)
  | .load _ n _ | .store n _ _ | .storeb n _ _ => pure (r.set! n.val b)
  | _ => pure r
instance (L : Layout 32) (i : Instr) (s : State) : Decidable (ok L i s) := by cases i <;> (simp only [ok, inFrame, live]; infer_instance)
def target : Target Instr Cond State where
  name := "i686"
  step := step
  test := test
  -- the window has no frame for the stack pointer to stay in
  allowed i s := match i with
    | .addi .. | .subi .. => true
    | _ => decide (ok (window base) i s)
  base := base
  -- the stack pointer always has to be usable
  make r mem := { r := fun i => if i = 4 then .ofNat 32 (base + 64 + 4 * ((at' r 4).toNat % 16)) else low32 r i.val
                  mem := memOf base mem, table := tableMark.toBitVec.setWidth 32, here := hereMark.toBitVec }
  regs s := (Array.range slots).map fun i => if i < 8 then wide (s.r (Fin.ofNat 8 i)) else 0
  read s a := ⟨s.mem (.ofNat 32 a)⟩
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
  loop n b := .seq (.block [.movi 7 0]) (.while (.lti 7 n) (.seq b (.block [.addi 7 1])))
  plain i := match i with
    | .getTable _ | .loadb .. | .load .. | .store .. | .storeb .. => false
    | .movi d _ | .mov d _ | .addi d _ | .subi d _ | .add d _ | .sub d _ | .shl d _ | .shr d _ | .low d _ | .lea d _ => d != 7 && d != 4
end X86_32T

namespace WasmT
open Wasm
def base : Nat := 1024
def reg : Gen Local := do pure (Fin.ofNat 20 (← below 20))
def vector : Gen VLocal := do pure (Fin.ofNat 2 (← below 2))
def imm : Gen Nat := do pick #[0, 1, 31, 32, 63, 64, 127, 128, 255, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, ← below (2 ^ 32), ← below 8192]
instance : Inhabited Op := ⟨.add⟩
def op : Gen Op := pick #[.add, .sub, .and, .shl, .shr]
def instr : Gen Instr := do
  let d ← reg; let a ← reg; let b ← reg
  match ← below 19 with
  | 0 | 1 => pure (.const d (← imm))
  | 2 => pure (.copy d a)
  | 3 | 4 => pure (.op (← op) d a b)
  | 5 | 6 => pure (.opi (← op) d a (← imm))
  | 7 => pure (.loadb d a b)
  | 8 => pure (.load d a b (← pick #[0, 4, ← below 40]))
  | 9 => pure (.store a b (← pick #[0, 4, ← below 40]) d)
  | 10 => pure (.storeb a b (← below 40) d)
  | 11 => pure (.vload (← vector) a b)
  | 12 | 13 => pure (.vgt (← vector) (← vector) (← pick #[0x1F, 0x7F, 0x80, ← below 256]))
  | 14 | 15 => pure (.vdrop (← vector) (← vector) (← pick #[0x22, 0x5C, ← below 256]))
  | 16 => pure (.bitmask d (← vector))
  | 17 => pure (.ctz d a)
  | _ => pure (.tableAt d)
def cond : Gen Cond := do
  let n ← reg
  match ← below 3 with
  | 0 => pure (.lt n (← reg))
  | 1 => pure (.lti n (← imm))
  | _ => pure (.eqi n (← imm))
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  let b := (base + 64 + (← below 64)).toUInt64
  match i with
  | .loadb _ n m | .load _ n m _ | .store n m _ _ | .storeb n m _ _ | .vload _ n m => pure ((r.set! m.val (← signedIndex)).set! n.val b)
  | .ctz _ n => pure (r.set! n.val (← zeros))
  | _ => pure r
instance (L : Layout 32) (i : Instr) (s : State) : Decidable (ok L i s) := by cases i <;> (simp only [ok]; infer_instance)
/-- The harness passes the `v128` locals in memory, because JavaScript cannot. -/
def vectorsAt : Nat := 512
/-- Every case's table sits after one filler table of this size. -/
def tableAt : Nat := 77
def target : Target Instr Cond State where
  name := "wasm"
  step := step
  test := test
  allowed i s := decide (ok (window base) i s)
  base := base
  make r mem := { l := fun i => low32 r i.val, q := fun i => vecOf r i.val, mem := memOf base mem, table := .ofNat 32 tableAt, pages := 1 }
  regs s := (Array.range slots).map fun i => if i < 20 then wide (s.l (Fin.ofNat 20 i)) else if 32 ≤ i && i < 36 then vecSlot (fun k => s.q (Fin.ofNat 2 k)) (i - 32) else 0
  read s a := ⟨s.mem (.ofNat 32 a)⟩
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
    | .pastEnd base count tape, r =>
      (count.val, (65536 - min 65536 (at' r base.val).toUInt32.toUInt64) / (if tape then 8 else 1))
  loop n b := .seq (.block [.const 11 0]) (.while (.lti 11 n) (.seq b (.block [.opi .add 11 11 1])))
  plain i := match i with
    | .tableAt _ | .loadb .. | .load .. | .store .. | .storeb .. | .vload .. => false
    | .const d _ | .copy d _ | .op _ d _ _ | .opi _ d _ _ | .bitmask d _ | .ctz d _ => d != 11
    | .vgt .. | .vdrop .. => true
/-- One exported function per case and local, so that every local can be read back. -/
def write (dir : String) : IO Unit := do
  let showI (i : Instr) := " ; ".intercalate ((Wasm.instr tableAt i).map (·.text))
  let showC (c : Cond) := " ; ".intercalate ((Wasm.cond c).map (·.text))
  checkPrinter "wasm" target.used showI
  checkPrinter "wasm" target.usedConds showC
  checkPrinter "wasm binary" target.used (fun i => toString ((Wasm.instr tableAt i).flatMap (·.bytes)))
  checkPrinter "wasm binary" target.usedConds (fun c => toString ((Wasm.cond c).flatMap (·.bytes)))
  let ((cases, vectors, missing), _) := (do
    let cases ← target.cases
    let vectors ← target.vectors cases 40
    pure (cases, vectors) : Gen _).run 0x9E3779B97F4A7C15
  checkCovered "wasm" (dedupe target.used).size missing
  -- the same code, between loading and storing the `v128` locals
  let code (f : Func) (table : Nat) : List Code :=
    ([0, 1].flatMap fun v : VLocal => [Wasm.const (vectorsAt + 16 * v.val), simd "v128.load" 0 [0, 0], setV v]) ++
    prog table f.body ++
    ([0, 1].flatMap fun v : VLocal => [Wasm.const (vectorsAt + 32 + 16 * v.val), getV v, simd "v128.store" 11 [0, 0]]) ++ [get 0, endCode]
  let filler : Func := ⟨"filler", 20, .block [], List.replicate tableAt 0⟩
  let funcs := (cases.mapIdx fun k c => (List.range 20).map fun l =>
    let result : P := .block [.copy 0 (Fin.ofNat 20 l)]
    let body : P := match c with
      | .instr i => .seq (.block [i]) result
      | .prog p => .seq p result
      -- a condition must leave every local alone; its outcome is read separately
      | .cond _ => result
    (⟨s!"c{k}_{l}", 20, body, []⟩ : Func)).toList.flatten
  let conds := (cases.mapIdx fun k c => match c with
    | .cond c => [(⟨s!"c{k}_taken", 20, .ite c (.block [.const 0 1]) (.block [.const 0 0]), []⟩ : Func)]
    | _ => []).toList.flatten
  IO.FS.writeBinFile s!"{dir}/wasm_cases.wasm" ⟨(encodeModule (filler :: funcs ++ conds) code).toArray⟩
  IO.FS.writeBinFile s!"{dir}/wasm.vec" (vectors.foldl (fun b v => b ++ v.bytes) (u32 cases.size ++ u32 vectors.size))
  let label : Case Instr Cond → String | .instr i => showI i | .cond c => "cond " ++ showC c | .prog _ => "program"
  IO.FS.writeFile s!"{dir}/wasm.txt" ("\n".intercalate (cases.map label).toList ++ "\n")
  IO.println s!"wasm: {cases.size} cases, {vectors.size} vectors"
end WasmT

namespace JavaT
open Java
/-- The window holds the arrays: 64 bytes each for `src`, `table` and `dst`, then 8 `int` each for `start` and `stop`. -/
def reg : Gen Local := do pure (Fin.ofNat 17 (← below 17))
def imm : Gen Nat := do pick #[0, 1, 31, 32, 63, 64, 127, 128, 255, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, ← below (2 ^ 32), ← below 8192]
def instr : Gen Instr := do
  let d ← reg; let a ← reg
  match ← below 19 with
  | 0 | 1 => pure (.const d (← imm))
  | 2 => pure (.copy d a)
  | 3 => pure (.addi d (← imm))
  | 4 => pure (.subi d (← imm))
  | 5 | 6 => pure (.add d a)
  | 7 | 8 => pure (.sub d a)
  | 9 => pure (.shl d (← below 64))
  | 10 => pure (.ushr d (← below 64))
  | 11 => pure (.andi d (← imm))
  | 12 => pure (.src d a)
  | 13 => pure (.tab d a)
  | 14 => pure (.start d a)
  | 15 => pure (.stop d a)
  | 16 => pure (.setStart d a)
  | 17 => pure (.setStop d a)
  | _ => pure (.setDst d (← below 4) a)
def cond : Gen Cond := do
  let n ← reg
  match ← below 3 with
  | 0 => pure (.lt n (← reg))
  | 1 => pure (.lti n (← imm))
  | _ => pure (.eqi n (← imm))
/-- The variable that an instruction uses as an index, what is added to it, and the length of that array. -/
def index : Instr → Option (Local × Nat × Nat)
  | .src _ i | .tab _ i => some (i, 0, 64)
  | .start _ k | .stop _ k | .setStart k _ | .setStop k _ => some (k, 0, 8)
  | .setDst j off _ => some (j, off, 64)
  | _ => none
def aim (i : Instr) (r : Array UInt64) : Gen (Array UInt64) := do
  match index i with
  | some (n, off, length) => pure (r.set! n.val (← below (length - off)).toUInt64)
  | none => pure r
instance (i : BitVec 32) (n : Nat) : Decidable (Inside i n) := inferInstanceAs (Decidable (_ ∧ _))
instance (i : Instr) (s : State) : Decidable (ok i s) := by cases i <;> (simp only [ok]; infer_instance)
def int (m : Array UInt8) (at_ : Nat) : BitVec 32 :=
  let b (k : Nat) := (m.getD (at_ + k) 0).toBitVec
  b 3 ++ b 2 ++ b 1 ++ b 0
def target : Target Instr Cond State where
  name := "java"
  step := step
  test := test
  allowed i s := decide (ok i s)
  base := 0
  make r m := { l := fun i => low32 r i.val, src := (m.extract 0 64).toList.map (·.toBitVec), tab := (m.extract 64 128).toList.map (·.toBitVec),
                dst := fun i => (m.getD (128 + i) 0).toBitVec, room := 64, starts := fun k => int m (192 + 4 * k), stops := fun k => int m (224 + 4 * k), entries := 8 }
  regs s := (Array.range slots).map fun i => if i < 17 then wide (s.l (Fin.ofNat 17 i)) else 0
  read s a :=
    let byte (v : BitVec 32) : UInt8 := ⟨v.extractLsb' (8 * (a % 4)) 8⟩
    if a < 64 then ⟨s.src.getD a 0⟩ else if a < 128 then ⟨s.tab.getD (a - 64) 0⟩ else if a < 192 then ⟨s.dst (a - 128)⟩
    else if a < 224 then byte (s.starts ((a - 192) / 4)) else byte (s.stops ((a - 224) / 4))
  used := programInstrs parse ++ programInstrs strict ++ programInstrs unescape
  usedConds := programConds parse ++ programConds strict ++ programConds unescape
  instr := instr
  cond := cond
  aim := aim
  sides
    | .lt n m, r => (n.val, at' r m.val)
    | .lti n imm, _ | .eqi n imm, _ => (n.val, imm.toUInt64)
  loop n b := .seq (.block [.const 16 0]) (.while (.lti 16 n) (.seq b (.block [.addi 16 1])))
  plain i := (index i).isNone && match i with
    | .const d _ | .copy d _ | .addi d _ | .subi d _ | .add d _ | .sub d _ | .shl d _ | .ushr d _ | .andi d _ => d != 16
    | _ => false
/-- Every array access with a right and with several wrong indices. Java has to throw exactly where `ok` says no. -/
def edges (cases : Array (Case Instr Cond)) : Gen (Array Sample) := do
  let mut out := #[]
  for h : k in [0 : cases.size] do
    if let .instr i := cases[k] then
      if let some (n, off, length) := index i then
        for v in [0, length - 1 - off, length - off, 2 ^ 32 - 1, 2 ^ 32 - off, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 - off] do
          let mut regs := #[]
          for _ in [0 : slots] do regs := regs.push (← word)
          regs := regs.set! n.val v.toUInt64
          let mut mem := #[]
          for _ in [0 : size] do mem := mem.push (← bits).toUInt8
          let s := target.make regs mem
          let (u, thrown) := if ok i s then (step i s, 0) else (s, 2)
          out := out.push ⟨k, thrown, target.regs s, target.regs u, mem, (Array.range size).map (target.read u)⟩
  pure out
/-- One method for each case. It gets the variables in an array and leaves them there. -/
def method (k : Nat) (c : Case Instr Cond) : List String :=
  let vars (f : String → Nat → String) (sep : String) := sep.intercalate ((List.finRange 17).map fun i => f (name i) i.val)
  let code := match c with
    | .instr i => [printInstr i]
    | .prog p => Java.print p
    | .cond c => [s!"if ({printCond c}) \{", "  taken = true;", "}"]
  [s!"  static boolean c{k}(int[] l, byte[] src, byte[] table, byte[] dst, int[] start, int[] stop) \{",
   "    boolean taken = false;", "    int " ++ vars (fun x i => s!"{x} = l[{i}]") ", " ++ ";"] ++ code.map ("    " ++ ·) ++
  ["    " ++ vars (fun x i => s!"l[{i}] = {x};") " ", "    return taken;", "  }"]
def write (dir : String) : IO Unit := do
  checkPrinter "java" target.used printInstr
  checkPrinter "java" target.usedConds printCond
  let ((cases, vectors, missing, edges), _) := (do
    let cases ← target.cases
    let vectors ← target.vectors cases 40
    pure (cases, vectors.1, vectors.2, ← edges cases) : Gen _).run 0x9E3779B97F4A7C15
  checkCovered "java" (dedupe target.used).size missing
  let all := vectors ++ edges
  let lines := ["final class Cases {", "  static final int MIN = Integer.MIN_VALUE;"] ++ (cases.mapIdx method).toList.flatten ++ ["}"]
  IO.FS.writeFile s!"{dir}/Cases.java" ("\n".intercalate lines ++ "\n")
  IO.FS.writeBinFile s!"{dir}/java.vec" (all.foldl (fun b v => b ++ v.bytes) (u32 cases.size ++ u32 all.size))
  let label : Case Instr Cond → String | .instr i => printInstr i | .cond c => "cond " ++ printCond c | .prog _ => "program"
  IO.FS.writeFile s!"{dir}/java.txt" ("\n".intercalate (cases.map label).toList ++ "\n")
  IO.println s!"java: {cases.size} cases, {all.size} vectors, {edges.size} of them about indices"
end JavaT

def main (args : List String) : IO Unit := do
  let dir := args.headD "../build/model"
  IO.FS.createDirAll dir
  ArmT.target.write dir Arm.printer
  X86T.target.write dir X86.printer
  Arm32T.target.write dir Arm32.printer
  X86_32T.target.write dir X86_32.printer
  WasmT.write dir
  JavaT.write dir
