import VJson.Java.Code
import VJson.Refine

/-! The Java methods do what the portable programs do, never use a wrong index, and so meet the contract. -/

namespace VJson.Java

/-- The two `int[]` as other targets lay a tape out in memory: entry `j` starts at address `8 j`. -/
def State.tape (t : State) : Mem 64 := fun a =>
  let word := if a.toNat % 8 < 4 then t.starts (a.toNat / 8) else t.stops (a.toNat / 8)
  word.extractLsb' (8 * (a.toNat % 4)) 8

/-- The `byte[]` that the string decoder writes to, from address 0. -/
def State.text (t : State) : Mem 64 := fun a => t.dst a.toNat

/-- The portable program's state `s`, as the method has it. -/
structure Rel (tape : Bool) (s : Core.State) (t : State) : Prop where
  reg : ∀ r, t.l (loc r) = s.r r
  var : ∀ i, t.l (vloc i) = s.v i
  src : t.src = s.src
  tab : t.tab = s.tab
  src_small : s.src.length < 2 ^ 31
  tab_small : s.tab.length < 2 ^ 31
  entries : tape = true → s.size = 8 * t.entries ∧ t.entries < 2 ^ 31 ∧
    ∀ k < t.entries, rd32 s.out (8 * k) = t.starts k ∧ rd32 s.out (8 * k + 4) = t.stops k
  room : tape = false → s.size = t.room ∧ t.room < 2 ^ 31 ∧ ∀ i < t.room, s.out i = t.dst i

theorem loc_inj {a b : Core.Reg} : loc a = loc b ↔ a = b := by simp only [loc, Fin.mk.injEq, Fin.val_inj]
theorem vloc_inj {a b : Core.Var} : vloc a = vloc b ↔ a = b := by simp only [vloc, Fin.mk.injEq, Nat.add_left_cancel_iff, Fin.val_inj]
theorem loc_ne {a : Core.Reg} {b : Core.Var} : loc a ≠ vloc b := by simp only [loc, vloc, ne_eq, Fin.mk.injEq]; omega

theorem inside {i : BitVec 32} {n : Nat} (hn : n < 2 ^ 31) (h : i.toNat < n) : Inside i n := by
  unfold Inside; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; omega

theorem unsigned_eq (b : Byte) : unsigned b = b.setWidth 32 := by unfold unsigned; revert b; decide

theorem lt_eq (a b : BitVec 32) : (a + minValue).slt (b + minValue) = decide (a < b) := by
  unfold minValue
  rw [BitVec.slt_eq_decide]
  congr 1; apply propext
  rw [BitVec.lt_def, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_add]
  have := a.isLt; have := b.isLt; simp only [BitVec.toNat_ofNat]; split <;> split <;> omega

theorem test_eq (c : Cond) (t : State) : test c t = match c with
    | .lt a b => decide (t.l a < t.l b)
    | .lti a imm => decide (t.l a < .ofNat 32 imm)
    | .eqi a imm => t.l a == .ofNat 32 imm := by
  cases c with
  | lt a b => simp only [test]; rw [lt_eq]
  | lti a imm => simp only [test]; rw [lt_eq]
  | eqi a imm => rfl

attribute [local irreducible] minValue

variable {tape : Bool} {s : Core.State} {t : State}

theorem Rel.set (h : Rel tape s t) (d : Core.Reg) {v w : BitVec 32} (e : v = w) : Rel tape (s.set d v) (t.set (loc d) w) := by
  subst e
  refine ⟨fun r => ?_, fun i => ?_, h.src, h.tab, h.src_small, h.tab_small, h.entries, h.room⟩
  · simp only [State.set, Core.State.set, loc_inj, h.reg]
  · simp only [State.set, Core.State.set, (loc_ne (a := d) (b := i)).symm, ite_false, h.var]

theorem Rel.setV (h : Rel tape s t) (d : Core.Var) {v w : BitVec 32} (e : v = w) : Rel tape (s.setV d v) (t.set (vloc d) w) := by
  subst e
  refine ⟨fun r => ?_, fun i => ?_, h.src, h.tab, h.src_small, h.tab_small, h.entries, h.room⟩
  · simp only [State.set, Core.State.setV, loc_ne, ite_false, h.reg]
  · simp only [State.set, Core.State.setV, vloc_inj, h.var]

theorem sound (tape : Bool) : lower.Sound Core.ok ok (Rel tape) (fits tape) (fun _ => true) 1 Core.cost where
  instr i s t hf hok h := by
    cases i with
    | li d imm => exact ⟨trivial, h.set d rfl⟩
    | mov d a => exact ⟨trivial, h.set d (h.reg a).symm⟩
    | addi d imm => exact ⟨trivial, h.set d (by rw [h.reg])⟩
    | subi d imm => exact ⟨trivial, h.set d (by rw [h.reg])⟩
    | add d a => exact ⟨trivial, h.set d (by rw [h.reg, h.reg])⟩
    | sub d a => exact ⟨trivial, h.set d (by rw [h.reg, h.reg])⟩
    | shl d k => simp only [fits, decide_eq_true_eq] at hf; exact ⟨trivial, h.set d (by rw [h.reg, Nat.mod_eq_of_lt hf])⟩
    | shr d k => simp only [fits, decide_eq_true_eq] at hf; exact ⟨trivial, h.set d (by rw [h.reg, Nat.mod_eq_of_lt hf])⟩
    | low d k => exact ⟨trivial, h.set d (by rw [h.reg])⟩
    | ldsrc d i => exact ⟨by simp only [ok, h.reg, h.src]; exact inside h.src_small hok, h.set d (by rw [unsigned_eq, h.reg, h.src])⟩
    | ldtab d i => exact ⟨by simp only [ok, h.reg, h.tab]; exact inside h.tab_small hok, h.set d (by rw [unsigned_eq, h.reg, h.tab])⟩
    | ldw d k f =>
      obtain ⟨h1, h2, h3⟩ := h.entries hf
      have hk : (s.r k).toNat < t.entries := by have : 8 * (s.r k).toNat + 8 ≤ s.size := hok; omega
      match f with
      | 0 => exact ⟨by simp only [ok, h.reg]; exact inside h2 hk, h.set d (by rw [h.reg]; exact (h3 _ hk).1)⟩
      | 1 => exact ⟨by simp only [ok, h.reg]; exact inside h2 hk, h.set d (by rw [h.reg]; exact (h3 _ hk).2)⟩
    | stw k f v =>
      obtain ⟨h1, h2, h3⟩ := h.entries hf
      have hk : (s.r k).toNat < t.entries := by have : 8 * (s.r k).toNat + 8 ≤ s.size := hok; omega
      match f with
      | 0 =>
        refine ⟨by simp only [ok, h.reg]; exact inside h2 hk, h.reg, h.var, h.src, h.tab, h.src_small, h.tab_small, fun _ => ⟨h1, h2, fun j hj => ?_⟩, fun e => absurd (hf.symm.trans e) (by decide)⟩
        simp only [step, Core.step, h.reg, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        by_cases e : j = (s.r k).toNat
        · subst e; rw [rd32_wr32, ite_eq_left rfl, rd32_wr32_ne _ (by omega)]; exact ⟨rfl, (h3 _ hj).2⟩
        · rw [ite_eq_right e, rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega)]; exact h3 j hj
      | 1 =>
        refine ⟨by simp only [ok, h.reg]; exact inside h2 hk, h.reg, h.var, h.src, h.tab, h.src_small, h.tab_small, fun _ => ⟨h1, h2, fun j hj => ?_⟩, fun e => absurd (hf.symm.trans e) (by decide)⟩
        simp only [step, Core.step, h.reg, Fin.val_one, Nat.mul_one]
        by_cases e : j = (s.r k).toNat
        · subst e; rw [rd32_wr32, ite_eq_left rfl, rd32_wr32_ne _ (by omega)]; exact ⟨(h3 _ hj).1, rfl⟩
        · rw [ite_eq_right e, rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega)]; exact h3 j hj
    | stb j off v =>
      have ht : tape = false := by simpa [fits] using hf
      obtain ⟨h1, h2, h3⟩ := h.room ht
      have hj : (s.r j).toNat + off.val < t.room := by have : (s.r j).toNat + off.val < s.size := hok; omega
      have e : (s.r j + BitVec.ofNat 32 off.val).toNat = (s.r j).toNat + off.val := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := off.isLt; omega
      refine ⟨by simp only [ok, h.reg]; exact inside h2 (by rw [e]; exact hj), h.reg, h.var, h.src, h.tab, h.src_small, h.tab_small, fun e => absurd (ht.symm.trans e) (by decide), fun _ => ⟨h1, h2, fun i hi => ?_⟩⟩
      simp only [step, Core.step, wr8, h.reg, e]
      split
      · rfl
      · exact h3 i hi
    | ldv d i => exact ⟨trivial, h.set d (h.var i).symm⟩
    | stv i a => exact ⟨trivial, h.setV i (h.reg a).symm⟩
    | plain d i => cases hf
    | tick => exact h
  cond c s t _ h := by
    cases c with
    | lt a b => have e := test_eq (.lt (loc a) (loc b)) t; simp only [h.reg] at e; exact ⟨h, e⟩
    | lti a imm => have e := test_eq (.lti (loc a) imm) t; simp only [h.reg] at e; exact ⟨h, e⟩
    | eqi a imm => have e := test_eq (.eqi (loc a) imm) t; simp only [h.reg] at e; exact ⟨h, e⟩
  size i := by
    cases i with
    | ldw d k f => match f with | 0 => exact Nat.le_refl _ | 1 => exact Nat.le_refl _
    | stw k f v => match f with | 0 => exact Nat.le_refl _ | 1 => exact Nat.le_refl _
    | plain d i => exact Nat.zero_le _
    | _ => exact Nat.le_refl _
  size_cond c := by cases c <;> exact Nat.le_refl _

/-! ## The arrays as a tape -/

/-- Four bytes that are those of `v` make `v`. -/
theorem rd32_bytes {m : Nat → Byte} {a : Nat} {v : BitVec 32} (h : ∀ i < 4, m (a + i) = v.extractLsb' (8 * i) 8) : rd32 m a = v :=
  (rd32_eq (m' := wr32 m a v) (b := a) fun i hi => by
    rw [h i hi]
    match i, hi with
    | 0, _ => simp [wr32]
    | 1, _ => simp [wr32]
    | 2, _ => simp [wr32]
    | 3, _ => simp [wr32]).trans (rd32_wr32 m a v)

theorem append_low {w : Nat} (x : BitVec w) (y : Byte) : (x ++ y).extractLsb' 0 8 = y := by
  ext k hk
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append, ite_eq_left (by omega), Nat.zero_add, BitVec.getLsbD_eq_getElem hk]
theorem append_high {w : Nat} (x : BitVec w) (y : Byte) (j : Nat) : (x ++ y).extractLsb' (j + 8) 8 = x.extractLsb' j 8 := by
  ext k hk
  rw [BitVec.getElem_extractLsb', BitVec.getElem_extractLsb', BitVec.getLsbD_append, ite_eq_right (by omega)]; congr 1; omega

theorem byte_rd32 (m : Nat → Byte) (a : Nat) {i : Nat} (hi : i < 4) : (rd32 m a).extractLsb' (8 * i) 8 = m (a + i) := by
  match i, hi with
  | 0, _ => exact append_low (m (a + 3) ++ m (a + 2) ++ m (a + 1)) (m a)
  | 1, _ => exact (append_high (m (a + 3) ++ m (a + 2) ++ m (a + 1)) (m a) 0).trans (append_low _ _)
  | 2, _ => exact ((append_high (m (a + 3) ++ m (a + 2) ++ m (a + 1)) (m a) 8).trans (append_high _ _ 0)).trans (append_low _ _)
  | 3, _ =>
    refine (((append_high (m (a + 3) ++ m (a + 2) ++ m (a + 1)) (m a) 16).trans (append_high _ _ 8)).trans (append_high _ _ 0)).trans ?_
    ext k hk; rw [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hk]

theorem tape_byte (t : State) {k i : Nat} (hk : k < 2 ^ 60) (hi : i < 4) :
    t.tape (.ofNat 64 (8 * k + i)) = (t.starts k).extractLsb' (8 * i) 8 ∧ t.tape (.ofNat 64 (8 * k + 4 + i)) = (t.stops k).extractLsb' (8 * i) 8 := by
  have a : (BitVec.ofNat 64 (8 * k + i)).toNat = 8 * k + i := by rw [BitVec.toNat_ofNat]; omega
  have b : (BitVec.ofNat 64 (8 * k + 4 + i)).toNat = 8 * k + 4 + i := by rw [BitVec.toNat_ofNat]; omega
  constructor
  · simp only [State.tape, a, show (8 * k + i) % 8 = i by omega, show (8 * k + i) / 8 = k by omega, hi, ite_true, show (8 * k + i) % 4 = i by omega]
  · simp only [State.tape, b, show (8 * k + 4 + i) % 8 = 4 + i by omega, show (8 * k + 4 + i) / 8 = k by omega, show ¬ (4 + i < 4) by omega, ite_false, show (8 * k + 4 + i) % 4 = i by omega]

theorem from_zero (a : BitVec 64) : 0 + a = a := BitVec.zero_add a

theorem load32_eq (m : Mem 64) (a : Nat) : m.load32 (0 + .ofNat 64 a) = rd32 (fun i => m (.ofNat 64 i)) a := by
  simp only [Mem.load32, rd32, from_zero, BitVec.ofNat_add]

/-- **Reading the arrays is reading the tape.** So what the contract says about `State.tape` is what a caller sees in them. -/
theorem tape_reads (t : State) {k : Nat} (hk : k < 2 ^ 60) :
    t.tape.load32 (0 + .ofNat 64 (8 * k)) = t.starts k ∧ t.tape.load32 (0 + .ofNat 64 (8 * k + 4)) = t.stops k := by
  rw [load32_eq, load32_eq]
  exact ⟨rd32_bytes fun i hi => (tape_byte t hk hi).1, rd32_bytes fun i hi => (tape_byte t hk hi).2⟩

/-- Byte for byte, the portable program's memory is the arrays. -/
theorem Rel.byte (h : Rel true s t) {i : Nat} (hi : i < 8 * t.entries) : t.tape (.ofNat 64 i) = s.out i := by
  obtain ⟨_, h2, h3⟩ := h.entries rfl
  have hk : i / 8 < t.entries := by omega
  obtain ⟨e1, e2⟩ := h3 _ hk
  by_cases c : i % 8 < 4
  · have := (tape_byte t (k := i / 8) (i := i % 8) (by omega) c).1
    rw [show 8 * (i / 8) + i % 8 = i by omega, ← e1, byte_rd32 _ _ c, show 8 * (i / 8) + i % 8 = i by omega] at this; exact this
  · have := (tape_byte t (k := i / 8) (i := i % 8 - 4) (by omega) (by omega)).2
    rw [show 8 * (i / 8) + 4 + (i % 8 - 4) = i by omega, ← e2, byte_rd32 _ _ (by omega), show 8 * (i / 8) + 4 + (i % 8 - 4) = i by omega] at this; exact this

/-- What a caller has to provide. `length` is the third argument of the parser and of the decoder, and the arrays are
    as long as Java lets them be. `State` has them apart, so they have to be different arrays, and gives `start` and `stop`
    one length. Nothing is said about the variables that are not arguments. -/
structure Call (src tab : List Byte) (t : State) : Prop where
  input : t.src = src
  table : t.tab = tab
  length : t.l 1 = .ofNat 32 src.length
  src_small : src.length < 2 ^ 31
  entries_small : t.entries < 2 ^ 31
  room_small : t.room < 2 ^ 31

/-- The portable state that a call starts in, for either kind of method. -/
def begin (tape : Bool) (t : State) : Core.State :=
  { r := fun r => t.l (loc r), v := fun i => t.l (vloc i), src := t.src, tab := t.tab, size := if tape then 8 * t.entries else t.room,
    out := fun a => if tape then t.tape (.ofNat 64 a) else t.text (.ofNat 64 a) }

variable {src tab : List Byte}

theorem begin_rel (h : Call src tab t) (small : tab.length < 2 ^ 31) (tape : Bool) : Rel tape (begin tape t) t where
  reg _ := rfl
  var _ := rfl
  src := rfl
  tab := rfl
  src_small := by show t.src.length < _; rw [h.input]; exact h.src_small
  tab_small := by show t.tab.length < _; rw [h.table]; exact small
  entries e := by
    subst e
    refine ⟨rfl, h.entries_small, fun k hk => ?_⟩
    have := h.entries_small
    have r := tape_reads t (k := k) (by omega)
    rw [load32_eq, load32_eq] at r
    exact r
  room e := by
    subst e
    refine ⟨rfl, h.room_small, fun i hi => ?_⟩
    have := h.room_small
    show t.dst (BitVec.ofNat 64 i).toNat = t.dst i
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem method_runs (h : Call src tab t) (small : tab.length < 2 ^ 31) {p : Core.P} (hp : p.all (fits tape) (fun _ => true) = true) (cov : p.covered Core.cost 0 = true)
    {n : Nat} {Q : Core.State → Prop} (run : Core.isa.Runs Core.ok p (begin tape t) n Q) :
    isa.Runs ok (lower.prog p) t n (fun u => ∃ s, Q s ∧ Rel tape s u) :=
  ((sound tape).runs run hp cov (begin_rel h small tape)).mono (by omega) fun _ h => h

/-- The lengths of the arrays don't change, and only the parser writes to the tape. -/
theorem entries_same {p : Prog isa.Instr isa.Cond} {t u : isa.State} {c : Nat} (h : isa.Exec ok p t u c) : u.entries = t.entries ∧ u.room = t.room := by
  induction h with
  | nil | whileF _ => exact ⟨rfl, rfl⟩
  | @cons i _ s _ _ _ _ ih => exact ⟨ih.1.trans (by cases i <;> rfl), ih.2.trans (by cases i <;> rfl)⟩
  | seq _ _ a b => exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  | iteT _ _ a | iteF _ _ a => exact a
  | whileT _ _ _ a b => exact ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem tapeIn {cap : Nat} (h : Rel true s t) (hs : t.entries = cap) {l : List Entry} (hl : l.length ≤ cap) (ht : TapeAt s.out l) : TapeIn t.tape 0 l := by
  intro j e hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, h2, h3⟩ := h.entries rfl
  obtain ⟨a, b⟩ := tape_reads t (k := j) (by omega)
  obtain ⟨c, d⟩ := h3 j (by omega)
  rw [a, b, ← c, ← d]; exact ht j e hj

theorem tables_small : unescapeTable.length < 2 ^ 31 ∧ strictTable.length < 2 ^ 31 := by
  have e : unescapeTable.length = 512 := by unfold unescapeTable; rw [List.length_ofFn]
  unfold strictTable
  rw [List.length_append, parseTable_length, e]; decide

/-- **The parser.** From any call it finishes in linear time, answers as the contract says and never uses a wrong index. -/
theorem parse_correct {cap : Nat} (h : Call src parseTable t) (hn : src.length ≤ maxInput) (arg_cap : t.l 3 = .ofNat 32 cap) (length : t.entries = cap) :
    isa.Runs ok parse t (parseSteps false src.length) (fun u => ParseOK src cap t.tape u.tape 0 (u.l 2)) := by
  unfold maxInput at hn
  have hc := h.entries_small
  obtain ⟨u, c, e, hle, s, hq, hr⟩ := method_runs h (by rw [parseTable_length]; decide) (tape := true) (p := Core.parse false) (by decide) (Core.parse_covered false)
    (Core.parse_runs (o₀ := (begin true t).out) (by omega) (by omega) ⟨h.input, by show Covers t.tab; rw [h.table]; exact covers_self, by show 8 * t.entries = _; rw [length], h.length, arg_cap, rfl⟩)
  have same := (entries_same e).1.trans length
  refine ⟨u, c, e, hle, ?_⟩
  have k : u.l 2 = s.r 2 := hr.reg 2
  show ParseOK src cap t.tape u.tape 0 (u.l 2)
  rw [k]
  rcases hq with ⟨h1, l, h2, h3, h4, h5, h6⟩ | h' | h'
  · refine .inl ⟨h1, l, h2, h3, h4, tapeIn hr same h3 h5, fun n a b => ?_⟩
    rw [from_zero, hr.byte (by omega)]; exact h6 n a
  · exact .inr (.inl h')
  · exact .inr (.inr h')

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {cap : Nat} (h : Call src strictTable t) (hn : src.length ≤ maxInput) (arg_cap : t.l 3 = .ofNat 32 cap) (length : t.entries = cap) :
    isa.Runs ok strict t (strictSteps false src.length) (fun u => StrictOK src cap u.tape 0 (u.l 2)) := by
  unfold maxInput at hn
  have hc := h.entries_small
  obtain ⟨u, c, e, hle, s, hq, hr⟩ := method_runs h tables_small.2 (tape := true) (p := Core.parseStrict false) (by decide) (Core.strict_covered false)
    (Core.parseStrict_runs (o₀ := (begin true t).out) (by omega) (by omega) ⟨h.input, by show Covers t.tab; rw [h.table]; exact covers_strict, by show 8 * t.entries = _; rw [length], h.length, arg_cap, rfl⟩ h.table)
  have same := (entries_same e).1.trans length
  refine ⟨u, c, e, hle, ?_⟩
  have k : u.l 2 = s.r 2 := hr.reg 2
  show StrictOK src cap u.tape 0 (u.l 2)
  rw [k]
  rcases hq with ⟨h1, l, h2, h3, h4, h5, h6⟩ | h' | h'
  · exact .inl ⟨h1, l, h2, h3, h4, tapeIn hr same h3 h5, h6⟩
  · exact .inr (.inl h')
  · exact .inr (.inr h')

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct (h : Call src unescapeTable t) (hn : src.length ≤ maxInput) (length : t.room = src.length) :
    isa.Runs ok unescape t (99 * src.length + 3) (fun u => UnescapeOK src t.text u.text 0 (u.l 2)) := by
  unfold maxInput at hn
  obtain ⟨u, c, e, hle, s, ⟨h1, h2, h3, h4⟩, hr⟩ := method_runs h tables_small.1 (tape := false) (p := Core.unescape) (by decide) Core.unescape_covered
    (Core.unescape_runs (o₀ := (begin false t).out) (by omega) ⟨h.input, h.table, by show t.room = _; exact length, h.length, rfl⟩)
  have same := (entries_same e).2.trans length
  obtain ⟨_, _, h5⟩ := hr.room rfl
  have at_ : ∀ i < src.length, u.text (0 + .ofNat 64 i) = s.out i := fun i hi => by
    show u.dst (0 + BitVec.ofNat 64 i).toNat = _
    rw [from_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact (h5 i (by omega)).symm
  refine ⟨u, c, e, hle, ?_⟩
  have k : u.l 2 = s.r 2 := hr.reg 2
  show UnescapeOK src t.text u.text 0 (u.l 2)
  rw [k]
  refine ⟨unesc src, by rw [show s.r 2 = _ from h1]; exact Core.toNat_ofNat (by omega), h2, fun i b hi => ?_, fun n a b => ?_, fun d hd => unesc_chars hd, rfl⟩
  · rw [at_ i (by have := (List.getElem?_eq_some_iff.mp hi).1; omega)]; exact h3 i b hi
  · rw [at_ n b, from_zero]; exact h4 n a

end VJson.Java
