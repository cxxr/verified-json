import VJson.Wasm.Code
import VJson.Refine

/-! The WebAssembly routines meet the contract. -/

namespace VJson.Wasm

/-- The locals and memory represent a portable state. `t₀` is the state at entry. -/
structure Rel (L : Layout 32) (t₀ : State) (s : Core.State) (t : State) : Prop where
  reg : ∀ q, t.l (loc q) = s.r q
  out : t.l 0 = L.out.base
  src : t.l 1 = L.src.base
  tab : t.l 11 = L.tab.base
  mem : MemRel L t₀.mem s.src s.tab s.size s.out t.mem
  vars : ∀ i, t.l (vloc i) = s.v i

variable {L : Layout 32} {t₀ t : State} {s : Core.State}

theorem loc_inj : ∀ {a b : Core.Reg}, loc a = loc b → a = b := by decide
theorem loc_ne (d : Core.Reg) : loc d ≠ 0 ∧ loc d ≠ 1 ∧ loc d ≠ 11 ∧ ∀ i, loc d ≠ vloc i := by revert d; decide

theorem vloc_ne : ∀ i, (0 : Local) ≠ vloc i ∧ (1 : Local) ≠ vloc i ∧ (11 : Local) ≠ vloc i := by decide

/-- Writing a portable register. -/
theorem Rel.set (h : Rel L t₀ s t) (d : Core.Reg) (v : BitVec 32) : Rel L t₀ (s.set d v) (t.set (loc d) v) := by
  obtain ⟨h0, h1, h2, h3⟩ := loc_ne d
  refine ⟨fun q => ?_, ?_, ?_, ?_, h.mem, fun i => ?_⟩
  · simp only [Core.State.set, State.set]
    by_cases e : q = d
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun e' => e (loc_inj e')]; exact h.reg q
  · simp only [State.set, Ne.symm h0, ite_false]; exact h.out
  · simp only [State.set, Ne.symm h1, ite_false]; exact h.src
  · simp only [State.set, Ne.symm h2, ite_false]; exact h.tab
  · simp only [State.set, Ne.symm (h3 i), ite_false]; exact h.vars i

theorem self_eq (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat := by simp
theorem shift_index (v : BitVec 32) : v <<< 3 = BitVec.ofNat 32 (8 * v.toNat) := by
  rw [self_eq v, shift_eq, ← self_eq]

theorem shift_mod {k : Nat} (h : k < 32) : (BitVec.ofNat 32 k).toNat % 32 = k := by
  rw [BitVec.toNat_ofNat]; omega

/-- The `v128` locals are scratch. -/
theorem Rel.vector (h : Rel L t₀ s t) (v : VLocal) (x : Vec) : Rel L t₀ s (t.setQ v x) := ⟨h.reg, h.out, h.src, h.tab, h.mem, h.vars⟩

theorem set_l (t : State) (d n : Local) (v : BitVec 32) : (t.set d v).l n = if n = d then v else t.l n := rfl

theorem count_block (h : Rel L t₀ s t) (d : Core.Reg) {b : Nat → Byte} (hb : ∀ j : Fin 16, t.q 0 j = b j.val) :
    Isa.Block (M := isa) (ok L) (count (loc d)) t (Rel L t₀ (s.set d (.ofNat 32 (run (fun k => plainByte (b k)) 16)))) := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = step (.vdrop 1 0 0x5C) (step (.vdrop 1 0 0x22) (step (.vgt 1 0 0x1F) t)) := ⟨_, rfl⟩
  have hm : ∀ j : Fin 16, u.q 1 j = if plainByte (b j.val) then 0xFF else 0 := fun j => by
    rw [hu, plainByte_eq, ← mask_and_not, ← mask_and_not, ← hb j]; rfl
  have hr : Rel L t₀ s u := by rw [hu]; exact ((h.vector 1 _).vector 1 _).vector 1 _
  have h2 := (lowestBit_mask (p := fun k => plainByte (b k)) hm).2
  have e : (step (.opi .add (loc d) (loc d) 1) (step (.bitmask (loc d) 1) u)).l (loc d) = .ofNat 32 ((u.q 1).topBits 16) + .ofNat 32 1 := by
    simp only [step, set_l, ite_true, Op.eval]
  have := ((hr.set d (.ofNat 32 ((u.q 1).topBits 16))).set d (.ofNat 32 ((u.q 1).topBits 16) + .ofNat 32 1)).set d (.ofNat 32 (run (fun k => plainByte (b k)) 16))
  rw [Core.set_set, Core.set_set] at this
  show Rel L t₀ _ (State.set (step (.opi .add (loc d) (loc d) 1) (step (.bitmask (loc d) 1) (step (.vdrop 1 0 0x5C) (step (.vdrop 1 0 0x22) (step (.vgt 1 0 0x1F) t))))) (loc d)
    (.ofNat 32 (lowestBit ((step (.opi .add (loc d) (loc d) 1) (step (.bitmask (loc d) 1) (step (.vdrop 1 0 0x5C) (step (.vdrop 1 0 0x22) (step (.vgt 1 0 0x1F) t))))).l (loc d)))))
  rw [← hu, e, h2]
  simp only [step, set_l, ite_true, Op.eval]
  exact this

theorem sound (L : Layout 32) (t₀ : State) :
    lower.Sound Core.ok (ok L) (Rel L t₀) (fun i => shiftsFit i && Core.readable L i) (fun _ => true) 1 Core.cost := by
  refine ⟨fun i s t hc hi h => ?_, fun c s t _ h => ?_, fun i => by cases i <;> simp [lower, count, Core.cost], fun c => by cases c <;> simp [lower]⟩
  · obtain ⟨hf, hread⟩ : shiftsFit i = true ∧ Core.readable L i = true := by simpa using hc
    cases i with
    | li d imm => exact ⟨trivial, h.set d _⟩
    | mov d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | addi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | subi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | add d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | sub d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | shl d k =>
      have hk : k < 32 := by simpa [shiftsFit] using hf
      exact ⟨trivial, by simp only [step, h.reg, Op.eval, shift_mod hk]; exact h.set d _⟩
    | shr d k =>
      have hk : k < 32 := by simpa [shiftsFit] using hf
      exact ⟨trivial, by simp only [step, h.reg, Op.eval, shift_mod hk]; exact h.set d _⟩
    | low d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | ldsrc d i =>
      obtain ⟨e, hr⟩ := h.mem.load_src hi
      rw [← self_eq] at e hr
      simp only [lower, Isa.Block, ok, step, h.src, h.reg, e]
      exact ⟨hr, h.set d _⟩
    | ldtab d i =>
      obtain ⟨e, hr⟩ := h.mem.load_tab hi
      rw [← self_eq] at e hr
      simp only [lower, Isa.Block, ok, step, h.tab, h.reg, e]
      exact ⟨hr, h.set d _⟩
    | ldw d k f =>
      have hb : 8 * (s.r k).toNat + 8 ≤ s.size := hi
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.load_out (by simpa [Core.readable, Core.noReadBack] using hread) (i := 8 * (s.r k).toNat + 4 * f.val) (by omega) (by omega)
      have e1 := (h.mem.out_addr (i := 8 * (s.r k).toNat) (k := 4) (by decide) (by omega)).1
      have e2 := (h.mem.out_addr (i := 8 * (s.r k).toNat + 4 * f.val) (k := 4) (by decide) (by omega)).1
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, shift_index, e1, BitVec.add_assoc, ← BitVec.ofNat_add, e]
      rw [e2, ← Nat.add_assoc] at hr
      exact ⟨hr, h.set d _⟩
    | stw k f v =>
      have hb : 8 * (s.r k).toNat + 8 ≤ s.size := hi
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.store32_out (i := 8 * (s.r k).toNat + 4 * f.val) (by omega) (by omega) (s.r v)
      have e1 := (h.mem.out_addr (i := 8 * (s.r k).toNat) (k := 4) (by decide) (by omega)).1
      have e2 := (h.mem.out_addr (i := 8 * (s.r k).toNat + 4 * f.val) (k := 4) (by decide) (by omega)).1
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, shift_index, e1, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e2, ← Nat.add_assoc] at hr
      exact ⟨hr, h.reg, h.out, h.src, h.tab, e, h.vars⟩
    | stb j off v =>
      have hb : (s.r j).toNat + off.val < s.size := hi
      obtain ⟨e, hr⟩ := h.mem.store8_out hb (s.r v)
      have e1 := (h.mem.out_addr (i := (s.r j).toNat) (k := 1) (by decide) (by omega)).1
      have e2 := (h.mem.out_addr (i := (s.r j).toNat + off.val) (k := 1) (by decide) (by omega)).1
      have e3 : L.out.base + s.r j + BitVec.ofNat 32 off.val = L.out.base + .ofNat 32 ((s.r j).toNat + off.val) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add, ← self_eq]
      rw [← self_eq] at e1
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, e1, e3]
      rw [e2, ← Nat.add_assoc] at hr
      exact ⟨hr, h.reg, h.out, h.src, h.tab, e, h.vars⟩
    | ldv d i => exact ⟨trivial, by simp only [step, h.vars]; exact h.set d _⟩
    | stv i a =>
      have h0 := vloc_ne i
      refine ⟨trivial, ⟨fun q => ?_, ?_, ?_, ?_, h.mem, fun j => ?_⟩⟩
      · simp only [step, State.set, (loc_ne q).2.2.2 i, ite_false]; exact h.reg q
      · simp only [step, State.set, h0.1, ite_false]; exact h.out
      · simp only [step, State.set, h0.2.1, ite_false]; exact h.src
      · simp only [step, State.set, h0.2.2, ite_false]; exact h.tab
      · simp only [step, State.set, h.reg]
        by_cases e : j = i
        · subst e; simp [Core.step, Core.State.setV]
        · have : vloc j ≠ vloc i := fun h => e (Fin.ext (by simpa [vloc] using h))
          simp only [this, ite_false, Core.step, Core.State.setV, e]; exact h.vars j
    | plain d i =>
      obtain ⟨e, hr⟩ := h.mem.load_vector hi
      have ea : t.l 1 + t.l (loc i) = L.src.base + .ofNat 32 (s.r i).toNat := by rw [h.src, h.reg, ← self_eq]
      refine ⟨by simp only [ok, ea]; exact hr, ?_⟩
      exact count_block (h.vector 0 _) d (b := fun k => s.src.getD ((s.r i).toNat + k) 0) fun j => by
        show t.mem (t.l 1 + t.l (loc i) + .ofNat 32 j.val) = _
        rw [ea]; exact e j.val j.isLt
    | tick => exact h
  · cases c <;> exact ⟨h, by simp only [lower, test, Core.test, h.reg]⟩

/-- What a caller sets up. The table is part of the module. -/
structure Call (L : Layout 32) (src tab : List Byte) (t : State) : Prop where
  layout : L.Valid
  /-- no use of the stack at all -/
  no_stack : L.args.size = 0 ∧ L.frame.size = 0
  arg_out : t.l 0 = L.out.base
  arg_src : t.l 1 = L.src.base
  arg_len : t.l 2 = .ofNat 32 src.length
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab
  pages : 1 ≤ t.pages ∧ t.pages ≤ 65536
  src_heap : heap ≤ L.src.base.toNat
  out_heap : heap ≤ L.out.base.toNat
  src_mapped : L.src.base.toNat + L.src.size ≤ t.pages * 65536
  out_mapped : L.out.base.toNat + L.out.size ≤ t.pages * 65536
  table_end : L.tab.base.toNat + L.tab.size ≤ heap

namespace Call
variable {src tab : List Byte} (h : Call L src tab t)
include h

theorem read_mapped {a k : Nat} (hk : 0 < k) (hr : L.Readable a k) : a + k ≤ t.pages * 65536 := by
  have := h.pages.1; have := h.src_mapped; have := h.out_mapped; have := h.no_stack
  have ht := h.table_end; unfold heap at ht
  rcases hr with hr | ⟨_, hr⟩ | hr | hr | hr <;> unfold Region.Has at hr <;> omega

theorem write_mapped {a k : Nat} (hk : 0 < k) (hw : L.CanWrite a k) :
    heap ≤ a ∧ a + k ≤ t.pages * 65536 := by
  have := h.out_heap; have := h.out_mapped; have := h.no_stack.2
  rcases hw.2 with hw | hw <;> unfold Region.Has at hw <;> omega

/-- The unchanged-memory guarantee protects every export's tables, even with changing input. -/
theorem reserved {a : BitVec 32} (ha : a.toNat < heap) : ¬ L.CanWrite a.toNat 1 ∧ ¬ L.Shared a := by
  refine ⟨fun hw => Nat.not_le_of_lt ha (h.write_mapped (by decide) hw).1, fun hs => ?_⟩
  exact Nat.not_le_of_lt ha (Nat.le_trans h.src_heap hs.1.1)

theorem preserves_tables {m : Mem 32} (hu : L.Unchanged t.mem m) {a : BitVec 32} (ha : a.toNat < heap) :
    m a = t.mem a := hu a (h.reserved ha).1

theorem out_above_tables : isa.test (.lti 0 heap) t = false := by
  change decide (t.l 0 < BitVec.ofNat 32 heap) = false
  rw [h.arg_out, decide_eq_false_iff_not, BitVec.lt_def]
  exact Nat.not_lt.mpr h.out_heap

theorem src_above_tables : isa.test (.lti 1 heap) t = false := by
  change decide (t.l 1 < BitVec.ofNat 32 heap) = false
  rw [h.arg_src, decide_eq_false_iff_not, BitVec.lt_def]
  exact Nat.not_lt.mpr h.src_heap

theorem src_fits : isa.test (.pastEnd 1 2 false) t = false := by
  have hs := h.src_mapped
  simp only [isa, test, h.arg_src, h.arg_len, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false,
    Nat.one_mul, decide_eq_false_iff_not]
  rw [h.src_size] at hs; omega

theorem tape_fits {cap : Nat} (arg : t.l 3 = .ofNat 32 cap) (size : L.out.size = 8 * cap) :
    isa.test (.pastEnd 0 3 true) t = false := by
  have ho := h.out_mapped
  simp only [isa, test, h.arg_out, arg, BitVec.toNat_ofNat, ite_true, decide_eq_false_iff_not]
  omega

theorem text_fits (size : L.out.size = src.length) : isa.test (.pastEnd 0 2 false) t = false := by
  have ho := h.out_mapped
  simp only [isa, test, h.arg_out, h.arg_len, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false,
    Nat.one_mul, decide_eq_false_iff_not]
  omega
end Call

/-- The prefix protected by Call.reserved includes the other two exports' tables. -/
theorem module_layout :
    (tableOffsets funcs 0).map (fun (f, a) => (f.table, a)) =
      [(parseTable, 0), (strictTable, parseTable.length), (unescapeTable, parseTable.length + strictTable.length)] := by
  simp only [funcs, tableOffsets, List.map_cons, List.map_nil, Nat.zero_add]

theorem both {I C : Type} {f g : I → Bool} {c : C → Bool} {p : Prog I C} (hf : p.all f c = true) (hg : p.all g c = true) :
    p.all (fun i => f i && g i) c = true := by
  induction p <;> simp_all [Prog.all]

/-- The portable state that the caller's registers amount to. -/
def start (L : Layout 32) (t : State) (src tab : List Byte) : Core.State :=
  { r := fun q => t.l (loc q), v := fun i => t.l (vloc i), src := src, tab := tab, size := L.out.size,
    out := fun i => t.mem (L.out.base + .ofNat 32 i) }

theorem enter_rel {src tab : List Byte} (v : L.Valid) (h0 : t.l 0 = L.out.base) (h1 : t.l 1 = L.src.base) (h2 : t.table = L.tab.base) (h3 : L.src.size = src.length)
    (h4 : L.tab.size = tab.length) (h5 : t.mem.Holds L.src.base src) (h6 : t.mem.Holds L.tab.base tab) : Rel L t (start L t src tab) (step (.tableAt 11) t) := by
  refine ⟨fun q => ?_, h0, h1, h2, ?_, fun i => ?_⟩
  · have := (loc_ne q).2.2.1
    simp only [step, State.set, this, ite_false, start]
  · exact ⟨v, h3, h4, rfl, h5, h6, fun _ _ => rfl, fun _ _ => rfl⟩
  · have : vloc i ≠ 11 := by revert i; decide
    simp only [step, State.set, this, ite_false, start]


theorem routine_runs {src tab : List Byte} (h : Call L src tab t) {tape : Bool}
    (fits : isa.test (.pastEnd 0 (if tape then 3 else 2) tape) t = false) {p : Core.P} (hshift : p.all shiftsFit (fun _ => true) = true) (cov : p.covered Core.cost 0 = true)
    {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.l 3 →
      Core.isa.Runs Core.ok p s n (fun u => Q u.out (u.r 2))) :
    isa.Runs (ok L) (routine tape p) t (n + 6) (fun u =>
      ∃ out, MemRel L t.mem src tab L.out.size out u.mem ∧ Q out (u.l 0)) := by
  refine .iteF h.out_above_tables (.iteF h.src_above_tables (.iteF h.src_fits (.iteF fits ?_)))
  have hr := enter_rel h.layout h.arg_out h.arg_src h.table h.src_size h.tab_size h.src_mem h.tab_mem
  have run := (sound L t).runs (Core.runs_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)) (both hshift (Core.readable_all hread)) cov hr
  refine Isa.Runs.mono (n := 1 + (1 * n + 1)) ?_ (by omega) (fun _ h => h)
  refine .seq (.block ⟨trivial, ?_⟩)
  refine .seq (run.mono (Nat.le_refl _) ?_)
  rintro v ⟨u, ⟨hq, h1, h2, h3⟩, hv⟩
  have hm := hv.mem; rw [h1, h2, h3] at hm
  refine .block ⟨trivial, u.out, hm, ?_⟩
  simp only [step, State.set, ite_true, hv.reg]; exact hq

/-- **The parser.** From any call that respects the layout it finishes in linear
    time, touches only permitted memory, answers as the contract says and
    leaves everything else as it was. -/
theorem parse_correct {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 32) (arg_cap : t.l 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (ok L) parse t (parseSteps true src.length + 6) (fun u =>
      ParseOK src cap t.mem u.mem L.out.base (u.l 0) ∧ L.Unchanged t.mem u.mem) := by
  unfold maxInput at hn
  refine (routine_runs h (tape := true) (h.tape_fits arg_cap out_size) (p := Core.parse true) (by decide) (Core.parse_covered true) (Q := ParseResult src cap (L.before t.mem)) (.inl read_back) fun s e e3 =>
    Core.parse_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_self, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩).mono (by omega) ?_
  rintro u ⟨out, hm, hq⟩
  exact ⟨hm.parseOK out_size hq, hm.same⟩

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 31) (arg_cap : t.l 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (ok L) strict t (strictSteps true src.length + 6) (fun u =>
      StrictOK src cap u.mem L.out.base (u.l 0) ∧ L.Unchanged t.mem u.mem) := by
  unfold maxInput at hn
  refine (routine_runs h (tape := true) (h.tape_fits arg_cap out_size) (p := Core.parseStrict true) (by decide) (Core.strict_covered true) (Q := StrictResult src cap) (.inl read_back) fun s e e3 =>
    Core.parseStrict_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_strict, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩ e.tab).mono (by omega) ?_
  rintro u ⟨out, hm, hq⟩
  exact ⟨hm.strictOK out_size hq, hm.same⟩

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput)
    (out_size : L.out.size = src.length) :
    isa.Runs (ok L) unescape t (99 * src.length + 9) (fun u =>
      UnescapeOK src t.mem u.mem L.out.base (u.l 0) ∧ L.Unchanged t.mem u.mem) := by
  unfold maxInput at hn
  refine (routine_runs h (tape := false) (h.text_fits out_size) (p := Core.unescape) (by decide) Core.unescape_covered (Q := fun out r => r = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → out i = L.before t.mem i)
      (.inr Core.unescape_noReadBack) fun s e _ =>
    Core.unescape_runs (by omega) ⟨e.input, e.tab, e.size.trans out_size, e.n, e.out⟩).mono (by omega) ?_
  rintro u ⟨out, hm, hq⟩
  exact ⟨hm.unescapeOK out_size (by omega) hq, hm.same⟩

end VJson.Wasm
