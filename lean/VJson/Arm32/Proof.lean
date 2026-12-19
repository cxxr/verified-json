import VJson.Arm32.Code
import VJson.Refine

/-! The ARMv7 routines meet the contract. -/

namespace VJson.Arm32

def half (t : State) (x : Fin 16 × Bool) : BitVec 32 := if x.2 then (t.d x.1).2 else (t.d x.1).1

/-- The registers and memory represent a portable state. `t₀` is the state at entry. -/
structure Rel (L : Layout 32) (t₀ : State) (s : Core.State) (t : State) : Prop where
  reg : ∀ q, t.r (loc q) = s.r q
  out : t.r 0 = L.out.base
  src : t.r 1 = L.src.base
  tab : t.r 10 = L.tab.base
  mem : MemRel L t₀.mem s.src s.tab s.size s.out t.mem
  vars : ∀ i, half t (vloc i) = s.v i
  keep : ∀ r : Reg, 13 ≤ r.val → t.r r = t₀.r r
  saved : t.d 0 = (t₀.r 4, t₀.r 5) ∧ t.d 1 = (t₀.r 6, t₀.r 7) ∧ t.d 2 = (t₀.r 8, t₀.r 9) ∧ t.d 3 = (t₀.r 10, t₀.r 11)

variable {L : Layout 32} {t₀ t : State} {s : Core.State}

theorem loc_inj : ∀ {a b : Core.Reg}, loc a = loc b → a = b := by decide
theorem loc_ne (d : Core.Reg) : loc d ≠ 0 ∧ loc d ≠ 1 ∧ loc d ≠ 10 ∧ loc d ≠ 11 ∧ (loc d).val < 13 := by
  revert d; decide

theorem vloc_inj : ∀ i j : Core.Var, vloc i = vloc j → i = j := by decide

/-- Writing a portable register. -/
theorem Rel.set (h : Rel L t₀ s t) (d : Core.Reg) (v : BitVec 32) : Rel L t₀ (s.set d v) (t.set (loc d) v) := by
  obtain ⟨h0, h1, h2, _, h4⟩ := loc_ne d
  refine ⟨fun q => ?_, ?_, ?_, ?_, h.mem, h.vars, fun r hr => ?_, h.saved⟩
  · simp only [Core.State.set, State.set]
    by_cases e : q = d
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun e' => e (loc_inj e')]; exact h.reg q
  · simp only [State.set, Ne.symm h0, ite_false]; exact h.out
  · simp only [State.set, Ne.symm h1, ite_false]; exact h.src
  · simp only [State.set, Ne.symm h2, ite_false]; exact h.tab
  · have : r ≠ loc d := by rintro rfl; omega
    simp only [State.set, this, ite_false]; exact h.keep r hr

/-- r11 is scratch. -/
theorem Rel.scratch (h : Rel L t₀ s t) (v : BitVec 32) : Rel L t₀ s (t.set 11 v) := by
  refine ⟨fun q => ?_, h.out, h.src, h.tab, h.mem, h.vars, fun r hr => ?_, h.saved⟩
  · have := (loc_ne q).2.2.2.1
    simp only [State.set, this, ite_false]; exact h.reg q
  · have : r ≠ 11 := by rintro rfl; exact absurd hr (by decide)
    simp only [State.set, this, ite_false]; exact h.keep r hr

theorem scratch_get (t : State) (v : BitVec 32) : (t.set 11 v).r 11 = v := by simp [State.set]

theorem self_eq (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat := by simp

theorem Rel.index (h : Rel L t₀ s t) (q : Core.Reg) (k : Nat) :
    t.r (loc q) <<< k = .ofNat 32 (2 ^ k * (s.r q).toNat) := by
  rw [h.reg q, self_eq (s.r q), shift_eq, ← self_eq]

theorem Rel.index₀ (h : Rel L t₀ s t) (q : Core.Reg) : t.r (loc q) = .ofNat 32 (s.r q).toNat := by
  rw [h.reg q, ← self_eq]

theorem sound (L : Layout 32) (t₀ : State) :
    lower.Sound Core.ok (ok L) (Rel L t₀) (fun i => Core.readable L i && Core.scalar i) (fun _ => true) 2 Core.cost := by
  refine ⟨fun i s t hread hi h => ?_, fun c s t _ h => ?_, fun i => by cases i <;> simp [lower, Core.cost], fun c => by cases c <;> simp [lower]⟩
  · cases i with
    | li d imm => exact ⟨trivial, h.set d _⟩
    | mov d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | addi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | subi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | add d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | sub d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | shl d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | shr d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | low d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | ldsrc d i =>
      obtain ⟨e, hr⟩ := h.mem.load_src hi
      simp only [lower, Isa.Block, ok, step, h.src, h.index₀ i, e]
      exact ⟨hr, h.set d _⟩
    | ldtab d i =>
      obtain ⟨e, hr⟩ := h.mem.load_tab hi
      simp only [lower, Isa.Block, ok, step, h.tab, h.index₀ i, e]
      exact ⟨hr, h.set d _⟩
    | ldw d k f =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.load_out (by simpa [Core.readable, Core.noReadBack, Core.scalar] using hread) (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨trivial, hr, ?_⟩
      show Rel L t₀ (s.set d _) (State.set _ _ (t.mem.load32 _))
      rw [e]
      exact (h.scratch _).set d _
    | stw k f v =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.store32_out (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega) (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add]
      have h' := h.scratch (L.out.base + .ofNat 32 (2 ^ 3 * (s.r k).toNat))
      refine ⟨trivial, hr, h'.reg, h'.out, h'.src, h'.tab, ?_, h'.vars, h'.keep, h'.saved⟩
      rw [h'.reg]; exact e
    | stb j off v =>
      obtain ⟨e, hr⟩ := h.mem.store8_out (i := (s.r j).toNat + off.val) hi (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.pow_zero, Nat.one_mul]
      have h' := h.scratch (L.out.base + .ofNat 32 (s.r j).toNat)
      refine ⟨trivial, hr, h'.reg, h'.out, h'.src, h'.tab, ?_, h'.vars, h'.keep, h'.saved⟩
      rw [h'.reg]; exact e
    | ldv d i => exact ⟨trivial, by simp only [step]; have := h.vars i; unfold half at this; rw [this]; exact h.set d _⟩
    | plain d i => simp [Core.scalar] at hread
    | tick => exact h
    | stv i a =>
      have ne : ∀ k : Fin 16, k.val < 4 → k ≠ (vloc i).1 := by rintro k hk rfl; simp only [vloc] at hk; omega
      refine ⟨trivial, ⟨h.reg, h.out, h.src, h.tab, h.mem, fun j => ?_, h.keep, ?_⟩⟩
      · have hj := h.vars j
        simp only [step, half, h.reg, Core.step, Core.State.setV] at hj ⊢
        by_cases e : j = i
        · subst e; cases (vloc j).2 <;> simp
        · simp only [e, ite_false]
          by_cases e1 : (vloc j).1 = (vloc i).1
          · -- the other half of the same register
            have e2 : (vloc j).2 ≠ (vloc i).2 := fun e2 => e (vloc_inj _ _ (Prod.ext e1 e2))
            rw [e1] at hj ⊢
            simp only [ite_true]
            cases hi : (vloc i).2 <;> cases hj' : (vloc j).2 <;> rw [hi, hj'] at e2 <;> first | exact absurd rfl e2 | skip
            · rw [hj'] at hj; simpa using hj
            · rw [hj'] at hj; simpa using hj
          · simp only [e1, ite_false]; exact hj
      · simp only [step, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ite_false]; exact h.saved
  · cases c <;> exact ⟨h, by simp only [lower, test, Core.test, h.reg]⟩

/-- What a caller sets up. The table is part of the routine. -/
structure Call (L : Layout 32) (src tab : List Byte) (t : State) : Prop where
  layout : L.Valid
  /-- no use of the stack at all -/
  no_stack : L.args.size = 0 ∧ L.frame.size = 0
  arg_out : t.r 0 = L.out.base
  arg_src : t.r 1 = L.src.base
  arg_len : t.r 2 = .ofNat 32 src.length
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab

/-- r4–r11, sp, lr and pc are preserved, and so are the callee-saved d8–d15. -/
def Saved (t u : State) : Prop := (∀ r : Reg, 4 ≤ r.val → r ≠ 12 → u.r r = t.r r) ∧ ∀ d : Fin 16, 8 ≤ d.val → u.d d = t.d d

/-- The floating-point registers no confined instruction writes. -/
def vfp (s : State) : Fin 16 → BitVec 32 × BitVec 32 := fun d => if 8 ≤ d.val then s.d d else (0, 0)

theorem vfp_kept (i : Instr) (s : State) (h : confined i = true) : vfp (step i s) = vfp s := by
  cases i <;> try rfl
  all_goals
    rename_i d _ _
    simp only [confined, Bool.and_eq_true, decide_eq_true_eq] at h
    funext e
    simp only [vfp, step]
    split
    · have : e ≠ d := by rintro rfl; omega
      simp only [this, ite_false]
    · rfl

theorem vfp_same {u : State} (h : vfp u = vfp t) (d : Fin 16) (hd : 8 ≤ d.val) : u.d d = t.d d := by
  have := congrFun h d
  simpa only [vfp, hd, ite_true] using this

/-- The portable state that the caller's registers amount to. -/
def start (L : Layout 32) (t : State) (src tab : List Byte) : Core.State :=
  { r := fun q => t.r (loc q), v := fun i => half t (vloc i), src := src, tab := tab, size := L.out.size,
    out := fun i => t.mem (L.out.base + .ofNat 32 i) }

theorem enter_rel {src tab : List Byte} (v : L.Valid) (h0 : t.r 0 = L.out.base) (h1 : t.r 1 = L.src.base) (h2 : t.table = L.tab.base) (h3 : L.src.size = src.length)
    (h4 : L.tab.size = tab.length) (h5 : t.mem.Holds L.src.base src) (h6 : t.mem.Holds L.tab.base tab) : Rel L t (start L t src tab) (Isa.runBlock (M := isa) enter t) := by
  refine ⟨fun q => ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun r hr => ?_, ?_⟩
  · have := (loc_ne q).2.2.1
    simp only [enter, Isa.runBlock, step, State.set, this, ite_false, start]
  · simpa +decide only [enter, Isa.runBlock, step, State.set, ite_false] using h0
  · simpa +decide only [enter, Isa.runBlock, step, State.set, ite_false] using h1
  · simpa +decide only [enter, Isa.runBlock, step, State.set, ite_true] using h2
  · exact ⟨v, h3, h4, rfl, h5, h6, fun _ _ => rfl, fun _ _ => rfl⟩
  · have ne : ∀ k : Fin 16, k.val < 4 → (vloc i).1 ≠ k := by rintro k hk e; have := congrArg Fin.val e; simp only [vloc] at this; omega
    simp only [enter, Isa.runBlock, step, State.set, half, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ite_false, start]
  · have : r ≠ 10 := by rintro rfl; exact absurd hr (by decide)
    simp only [enter, Isa.runBlock, step, State.set, this, ite_false]
  · simp +decide only [enter, Isa.runBlock, step, State.set, ite_true, ite_false, and_self]


/-- The way out gives back the borrowed registers and leaves the result in r0. -/
theorem leave_block {v : State} (h : Rel L t₀ s v) : Isa.Block (M := isa) (ok L) leave v (fun w =>
    w.mem = v.mem ∧ w.r 0 = s.r 2 ∧ ∀ r : Reg, 4 ≤ r.val → r ≠ 12 → w.r r = t₀.r r) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.saved
  refine ⟨trivial, trivial, trivial, trivial, trivial, rfl, ?_, fun r hr hr' => ?_⟩
  · have : (step (.restore 10 11 3) (step (.restore 8 9 2) (step (.restore 6 7 1) (step (.restore 4 5 0) (step (.mov 0 (loc 2)) v))))).r 0
        = v.r (loc 2) := by simp +decide only [step, State.set, ite_true, ite_false]
    exact this.trans (h.reg 2)
  · show (step (.restore 10 11 3) (step (.restore 8 9 2) (step (.restore 6 7 1) (step (.restore 4 5 0) (step (.mov 0 (loc 2)) v))))).r r = t₀.r r
    simp only [step, State.set, s1, s2, s3, s4]
    by_cases e : r.val < 13
    · have : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by
        revert r; decide
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide only [ite_true, ite_false]
    · have ne : ∀ x : Reg, x.val < 13 → r ≠ x := by rintro x hx rfl; exact e hx
      simp only [ne 11 (by decide), ne 10 (by decide), ne 9 (by decide), ne 8 (by decide), ne 7 (by decide), ne 6 (by decide),
        ne 5 (by decide), ne 4 (by decide), ne 0 (by decide), ite_false]
      exact h.keep r (by omega)

theorem routine_runs {src tab : List Byte} (h : Call L src tab t) {p : Core.P} (cov : p.covered Core.cost 0 = true) (hs : p.all Core.scalar (fun _ => true) = true) {n : Nat}
    {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.r 3 →
      Core.isa.Runs Core.ok p s n (fun u => Q u.out (u.r 2))) :
    isa.Runs (ok L) (routine p) t (2 * n + 10) (fun u =>
      (∃ out, MemRel L t.mem src tab L.out.size out u.mem ∧ Q out (u.r 0)) ∧ ∀ r : Reg, 4 ≤ r.val → r ≠ 12 → u.r r = t.r r) := by
  have hr := enter_rel h.layout h.arg_out h.arg_src h.table h.src_size h.tab_size h.src_mem h.tab_mem
  have run := (sound L t).runs (Core.runs_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)) (Core.readable_scalar hread hs) cov hr
  refine Isa.Runs.mono (n := 5 + (2 * n + 5)) ?_ (by omega) (fun _ h => h)
  refine .seq (.block (Isa.block_of_run (by simp only [enter, Isa.okBlock, ok, and_self]) ?_))
  refine .seq (run.mono (Nat.le_refl _) ?_)
  rintro v ⟨u, ⟨hq, h1, h2, h3⟩, hv⟩
  have hm := hv.mem; rw [h1, h2, h3] at hm
  exact .block (Isa.Block.mono (leave_block hv) fun w ⟨w1, w2, w3⟩ => ⟨⟨u.out, w1 ▸ hm, w2 ▸ hq⟩, w3⟩)

/-- **The parser.** From any call that respects the layout it finishes in linear
    time, touches only permitted memory, answers as the contract says and
    leaves everything else as it was. -/
theorem parse_correct {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 32) (arg_cap : t.r 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) parse t (2 * parseSteps false src.length + 10) (fun u =>
      ParseOK src cap t.mem u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parse false) (Core.parse_covered false) (by decide) (Q := ParseResult src cap (L.before t.mem)) (.inl read_back) fun s e e3 =>
    Core.parse_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_self, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩).checked vfp vfp_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.parseOK out_size hq, hm.same, hs, vfp_same hk⟩

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 31) (arg_cap : t.r 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) strict t (2 * strictSteps false src.length + 10) (fun u =>
      StrictOK src cap u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parseStrict false) (Core.strict_covered false) (by decide) (Q := StrictResult src cap) (.inl read_back) fun s e e3 =>
    Core.parseStrict_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_strict, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩ e.tab).checked vfp vfp_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.strictOK out_size hq, hm.same, hs, vfp_same hk⟩

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput)
    (out_size : L.out.size = src.length) :
    isa.Runs (safe L) unescape t (198 * src.length + 16) (fun u =>
      UnescapeOK src t.mem u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.unescape) Core.unescape_covered (by decide) (Q := fun out r => r = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → out i = L.before t.mem i)
      (.inr Core.unescape_noReadBack) fun s e _ =>
    Core.unescape_runs (by omega) ⟨e.input, e.tab, e.size.trans out_size, e.n, e.out⟩).checked vfp vfp_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.unescapeOK out_size (by omega) hq, hm.same, hs, vfp_same hk⟩

/-- No instruction and no comparison names a register it may not. -/
theorem confined_all : parse.all confined confinedCond = true ∧ strict.all confined confinedCond = true ∧ unescape.all confined confinedCond = true := by decide

/-- The assembler can encode every instruction. -/
theorem encodable_all : parse.all encodable encodableCond = true ∧ strict.all encodable encodableCond = true ∧ unescape.all encodable encodableCond = true := by decide

end VJson.Arm32
