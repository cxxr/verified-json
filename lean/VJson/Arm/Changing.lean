import VJson.Arm.Proof
import VJson.RefineChanging

/-! The AArch64 routines when the input changes during the call. -/

namespace VJson.Arm

variable {L : Layout 64} {t₀ t : State} {s : Core.State}

noncomputable def input (L : Layout 64) : Isa.Swaps isa (Mem 64) where
  sw c t := { t with mem := over L c t.mem }
  sw_sw a b t := by simp only [over_over]
  own t := ⟨t.mem, by simp only [over_self]⟩
  test a c t := by cases c <;> rfl

/-- What an instruction may do without the input does not depend on it. -/
theorem quiet (v : L.Valid) (i : Instr) (t : State) (h : ok L.blind i t) (a : Mem 64) :
    ok L i ((input L).sw a t) ∧ ∃ b, step i ((input L).sw a t) = (input L).sw b (step i t) := by
  cases i with
  | ldrb d n m => exact ⟨(blind_read (by decide) h).1, a, congrArg (fun x : Byte => (input L).sw a (t.setW d (x.setWidth 32))) (over_load8 v h)⟩
  | ldr d n off => exact ⟨(blind_read (by decide) h).1, a, congrArg (fun x => (input L).sw a (t.setW d x)) (over_load32 v h)⟩
  | str d n off => obtain ⟨b, e⟩ := over_store32 (L := L) a t.mem (t.x n + .ofNat 64 off) (t.w d); exact ⟨h, b, congrArg (fun m => { t with mem := m }) e⟩
  | ldrq d n m => exact ⟨blind_readable (by decide) h, a, congrArg (fun x => (input L).sw a (t.setQ d x)) (funext fun j => over_loads v (by decide) h j.val j.isLt)⟩
  | strb d n off => obtain ⟨b, e⟩ := over_store8 (L := L) a t.mem (t.x n + .ofNat 64 off) ((t.w d).setWidth 8); exact ⟨h, b, congrArg (fun m => { t with mem := m }) e⟩
  | _ => exact ⟨trivial, a, rfl⟩

/-- `Rel` without the input, from an entry state with some other input. -/
def RelD (L : Layout 64) (t₀ : State) (c : Mem 64) (s : Core.State) (t : State) : Prop := s.src = [] ∧ Rel L.blind ((input L).sw c t₀) s t

theorem relD_sw (v : L.Valid) {c : Mem 64} (h : RelD L t₀ c s t) (a : Mem 64) : ∃ c', RelD L t₀ c' s ((input L).sw a t) := by
  obtain ⟨e, h⟩ := h
  refine ⟨a, e, h.reg, h.out, h.src, h.tab, ?_, h.vars, h.keep⟩
  have m := h.mem; rw [e] at m ⊢
  have := m.sw v a
  simp only [input, over_over] at this; exact this

/-- The portable state and this one agree, whatever the input is by now. -/
abbrev Link (L : Layout 64) (t₀ : State) : Core.State → State → Prop := Linked (N := isa) (RelD L t₀) L.src.size

/-- The instructions that read the input read whatever is there. -/
theorem read (v : L.Valid) (i : Core.Instr) (s : Core.State) (t : State) (hn : Core.noInput i = false) (hi : ∀ s', Core.input.any s s' → Core.ok i s')
    (h : Link L t₀ s t) {Q : State → Prop} {K : List P} {m : Nat}
    (hk : ∀ s' t', Core.input.any s s' → Link L t₀ (Core.step i s') t' → Isa.Safe isa (ok L) (input L).any Q m K t') :
    Isa.Safe isa (ok L) (input L).any Q (2 * Core.cost i + m) (.block (lower.instr i) :: K) t := by
  obtain ⟨hl, c, h⟩ := h
  -- at any moment there is an input that agrees with memory
  have now : ∀ a, ∃ l c', Core.input.any s (s.withSrc l) ∧ l.length = L.src.size ∧ RelD L t₀ c' s.blind ((input L).sw a t) ∧ Rel L ((input L).sw c' t₀) (s.withSrc l) ((input L).sw a t) := by
    intro a
    obtain ⟨c', e, h'⟩ := relD_sw v h a
    obtain ⟨l, h1, h2⟩ := MemRel.unblind v h'.mem
    exact ⟨l, c', Core.any_withSrc s (h1.trans hl.symm), h1, ⟨e, h'⟩, h'.reg, h'.out, h'.src, h'.tab, h2, h'.vars, h'.keep⟩
  cases i with
  | ldsrc d q =>
    have one : ∀ a, ∃ s', Core.input.any s s' ∧ Isa.Block (M := isa) (ok L) (lower.instr (.ldsrc d q)) ((input L).sw a t) (fun u => Link L t₀ (Core.step (.ldsrc d q) s') u) := by
      intro a
      obtain ⟨l, c', hs, h1, _, full⟩ := now a
      refine ⟨_, hs, Isa.Block.mono ((sound L _).instr (.ldsrc d q) _ _ (by simp [Core.readable, Core.noReadBack]) (hi _ hs) full) fun u hu => ⟨h1, c', rfl, hu.reg, hu.out, hu.src, hu.tab, hu.mem.blind, hu.vars, hu.keep⟩⟩
    refine Isa.Safe.mono (n := m + 1) (.instr ?_ ?_) (by simp only [Core.cost]; omega) fun _ h => h
    · rintro t' ⟨a, rfl⟩; obtain ⟨_, _, b⟩ := one a; exact b.1
    · rintro t' ⟨a, rfl⟩; obtain ⟨s', hs, b⟩ := one a; exact .nil (hk s' _ hs b.2)
  | plain d q =>
    -- one load, and then nothing that depends on memory
    refine Isa.Safe.mono (n := (count (loc d)).length + m + 1) (.instr ?_ ?_) (by simp only [count, Core.cost, List.length_cons, List.length_nil]; omega) fun _ h => h
    all_goals
      rintro t' ⟨a, rfl⟩
      obtain ⟨l, c', hs, h1, ⟨_, hb⟩, full⟩ := now a
      obtain ⟨e, hr⟩ := full.mem.load_vector (hi _ hs)
      have ea : ((input L).sw a t).x 1 + ((input L).sw a t).index (loc q) 0 = L.src.base + .ofNat 64 (s.r q).toNat := by
        rw [full.src, full.index, Nat.pow_zero, Nat.one_mul]; rfl
    · show L.Readable (((input L).sw a t).x 1 + ((input L).sw a t).index (loc q) 0).toNat 16
      rw [ea]; exact hr
    · have rest := count_block (hb.vector (v := 24) (by decide) fun j => ((input L).sw a t).mem (((input L).sw a t).x 1 + ((input L).sw a t).index (loc q) 0 + .ofNat 64 j.val)) d
        (b := fun k => l.getD ((s.r q).toNat + k) 0) fun j => by
          show ((input L).sw a t).mem (((input L).sw a t).x 1 + ((input L).sw a t).index (loc q) 0 + .ofNat 64 j.val) = _
          rw [ea]; exact e j.val j.isLt
      obtain ⟨a', ha'⟩ := (input L).own (step (.ldrq 24 1 (loc q)) ((input L).sw a t))
      have := Isa.quiet_block (M := isa) (ok' := ok L.blind) (k := K) (m := m) (Q := Q) (quiet v) rest (fun u b hu => hk (s.withSrc l) _ hs ⟨h1, relD_sw v ⟨rfl, hu⟩ b⟩) a'
      show Isa.Safe isa (ok L) (input L).any Q _ _ (step (.ldrq 24 1 (loc q)) ((input L).sw a t))
      rw [ha']; exact this
  | _ => cases hn

theorem soundD (v : L.Valid) (t₀ : State) : lower.SoundD Core.ok (ok L) Core.input.any (input L).any (Link L t₀) (Core.readable L) 2 Core.cost := by
  refine VJson.soundD (okB := ok L.blind) L.src.size (fun c => ?_) (quiet v) (relD_sw v) fun i s t hn _ hi h => read v i s t hn hi h
  have S := sound L.blind ((input L).sw c t₀)
  refine ⟨fun i s t hf hi h => ?_, fun i s t hg h => ?_, S.size, S.size_cond⟩
  · refine Isa.Block.mono (S.instr i s t hf hi h.2) fun u hu => ⟨?_, hu⟩
    have : (Core.step i s).src = s.src := by cases i <;> rfl
    exact this.trans h.1
  · exact Isa.Block.mono (S.cond i s t hg h.2) fun u hu => ⟨⟨h.1, hu.1⟩, hu.2⟩

theorem routine_changing {src tab : List Byte} (h : Call L src tab t) {p : Core.P} (cov : p.covered Core.cost 0 = true) {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.w 3 → Core.Always p s n (fun u => Q u.out (u.r 2))) :
    isa.Always (ok L) (input L).any (routine p) t (2 * n + 2) (fun u =>
      (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.w 0)) ∧ ∀ r : Reg, 14 ≤ r.val → u.x r = t.x r) := by
  have v := h.layout
  have hr := enter_rel (L := L.blind) (t := t) (src := []) v.blind h.arg_out h.arg_src h.table rfl h.tab_size (fun i b hi => by simp at hi) h.tab_mem
  have run := Core.always_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)
  obtain ⟨a, ha⟩ := (input L).own t
  refine Isa.Always.mono (n := 1 + (2 * n + (1 + 0))) ?_ (by omega) fun _ h => h
  suffices go : ∀ a, Isa.Safe isa (ok L) (input L).any (fun u => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.w 0)) ∧ ∀ r : Reg, 14 ≤ r.val → u.x r = t.x r)
      (1 + (2 * n + (1 + 0))) [.block enter, .seq (lower.prog p) (.block leave)] ((input L).sw a t) by
    have := go a; rw [← ha] at this; exact Isa.Safe.seq this
  intro a
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := enter) (P := Rel L.blind t (start L.blind t [] tab)) (quiet v) ⟨trivial, hr⟩ (fun u b hu => Isa.Safe.seq ?_) a
  have link : Link L t (start L t src tab) ((input L).sw b u) := by
    refine ⟨h.src_size.symm, ?_⟩
    refine relD_sw v (c := t.mem) ⟨rfl, ?_⟩ b
    have : (input L).sw t.mem t = t := by simp only [input, over_self]
    rw [this]; exact hu
  refine Isa.Safe.append (k := [lower.prog p]) ((soundD v t).safe (Q' := fun u => ∃ s, (Q s.out (s.r 2) ∧ s.tab = tab ∧ s.size = L.out.size) ∧ Link L t s u)
    (fun s u h1 h2 => ⟨s, h1, h2⟩) run (by simpa using Core.readable_all hread) (c := 0) (by simpa [Lowering.coveredFrom] using cov) link) ?_
  rintro w ⟨s, ⟨hq, h1, h2⟩, _, c, _, hw⟩
  obtain ⟨d, hd⟩ := (input L).own w
  rw [hd]
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := leave) (P := fun u => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.w 0)) ∧ ∀ r : Reg, 14 ≤ r.val → u.x r = t.x r)
    (quiet v) ⟨trivial, ⟨c, s.out, ?_, ?_⟩, fun r hr => ?_⟩ (fun u b hu => .done ?_) d
  · have := hw.mem; rw [show s.blind.tab = tab from h1, show s.blind.size = L.out.size from h2] at this; exact this
  · show Q s.out ((w.setW 0 (w.w (loc 2))).w 0)
    rw [setW_w, ite_eq_left rfl, hw.reg]; exact hq
  · have : r ≠ 0 := by rintro rfl; exact absurd hr (by decide)
    simp only [step, State.setW, State.setX, this, ite_false]; exact hw.keep r hr
  · obtain ⟨⟨c, out, h1, h2⟩, h3⟩ := hu
    refine ⟨⟨b, out, ?_, h2⟩, h3⟩
    have := h1.sw v b; rw [over_over] at this; exact this

/-- What the environment does to a whole state. -/
def onMem (env : Nat → Mem 64 → Mem 64) (k : Nat) (t : State) : State := { t with mem := env k t.mem }

/-- What holds of memory and registers when a routine returns, whatever happened to the input. -/
theorem finish {src tab : List Byte} (h : Call L src tab t) {p : Core.P} (cov : p.covered Core.cost 0 = true) {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop} {Q' : Mem 64 → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true) (hconf : (routine p).all confined (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.w 3 → Core.Always p s n (fun u => Q u.out (u.r 2)))
    (hq : ∀ {c out m r}, MemRel L.blind (over L c t.mem) [] tab L.out.size out m → Q out r → Q' m r)
    {env : Nat → Mem 64 → Mem 64} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) (routine p) (0, t) (2 * n + 2) (fun u =>
      Q' u.2.mem (u.2.w 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved t u.2) := by
  have A := (routine_changing h cov hread hp)
  have B : isa.Always (safe L) (input L).any (routine p) t (2 * n + 2) _ := Isa.Safe.checked lowVectors (fun s s' ⟨a, e⟩ => by rw [e]; rfl) lowVectors_kept A (by simpa using hconf)
  refine (Isa.Always.disturbed B (env := onMem env) (fun k s => ⟨env k s.mem, congrArg (fun m => { s with mem := m }) (changed_over (he k s.mem))⟩) 0).mono (Nat.le_refl _) ?_
  rintro u ⟨⟨⟨c, out, h1, h2⟩, h3⟩, h4⟩
  exact ⟨hq h1 h2, fun a ha hs => (h1.same a ha).trans (over_not hs), h3, lowVectors_same h4⟩

/-- **The permissive parser on input that changes while it runs.** `env k` is what something else does to
    the input just before instruction `k`. Every access is still permitted, it still finishes, and it still
    leaves everything else as it was. -/
theorem parse_changing {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 32)
    (arg_cap : t.w 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 64 → Mem 64} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) parse (0, t) (2 * parseSteps true src.length + 2) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.w 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved t u.2) := by
  unfold maxInput at hn
  exact (finish h (p := Core.parse true) (Core.parse_covered true) (.inl read_back) (by decide) (fun s e e3 => Core.parse_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_self, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩)
    (fun hm hq => hm.parseInRange out_size hq) he).mono (by omega) fun _ h => h

/-- **The strict parser on input that changes while it runs.** -/
theorem strict_changing {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 31)
    (arg_cap : t.w 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 64 → Mem 64} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) strict (0, t) (2 * changingSteps true src.length cap + 2) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.w 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved t u.2) := by
  unfold maxInput at hn
  exact finish h (p := Core.parseStrict true) (Core.strict_covered true) (.inl read_back) (by decide) (fun s e e3 => Core.parseStrict_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_strict, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩ e.tab)
    (fun hm hq => hm.parseInRange out_size hq) he

/-- **The string decoder on input that changes while it runs.** -/
theorem unescape_changing {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput) (out_size : L.out.size = src.length)
    {env : Nat → Mem 64 → Mem 64} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) unescape (0, t) (208 * src.length + 8) (fun u =>
      UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.w 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved t u.2) := by
  unfold maxInput at hn
  refine (finish h (p := Core.unescape) Core.unescape_covered (.inr Core.unescape_noReadBack) (by decide) (fun s e _ => Core.unescape_always (n := src.length) (by omega) (by rw [e.input]) ⟨rfl, e.tab, by rw [e.input]; exact e.size.trans out_size, by rw [e.input]; exact e.n, e.out⟩)
    (Q' := fun m r => UnescapeInRange src.length t.mem m L.out.base r) (fun hm hq => ⟨hq.1, fun i h1 h2 => (hm.out i (by omega)).trans (hq.2 i h1)⟩) he).mono (by omega) fun _ h => h

end VJson.Arm
