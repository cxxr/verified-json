import VJson.Wasm.Proof
import VJson.RefineChanging

/-! The WebAssembly routines when the input changes during the call. -/

namespace VJson.Wasm

variable {L : Layout 32} {t₀ t : State} {s : Core.State}

noncomputable def input (L : Layout 32) : Isa.Swaps isa (Mem 32) where
  sw c t := { t with mem := over L c t.mem }
  sw_sw a b t := by simp only [over_over]
  own t := ⟨t.mem, by simp only [over_self]⟩
  test a c t := by cases c <;> rfl

/-- An address the module may use does not wrap around. -/
theorem no_wrap (v : L.Valid) {x : BitVec 32} {off k : Nat} (hk : 0 < k) (h : L.blind.CanRead (x.toNat + off) k) : (x + .ofNat 32 off).toNat = x.toNat + off := by
  obtain ⟨_, r, h1, hr⟩ := blind_read hk h
  have := fits v hr; have := h1.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]

/-- What an instruction may do without the input does not depend on it. -/
theorem quiet (v : L.Valid) (i : Instr) (t : State) (h : ok L.blind i t) (a : Mem 32) :
    ok L i ((input L).sw a t) ∧ ∃ b, step i ((input L).sw a t) = (input L).sw b (step i t) := by
  cases i with
  | loadb d b i => exact ⟨(blind_read (by decide) h).1, a, congrArg (fun x : Byte => (input L).sw a (t.set d (x.setWidth 32))) (over_load8 v h)⟩
  | load d b i off =>
    have h' : L.blind.CanRead (t.l b + t.l i <<< 3 + .ofNat 32 off).toNat 4 := by rw [no_wrap v (by decide) h]; exact h
    exact ⟨(blind_read (by decide) h).1, a, congrArg (fun x => (input L).sw a (t.set d x)) (over_load32 v h')⟩
  | store b i off n => obtain ⟨c, e⟩ := over_store32 (L := L) a t.mem (t.l b + t.l i <<< 3 + .ofNat 32 off) (t.l n); exact ⟨h, c, congrArg (fun m => { t with mem := m }) e⟩
  | storeb b i off n => obtain ⟨c, e⟩ := over_store8 (L := L) a t.mem (t.l b + t.l i + .ofNat 32 off) ((t.l n).setWidth 8); exact ⟨h, c, congrArg (fun m => { t with mem := m }) e⟩
  | _ => exact ⟨trivial, a, rfl⟩

/-- `Rel` without the input, from an entry state with some other input. -/
def RelD (L : Layout 32) (t₀ : State) (c : Mem 32) (s : Core.State) (t : State) : Prop := s.src = [] ∧ Rel L.blind ((input L).sw c t₀) s t

theorem relD_sw (v : L.Valid) {c : Mem 32} (h : RelD L t₀ c s t) (a : Mem 32) : ∃ c', RelD L t₀ c' s ((input L).sw a t) := by
  obtain ⟨e, h⟩ := h
  refine ⟨a, e, h.reg, h.out, h.src, h.tab, ?_, h.vars⟩
  have m := h.mem; rw [e] at m ⊢
  have := m.sw v a
  simp only [input, over_over] at this; exact this

/-- The portable state and this one agree, whatever the input is by now. -/
abbrev Link (L : Layout 32) (t₀ : State) : Core.State → State → Prop := Linked (N := isa) (RelD L t₀) L.src.size

/-- The one instruction that reads the input reads whatever is there. -/
theorem read (v : L.Valid) (d q : Core.Reg) (s : Core.State) (t : State) (hi : ∀ s', Core.input.any s s' → Core.ok (.ldsrc d q) s')
    (h : Link L t₀ s t) {Q : State → Prop} {K : List P} {m : Nat}
    (hk : ∀ s' t', Core.input.any s s' → Link L t₀ (Core.step (.ldsrc d q) s') t' → Isa.Safe isa (ok L) (input L).any Q m K t') :
    Isa.Safe isa (ok L) (input L).any Q (1 + m) (.block (lower.instr (.ldsrc d q)) :: K) t := by
  obtain ⟨hl, c, h⟩ := h
  -- at any moment there is an input that agrees with memory
  have now : ∀ a, ∃ s', Core.input.any s s' ∧ Isa.Block (M := isa) (ok L) (lower.instr (.ldsrc d q)) ((input L).sw a t) (fun u => Link L t₀ (Core.step (.ldsrc d q) s') u) := by
    intro a
    obtain ⟨c', _, h'⟩ := relD_sw v h a
    obtain ⟨l, h1, h2⟩ := MemRel.unblind v h'.mem
    have hs := Core.any_withSrc s (h1.trans hl.symm)
    have full : Rel L ((input L).sw c' t₀) (s.withSrc l) ((input L).sw a t) := ⟨h'.reg, h'.out, h'.src, h'.tab, h2, h'.vars⟩
    refine ⟨_, hs, Isa.Block.mono ((sound L _).instr (.ldsrc d q) _ _ (by simp [shiftsFit, Core.readable, Core.noReadBack]) (hi _ hs) full) fun u hu => ⟨h1, c', rfl, hu.reg, hu.out, hu.src, hu.tab, hu.mem.blind, hu.vars⟩⟩
  refine Isa.Safe.mono (n := m + 1) (.instr ?_ ?_) (by omega) fun _ h => h
  · rintro t' ⟨a, rfl⟩; obtain ⟨_, _, b⟩ := now a; exact b.1
  · rintro t' ⟨a, rfl⟩; obtain ⟨s', hs, b⟩ := now a; exact .nil (hk s' _ hs b.2)

theorem soundD (v : L.Valid) (t₀ : State) : lower.SoundD Core.ok (ok L) Core.input.any (input L).any (Link L t₀) (fun i => shiftsFit i && Core.readable L i) 1 := by
  refine VJson.soundD (okB := ok L.blind) L.src.size (fun c => ?_) (quiet v) (relD_sw v) fun d q s t _ hi h => read v d q s t hi h
  have S := sound L.blind ((input L).sw c t₀)
  refine ⟨fun i s t hf hi h => ?_, fun i s t hg h => ?_, S.size, S.size_cond⟩
  · refine Isa.Block.mono (S.instr i s t hf hi h.2) fun u hu => ⟨?_, hu⟩
    have : (Core.step i s).src = s.src := by cases i <;> rfl
    exact this.trans h.1
  · exact Isa.Block.mono (S.cond i s t hg h.2) fun u hu => ⟨⟨h.1, hu.1⟩, hu.2⟩

theorem routine_changing {src tab : List Byte} (h : Call L src tab t) {p : Core.P} (hshift : p.all shiftsFit (fun _ => true) = true) {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.l 3 → Core.Always p s n (fun u => Q u.out (u.r 2))) :
    isa.Always (ok L) (input L).any (routine p) t (n + 2) (fun u =>
      (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.l 0))) := by
  have v := h.layout
  have hr := enter_rel (L := L.blind) (t := t) (src := []) v.blind h.arg_out h.arg_src h.table rfl h.tab_size (fun i b hi => by simp at hi) h.tab_mem
  have run := Core.always_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)
  obtain ⟨a, ha⟩ := (input L).own t
  refine Isa.Always.mono (n := 1 + (1 * n + (1 + 0))) ?_ (by omega) fun _ h => h
  suffices go : ∀ a, Isa.Safe isa (ok L) (input L).any (fun u => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.l 0)))
      (1 + (1 * n + (1 + 0))) [.block [.tableAt 11], .seq (lower.prog p) (.block [.copy 0 (loc 2)])] ((input L).sw a t) by
    have := go a; rw [← ha] at this; exact Isa.Safe.seq this
  intro a
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := [.tableAt 11]) (P := Rel L.blind t (start L.blind t [] tab)) (quiet v) ⟨trivial, hr⟩ (fun u b hu => Isa.Safe.seq ?_) a
  have link : Link L t (start L t src tab) ((input L).sw b u) := by
    refine ⟨h.src_size.symm, ?_⟩
    refine relD_sw v (c := t.mem) ⟨rfl, ?_⟩ b
    have : (input L).sw t.mem t = t := by simp only [input, over_self]
    rw [this]; exact hu
  refine Isa.Safe.append (k := [lower.prog p]) ((soundD v t).safe (Q' := fun u => ∃ s, (Q s.out (s.r 2) ∧ s.tab = tab ∧ s.size = L.out.size) ∧ Link L t s u)
    (fun s u h1 h2 => ⟨s, h1, h2⟩) run (by simpa using both hshift (Core.readable_all hread)) link) ?_
  rintro w ⟨s, ⟨hq, h1, h2⟩, _, c, _, hw⟩
  obtain ⟨d, hd⟩ := (input L).own w
  rw [hd]
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := [.copy 0 (loc 2)]) (P := fun u => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.l 0)))
    (quiet v) ⟨trivial, c, s.out, ?_, ?_⟩ (fun u b hu => .done ?_) d
  · have := hw.mem; rw [show s.blind.tab = tab from h1, show s.blind.size = L.out.size from h2] at this; exact this
  · simp only [step, State.set, ite_true, hw.reg]; exact hq
  · obtain ⟨c, out, h1, h2⟩ := hu
    refine ⟨b, out, ?_, h2⟩
    have := h1.sw v b; rw [over_over] at this; exact this

/-- What the environment does to a whole state. -/
def onMem (env : Nat → Mem 32 → Mem 32) (k : Nat) (t : State) : State := { t with mem := env k t.mem }

/-- What holds of memory and registers when a routine returns, whatever happened to the input. -/
theorem finish {src tab : List Byte} (h : Call L src tab t) {p : Core.P} {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop} {Q' : Mem 32 → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true) (hshift : p.all shiftsFit (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.l 3 → Core.Always p s n (fun u => Q u.out (u.r 2)))
    (hq : ∀ {c out m r}, MemRel L.blind (over L c t.mem) [] tab L.out.size out m → Q out r → Q' m r)
    {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (ok L) (onMem env)) (routine p) (0, t) (n + 2) (fun u =>
      Q' u.2.mem (u.2.l 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a)) := by
  refine (Isa.Always.disturbed (routine_changing h hshift hread hp) (env := onMem env) (fun k s => ⟨env k s.mem, congrArg (fun m => { s with mem := m }) (changed_over (he k s.mem))⟩) 0).mono (Nat.le_refl _) ?_
  rintro u ⟨c, out, h1, h2⟩
  exact ⟨hq h1 h2, fun a ha hs => (h1.same a ha).trans (over_not hs)⟩

/-- **The permissive parser on input that changes while it runs.** `env k` is what something else does to
    the input just before instruction `k`. Every access is still permitted, it still finishes, and it still
    leaves everything else as it was. -/
theorem parse_changing {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 32)
    (arg_cap : t.l 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (ok L) (onMem env)) parse (0, t) (46 * src.length + 60) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.l 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a)) := by
  unfold maxInput at hn
  exact (finish h (p := Core.parse) (.inl read_back) (by decide) (fun s e e3 => Core.parse_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_self, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩)
    (fun hm hq => hm.parseInRange out_size hq) he).mono (by omega) fun _ h => h

/-- **The strict parser on input that changes while it runs.** -/
theorem strict_changing {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 31)
    (arg_cap : t.l 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (ok L) (onMem env)) strict (0, t) (changingSteps src.length cap + 2) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.l 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a)) := by
  unfold maxInput at hn
  exact finish h (p := Core.parseStrict) (.inl read_back) (by decide) (fun s e e3 => Core.parseStrict_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_strict, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩ e.tab)
    (fun hm hq => hm.parseInRange out_size hq) he

/-- **The string decoder on input that changes while it runs.** -/
theorem unescape_changing {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput) (out_size : L.out.size = src.length)
    {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (ok L) (onMem env)) unescape (0, t) (104 * src.length + 5) (fun u =>
      UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.l 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a)) := by
  unfold maxInput at hn
  refine (finish h (p := Core.unescape) (.inr Core.unescape_noReadBack) (by decide) (fun s e _ => Core.unescape_always (n := src.length) (by omega) (by rw [e.input]) ⟨rfl, e.tab, by rw [e.input]; exact e.size.trans out_size, by rw [e.input]; exact e.n, e.out⟩)
    (Q' := fun m r => UnescapeInRange src.length t.mem m L.out.base r) (fun hm hq => ⟨hq.1, fun i h1 h2 => (hm.out i (by omega)).trans (hq.2 i h1)⟩) he).mono (by omega) fun _ h => h

end VJson.Wasm
