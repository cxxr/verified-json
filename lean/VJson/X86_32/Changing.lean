import VJson.X86_32.Proof
import VJson.RefineChanging

/-! The i686 routines when the input changes during the call. -/

namespace VJson.X86_32

variable {L : Layout 32} {t₀ t : State} {s : Core.State} {args : Nat}

noncomputable def input (L : Layout 32) : Isa.Swaps isa (Mem 32) where
  sw c t := { t with mem := over L c t.mem }
  sw_sw a b t := by simp only [over_over]
  own t := ⟨t.mem, by simp only [over_self]⟩
  test a c t := by cases c <;> rfl

/-- What an instruction may do without the input does not depend on it. -/
theorem quiet (v : L.Valid) (i : Instr) (t : State) (h : ok L.blind i t) (a : Mem 32) :
    ok L i ((input L).sw a t) ∧ ∃ b, step i ((input L).sw a t) = (input L).sw b (step i t) := by
  cases i with
  | loadb d b i => exact ⟨⟨(blind_read (by decide) h.1).1, h.2⟩, a, congrArg (fun x : Byte => (input L).sw a (t.set d (x.setWidth 32))) (over_load8 v h.1)⟩
  | load d b off => exact ⟨⟨(blind_read (by decide) h.1).1, h.2⟩, a, congrArg (fun x => (input L).sw a (t.set d x)) (over_load32 v h.1)⟩
  | store b off n => obtain ⟨c, e⟩ := over_store32 (L := L) a t.mem (t.r b + .ofNat 32 off) (t.r n); exact ⟨h, c, congrArg (fun m => { t with mem := m }) e⟩
  | storeb b off n => obtain ⟨c, e⟩ := over_store8 (L := L) a t.mem (t.r b + .ofNat 32 off) ((t.r n).setWidth 8); exact ⟨h, c, congrArg (fun m => { t with mem := m }) e⟩
  | getTable d => obtain ⟨c, e⟩ := over_store32 (L := L) a t.mem (t.r 4 - .ofNat 32 4) t.here; exact ⟨h, c, congrArg (fun m => { t.set d t.table with mem := m }) e⟩
  | addi d imm => exact ⟨h, a, rfl⟩
  | subi d imm => exact ⟨h, a, rfl⟩
  | _ => exact ⟨trivial, a, rfl⟩

/-- A frame word is not part of the input. -/
theorem word_sw (v : L.Valid) (h : Rel L.blind t₀ s t) {i : Nat} (hi : i ≤ 18) (a : Mem 32) : ((input L).sw a t).word i = t.word i :=
  over_load32 v ⟨(h.slot hi).2.2.1, .inr (.inr (.inr (.inr (h.slot hi).2.1)))⟩

/-- `Rel` without the input, from an entry state with some other input. -/
def RelD (L : Layout 32) (t₀ : State) (c : Mem 32) (s : Core.State) (t : State) : Prop := s.src = [] ∧ Rel L.blind ((input L).sw c t₀) s t

theorem relD_sw (v : L.Valid) {c : Mem 32} (h : RelD L t₀ c s t) (a : Mem 32) : ∃ c', RelD L t₀ c' s ((input L).sw a t) := by
  obtain ⟨e, h⟩ := h
  have w : ∀ {i}, i ≤ 18 → ((input L).sw a t).word i = t.word i := fun hi => word_sw v h hi a
  refine ⟨a, e, h.sp, h.size, h.regs, fun q i hq => (w (by have := (loc_slot q i hq).2; omega)).trans (h.slots q i hq), (w (by decide)).trans h.out, h.src, h.tab, ?_,
    fun i => (w (by omega)).trans (h.vars i), ?_⟩
  · have m := h.mem; rw [e] at m ⊢
    have := m.sw v a
    simp only [input, over_over] at this; exact this
  · rw [w (by decide), w (by decide), w (by decide), w (by decide)]; exact h.saved

/-- The portable state and this one agree, whatever the input is by now. -/
abbrev Link (L : Layout 32) (t₀ : State) : Core.State → State → Prop := Linked (N := isa) (RelD L t₀) L.src.size

/-- The one instruction that reads the input reads whatever is there. -/
theorem read (v : L.Valid) (d q : Core.Reg) (s : Core.State) (t : State) (hi : ∀ s', Core.input.any s s' → Core.ok (.ldsrc d q) s')
    (h : Link L t₀ s t) {Q : State → Prop} {K : List P} {m : Nat}
    (hk : ∀ s' t', Core.input.any s s' → Link L t₀ (Core.step (.ldsrc d q) s') t' → Isa.Safe isa (ok L) (input L).any Q m K t') :
    Isa.Safe isa (ok L) (input L).any Q (5 + m) (.block (lower.instr (.ldsrc d q)) :: K) t := by
  obtain ⟨hl, c, h⟩ := h
  obtain ⟨a, ha⟩ := (input L).own t
  refine Isa.Safe.mono (n := 1 + (1 + (1 + m))) ?_ (by omega) fun _ h => h
  show Isa.Safe isa _ _ Q _ (.block ([X86_32.fetch 7 q] ++ [.loadb 2 6 7, X86_32.put d 2]) :: K) t
  refine .blocks ?_
  -- the index goes to edi
  obtain ⟨o1, e1⟩ := h.2.fetch 7 q
  have first := Isa.quiet_block (M := isa) (W := input L) (ok := ok L) (ok' := ok L.blind) (is := [X86_32.fetch 7 q]) (P := fun u => RelD L t₀ c s.blind u ∧ u.r 7 = s.r q) (Q := Q)
    (k := .block ([.loadb 2 6 7] ++ [X86_32.put d 2]) :: K) (m := 1 + (1 + m)) (quiet v) (t := t) ⟨o1, by
      show RelD L t₀ c s.blind (step _ t) ∧ (step _ t).r 7 = _
      rw [e1]; exact ⟨⟨h.1, h.2.scratch (.inr rfl) _⟩, by simp only [set_get, ite_true]; rfl⟩⟩ ?_ a
  · rw [← ha] at first; exact first
  rintro u b ⟨hu, h7⟩
  refine .blocks ?_
  rw [Nat.add_comm 1 (1 + m)]
  -- then the byte that is there at that moment is loaded
  have now : ∀ a, ∃ (l : List Byte) (c' : Mem 32), l.length = s.src.length ∧ Rel L.blind ((input L).sw c' t₀) s.blind ((input L).sw a u) ∧ ((input L).sw a u).mem.Holds L.src.base l ∧
      MemRel L ((input L).sw c' t₀).mem l s.tab s.size s.out ((input L).sw a u).mem := by
    intro a
    obtain ⟨c', _, h'⟩ := relD_sw v hu a
    obtain ⟨l, h1, h2⟩ := MemRel.unblind v h'.mem
    exact ⟨l, c', h1.trans hl.symm, h', h2.src, h2⟩
  have addr : ∀ a, ((input L).sw a u).r 6 + ((input L).sw a u).r 7 = L.src.base + .ofNat 32 (s.r q).toNat := fun a => by
    show u.r 6 + u.r 7 = _
    rw [h7, hu.2.src, ← self_eq]; rfl
  refine .instr ?_ ?_ <;> rintro t' ⟨a, rfl⟩ <;> rw [(input L).sw_sw] <;> obtain ⟨l, c', h1, h2, h3, h4⟩ := now a
  · have hs := hi _ (Core.any_withSrc s h1)
    have := (h4.load_src (i := (s.r q).toNat) hs).2
    show L.CanRead (((input L).sw a u).r 6 + ((input L).sw a u).r 7).toNat 1 ∧ live L _ (((input L).sw a u).r 6 + ((input L).sw a u).r 7).toNat 1
    rw [addr]
    exact ⟨this, input_not_frame v.src_fits v.frame_src (by rw [← h1.trans hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hs)⟩
  · have hs := hi _ (Core.any_withSrc s h1)
    have e := (h4.load_src (i := (s.r q).toNat) hs).1
    -- and stored where the portable register lives
    obtain ⟨x, hx⟩ : ∃ x, x = ((((input L).sw a u).mem (((input L).sw a u).r 6 + ((input L).sw a u).r 7)).setWidth 32 : BitVec 32) := ⟨_, rfl⟩
    have hstep : step (.loadb 2 6 7) ((input L).sw a u) = ((input L).sw a u).set 2 x := by rw [hx]; rfl
    show Isa.Safe isa (ok L) (input L).any Q _ _ (step (.loadb 2 6 7) ((input L).sw a u))
    rw [hstep]
    have h5 := h2.scratch (x := 2) (.inl rfl) x
    obtain ⟨o2, r2⟩ := h5.put (x := 2) (q := d) (v := x) (by simp only [set_get, ite_true])
    obtain ⟨a', ha'⟩ := (input L).own (((input L).sw a u).set 2 x)
    have last := Isa.quiet_block (M := isa) (W := input L) (ok := ok L) (ok' := ok L.blind) (is := [X86_32.put d 2]) (P := RelD L t₀ c' (s.blind.set d x)) (Q := Q)
      (k := K) (m := m) (quiet v) (t := ((input L).sw a u).set 2 x) ⟨o2, ⟨rfl, r2⟩⟩ ?_ a'
    · rw [← ha'] at last; exact .nil last
    · intro w b hw
      refine hk (s.withSrc l) _ (Core.any_withSrc s h1) ⟨(Core.step_length _ _).trans (h1.trans hl), ?_⟩
      obtain ⟨c'', h''⟩ := relD_sw v hw b
      refine ⟨c'', ?_⟩
      have : (Core.step (.ldsrc d q) (s.withSrc l)).blind = s.blind.set d x := by
        have hv : x = (l.getD (s.r q).toNat 0).setWidth 32 := by rw [hx, addr, e]
        rw [hv]; rfl
      rw [this]; exact h''

theorem soundD (v : L.Valid) (t₀ : State) : lower.SoundD Core.ok (ok L) Core.input.any (input L).any (Link L t₀) (fun i => Core.readable L i && Core.scalar i) 5 Core.cost := by
  refine VJson.soundD (okB := ok L.blind) L.src.size (fun c => ?_) (quiet v) (relD_sw v) fun i s t hn hf hi h => by
    cases i with
    | ldsrc d q => exact read v d q s t hi h
    | plain d q => simp [Core.scalar] at hf
    | _ => cases hn
  have S := sound L.blind ((input L).sw c t₀)
  refine ⟨fun i s t hf hi h => ?_, fun i s t hg h => ?_, S.size, S.size_cond⟩
  · refine Isa.Block.mono (S.instr i s t hf hi h.2) fun u hu => ⟨?_, hu⟩
    have : (Core.step i s).src = s.src := by cases i <;> rfl
    exact this.trans h.1
  · exact Isa.Block.mono (S.cond i s t hg h.2) fun u hu => ⟨⟨h.1, hu.1⟩, hu.2⟩

theorem routine_changing {src tab : List Byte} (h : Call L args src tab t) (hargs : 3 ≤ args) {last : Nat} (hlast : last < args) {p : Core.P} (cov : p.covered Core.cost 0 = true) (hp1 : p.all Core.scalar (fun _ => true) = true) {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4)) → Core.Always p s n (fun u => Q u.out (u.r 2))) :
    isa.Always (ok L) (input L).any (routine (4 * last + 80) p) t (5 * n + 19) (fun u =>
      (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.r 0)) ∧ ∀ x : Reg, 3 ≤ x.val → u.r x = t.r x) := by
  have v := h.layout
  have e := h.enters
  have hsp : t.r 4 - BitVec.ofNat 32 76 = L.frame.base + .ofNat 32 4 := by
    rw [h.frame]; simp only
    bv_omega
  -- entering does not depend on the input either
  have hr := enter_block (L := L.blind) (src := []) ⟨v.blind, e.room, e.frame, e.args_at, e.arg_out, e.arg_src, e.arg_len, e.table, rfl, e.tab_size, fun i b hi => by simp at hi, e.tab_mem⟩ hargs hlast
  obtain ⟨a, ha⟩ := (input L).own t
  refine Isa.Always.mono (n := 13 + (5 * n + (6 + 0))) ?_ (by omega) fun _ h => h
  suffices go : ∀ a, Isa.Safe isa (ok L) (input L).any (fun u => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.r 0)) ∧ ∀ x : Reg, 3 ≤ x.val → u.r x = t.r x)
      (13 + (5 * n + (6 + 0))) [.block (enter (4 * last + 80)), .seq (lower.prog p) (.block leave)] ((input L).sw a t) by
    have := go a; rw [← ha] at this; exact Isa.Safe.seq this
  intro a
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := enter (4 * last + 80)) (quiet v) hr (fun u b hu => Isa.Safe.seq ?_) a
  obtain ⟨s, hs, s1, s2, s3, s4, s5, s6⟩ := hu
  -- the same state, with the input it started with
  have run := Core.always_const (hp (s.withSrc src) ⟨rfl, s2, s3, s5, s4⟩ s6)
  have link : Link L t (s.withSrc src) ((input L).sw b u) := by
    refine ⟨h.src_size.symm, ?_⟩
    have hb : (s.withSrc src).blind = s := by cases s; simp only at s1; subst s1; rfl
    rw [hb]
    refine relD_sw v (c := t.mem) ⟨s1, ?_⟩ b
    have : (input L).sw t.mem t = t := by simp only [input, over_self]
    rw [this]; exact hs
  refine Isa.Safe.append (k := [lower.prog p]) ((soundD v t).safe (Q' := fun u => ∃ s, (Q s.out (s.r 2) ∧ s.tab = tab ∧ s.size = L.out.size) ∧ Link L t s u)
    (fun s u ⟨h1, h2, h3⟩ h4 => ⟨s, ⟨h1, h2.trans s2, h3.trans s3⟩, h4⟩) run (by simpa using Core.readable_scalar hread hp1) (c := 0) (by simpa [Lowering.coveredFrom] using cov) link) ?_
  rintro w ⟨s, ⟨hq, h1, h2⟩, _, c, _, hw⟩
  obtain ⟨d, hd⟩ := (input L).own w
  rw [hd]
  refine Isa.quiet_block (M := isa) (ok' := ok L.blind) (is := leave) (P := fun u : State => (∃ c out, MemRel L.blind (over L c t.mem) [] tab L.out.size out u.mem ∧ Q out (u.r 0)) ∧ ∀ x : Reg, 3 ≤ x.val → u.r x = t.r x)
    (quiet v) (Isa.Block.mono (leave_block hw hsp h.room) fun u ⟨u1, u2, u3⟩ => ⟨⟨c, s.out, ?_, by rw [u2]; exact hq⟩, u3⟩) (fun u b hu => .done ?_) d
  · have := hw.mem; rw [show s.blind.tab = tab from h1, show s.blind.size = L.out.size from h2] at this; rw [u1]; exact this
  · obtain ⟨⟨c, out, h1, h2⟩, h3⟩ := hu
    refine ⟨⟨b, out, ?_, h2⟩, h3⟩
    have := h1.sw v b; rw [over_over] at this; exact this

/-- What the environment does to a whole state. -/
def onMem (env : Nat → Mem 32 → Mem 32) (k : Nat) (t : State) : State := { t with mem := env k t.mem }

/-- What holds of memory and registers when a routine returns, whatever happened to the input. -/
theorem finish {src tab : List Byte} (h : Call L args src tab t) (hargs : 3 ≤ args) {last : Nat} (hlast : last < args) {p : Core.P} (cov : p.covered Core.cost 0 = true) (hp1 : p.all Core.scalar (fun _ => true) = true) {n : Nat} {Q : (Nat → Byte) → BitVec 32 → Prop} {Q' : Mem 32 → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true) (hconf : (routine (4 * last + 80) p).all confined (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4)) → Core.Always p s n (fun u => Q u.out (u.r 2)))
    (hq : ∀ {c out m r}, MemRel L.blind (over L c t.mem) [] tab L.out.size out m → Q out r → Q' m r)
    {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) (routine (4 * last + 80) p) (0, t) (5 * n + 19) (fun u =>
      Q' u.2.mem (u.2.r 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved args t u.2) := by
  have A := (routine_changing h hargs hlast cov hp1 hread hp)
  have B : isa.Always (safe L) (input L).any (routine (4 * last + 80) p) t (5 * n + 19) _ := Isa.Safe.checked (fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl) A (by simpa using hconf)
  refine (Isa.Always.disturbed B (env := onMem env) (fun k s => ⟨env k s.mem, congrArg (fun m => { s with mem := m }) (changed_over (he k s.mem))⟩) 0).mono (Nat.le_refl _) ?_
  rintro u ⟨⟨⟨c, out, h1, h2⟩, h3⟩, _⟩
  refine ⟨hq h1 h2, fun a ha hs => (h1.same a ha).trans (over_not hs), h3, fun i hi => ?_⟩
  -- the return address and the arguments are out of reach of the routine and of the environment
  by_cases h4 : i < 4
  · have e := addr_toNat h.layout.ret_fits (i := i) (by rw [h.return_slot]; exact h4)
    have hret : L.ret.Has (L.ret.base + BitVec.ofNat 32 i).toNat 1 := by rw [e, h.return_slot]; constructor <;> simp only <;> omega
    have hb : L.ret.base = t.r 4 := by rw [h.return_slot]
    rw [← hb]
    exact (h1.same.region h.layout.out_ret h.layout.frame_ret hret).trans (over_not fun hs => hs.2.2.2 hret)
  · have e := addr_toNat h.layout.args_fits (i := i - 4) (by rw [h.args_at]; simp only; omega)
    have e' : L.args.base + BitVec.ofNat 32 (i - 4) = t.r 4 + .ofNat 32 i := by
      rw [h.args_at]; simp only
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 + (i - 4) = i by omega]
    have harg : L.args.Has (t.r 4 + BitVec.ofNat 32 i).toNat 1 := by
      rw [← e', e]
      have : L.args.size = 4 * args := by rw [h.args_at]
      constructor <;> omega
    exact (h1.same.region h.layout.out_args h.layout.frame_args harg).trans (over_not fun hs => hs.2.2.1 harg)

/-- **The permissive parser on input that changes while it runs.** `env k` is what something else does to
    the input just before instruction `k`. Every access is still permitted, it still finishes, and it still
    leaves everything else as it was. -/
theorem parse_changing {src : List Byte} {cap : Nat} (h : Call L 4 src parseTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 32)
    (arg_cap : t.mem.load32 (t.r 4 + .ofNat 32 16) = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) parse (0, t) (5 * parseSteps false src.length + 19) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved 4 t u.2) := by
  unfold maxInput at hn
  exact (finish h (by omega) (last := 3) (by omega) (p := Core.parse false) (Core.parse_covered false) (by decide) (.inl read_back) (by decide) (fun s e e3 => Core.parse_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_self, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩)
    (fun hm hq => hm.parseInRange out_size hq) he).mono (by omega) fun _ h => h

/-- **The strict parser on input that changes while it runs.** -/
theorem strict_changing {src : List Byte} {cap : Nat} (h : Call L 4 src strictTable t) (hn : src.length ≤ maxInput) (hcap : cap < 2 ^ 31)
    (arg_cap : t.mem.load32 (t.r 4 + .ofNat 32 16) = .ofNat 32 cap) (out_size : L.out.size = 8 * cap) (read_back : L.readOut = true) {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) strict (0, t) (5 * changingSteps false src.length cap + 19) (fun u =>
      ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved 4 t u.2) := by
  unfold maxInput at hn
  exact finish h (by omega) (last := 3) (by omega) (p := Core.parseStrict false) (Core.strict_covered false) (by decide) (.inl read_back) (by decide) (fun s e e3 => Core.parseStrict_always (n := src.length) (by omega) hcap (by rw [e.input]) ⟨rfl, e.tab ▸ covers_strict, e.size.trans out_size, by rw [e.input]; exact e.n, e3.trans arg_cap, e.out⟩ e.tab)
    (fun hm hq => hm.parseInRange out_size hq) he

/-- **The string decoder on input that changes while it runs.** -/
theorem unescape_changing {src : List Byte} (h : Call L 3 src unescapeTable t) (hn : src.length ≤ maxInput) (out_size : L.out.size = src.length)
    {env : Nat → Mem 32 → Mem 32} (he : ∀ k m, L.InputChanged m (env k m)) :
    (isa.disturbed (onMem env)).Runs (Isa.okDisturbed isa (safe L) (onMem env)) unescape (0, t) (520 * src.length + 34) (fun u =>
      UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.r 0) ∧ (∀ a, ¬ L.CanWrite a.toNat 1 → ¬ L.Shared a → u.2.mem a = t.mem a) ∧ Saved 3 t u.2) := by
  unfold maxInput at hn
  refine (finish h (by omega) (last := 2) (by omega) (p := Core.unescape) Core.unescape_covered (by decide) (.inr Core.unescape_noReadBack) (by decide) (fun s e _ => Core.unescape_always (n := src.length) (by omega) (by rw [e.input]) ⟨rfl, e.tab, by rw [e.input]; exact e.size.trans out_size, by rw [e.input]; exact e.n, e.out⟩)
    (Q' := fun m r => UnescapeInRange src.length t.mem m L.out.base r) (fun hm hq => ⟨hq.1, fun i h1 h2 => (hm.out i (by omega)).trans (hq.2 i h1)⟩) he).mono (by omega) fun _ h => h

end VJson.X86_32
