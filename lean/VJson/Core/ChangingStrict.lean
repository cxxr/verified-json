import VJson.Core.Changing

/-! The check for repeated keys when the input changes while it runs. The keys
    may then come out in any order, but every access stays in bounds. -/

namespace VJson.Core.Strict
open Instr Cond

variable {n cap : Nat} {s : State}

theorem AndBlind {P Q : State → Prop} (hp : Blind P) (hq : Blind Q) : Blind (fun u => P u ∧ Q u) := fun s l hl h => ⟨hp s l hl h.1, hq s l hl h.2⟩

/-! ### Comparing -/

/-- The four positions of a comparison, all of them inside the input. -/
structure Pair (n k : Nat) (s : State) : Prop where
  a : ∃ i ei, s.r PA = .ofNat 32 i ∧ s.r EA = .ofNat 32 ei ∧ i < 2 ^ 31 ∧ ei ≤ n ∧ ei - i ≤ k
  b : ∃ j ej, s.r PB = .ofNat 32 j ∧ s.r EB = .ofNat 32 ej ∧ j < 2 ^ 31 ∧ ej ≤ n
  len : s.src.length = n
  tab : s.tab = strictTable

theorem pair_blind (k : Nat) : Blind (Pair n k) := fun _ _ hl h => ⟨h.a, h.b, hl.trans h.len, h.tab⟩

theorem compareLoop_always (hn : n < 2 ^ 31) {k : Nat} (h : Pair n k s) : Always (.while (.lt PA EA) compareStep) s ((165 + 1) * k + 1) (fun _ => True) := by
  refine Isa.Always.mono (Isa.Always.loop (M := isa) (Pair n) ?_ ?_ h) (Nat.le_refl _) fun _ _ => trivial
  · rintro k u ⟨⟨i, ei, h1, h2, h3, h4, h5⟩, _, _, _⟩ ht
    rw [test_lt h1 h2 (by omega) (by omega), decide_eq_true_eq] at ht; omega
  · rintro k u hp ht
    obtain ⟨⟨i, ei, h1, h2, h3, h4, h5⟩, ⟨j, ej, g1, g2, g3, g4⟩, hlen, htab⟩ := id hp
    rw [test_lt h1 h2 (by omega) (by omega), decide_eq_true_eq] at ht
    -- giving up sets `PA` to its limit
    have stop : ∀ (is : List Instr) (w : State) (m : Nat), Pair n k w → (∃ ei, (is.foldl (fun s i => step i s) w).r PA = .ofNat 32 ei ∧ (is.foldl (fun s i => step i s) w).r EA = .ofNat 32 ei ∧ ei ≤ n) →
        (is.foldl (fun s i => step i s) w).r PB = w.r PB → (is.foldl (fun s i => step i s) w).r EB = w.r EB → (is.foldl (fun s i => step i s) w).src = w.src →
        (is.foldl (fun s i => step i s) w).tab = w.tab → Pair n (k - 1) (is.foldl (fun s i => step i s) w) := by
      rintro is w _ hw ⟨e, e1, e2, e3⟩ e4 e5 e6 e7
      obtain ⟨j, ej, g1, g2, g3, g4⟩ := hw.b
      exact ⟨⟨e, e, e1, e2, by omega, e3, by omega⟩, ⟨j, ej, e4.trans g1, e5.trans g2, g3, g4⟩, by rw [e6]; exact hw.len, e7.trans hw.tab⟩
    have done : Blind (fun u => ∃ k' < k, Pair n k' u) := fun s l hl ⟨k', hk, h⟩ => ⟨k', hk, pair_blind _ s l hl h⟩
    refine .ite (fun hb => ?_) (fun _ => ?_) (n := 164)
    · rw [test_lt g1 g2 (by omega) (by omega), decide_eq_true_eq] at hb
      refine .seq (n := 80) (m := 84) ((Always.same [PA, VA, C, T] [] false (next_always apartA hn ⟨h1, h2, hlen, htab⟩ ht h4) (by decide)).mono (Nat.le_refl _) ?_)
      rintro w ⟨⟨i', i1, i2, w1⟩, k1⟩
      have b1 := (k1.r PB (by decide)).trans g1; have b2 := (k1.r EB (by decide)).trans g2
      refine .seq (n := 80) (m := 4) ((Always.same [PB, VB, C, T] [] false (next_always apartB hn ⟨b1, b2, w1.len, w1.tab⟩ hb g4) (by decide)).mono (Nat.le_refl _) ?_)
      rintro x ⟨⟨j', j1, j2, x1⟩, k2⟩
      have hx : Pair n (k - 1) x := ⟨⟨i', ei, (k2.r PA (by decide)).trans w1.pos, (k2.r EA (by decide)).trans w1.lim, by omega, h4, by omega⟩, ⟨j', ej, x1.pos, x1.lim, by omega, g4⟩, x1.len, x1.tab⟩
      refine .seq (n := 2) (m := 2) (Isa.Always.mono (quiet_always [.mov C VA, .sub C VB] (Q := Pair n (k - 1)) ⟨trivial, trivial, ?_⟩ rfl (pair_blind _) (Nat.le_refl _)) (Nat.le_refl _) ?_)
      · obtain ⟨⟨i, ei, a1, a2, a3⟩, ⟨j, ej, b1, b2, b3⟩, hl, ht⟩ := hx
        refine ⟨⟨i, ei, ?_, ?_, a3⟩, ⟨j, ej, ?_, ?_, b3⟩, hl, ht⟩ <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption
      · intro y hy
        refine .ite (fun _ => .nil ⟨k - 1, by omega, hy⟩) (fun _ => ?_) (n := 1)
        obtain ⟨⟨i, ei, a1, a2, a3, a4, _⟩, ⟨j, ej, b1, b2, b3⟩, hl, ht⟩ := hy
        refine quiet_always [.mov PA EA] (Q := fun u => ∃ k' < k, Pair n k' u) ⟨trivial, k - 1, by omega, ⟨ei, ei, ?_, ?_, by omega, a4, by omega⟩, ⟨j, ej, ?_, ?_, b3⟩, hl, ht⟩ rfl done (Nat.le_refl _) <;>
          simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption
    · refine quiet_always [.li VA 1, .li VB 0, .mov PA EA] (Q := fun u => ∃ k' < k, Pair n k' u) ⟨trivial, trivial, trivial, k - 1, by omega, ⟨ei, ei, ?_, ?_, by omega, h4, by omega⟩, ⟨j, ej, ?_, ?_, g3, g4⟩, hlen, htab⟩ rfl done (by decide) <;>
        simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption

theorem compare_always (hn : n < 2 ^ 31) (h : Pair n n s) : Always compare s (166 * n + 9) (fun _ => True) := by
  have q : Blind (Pair n n) := pair_blind n
  refine Isa.Always.mono (n := 2 + ((166 * n + 1) + (2 + 4))) ?_ (by omega) fun _ h => h
  refine .seq (Isa.Always.mono (quiet_always [.li VA 0, .li VB 0] (Q := Pair n n) ⟨trivial, trivial, ?_⟩ rfl q (Nat.le_refl _)) (Nat.le_refl _) fun u hu => ?_)
  · obtain ⟨⟨i, ei, a1, a2, a3⟩, ⟨j, ej, b1, b2, b3⟩, hl, ht⟩ := h
    refine ⟨⟨i, ei, ?_, ?_, a3⟩, ⟨j, ej, ?_, ?_, b3⟩, hl, ht⟩ <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption
  refine .seq ((compareLoop_always hn hu).mono (Nat.le_refl _) fun u _ => ?_)
  refine .seq (n := 2) (m := 4) (Isa.Always.mono (quiet_always [.mov C VA, .sub C VB] (Q := fun _ => True) ⟨trivial, trivial, trivial⟩ rfl (fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) fun u _ => ?_)
  refine .ite (fun _ => .ite (fun _ => ?_) (fun _ => .nil trivial) (n := 2)) (fun _ => .nil trivial) (n := 3)
  exact quiet_always [.li VB 1, .li VA 0] (Q := fun _ => True) ⟨trivial, trivial, trivial⟩ rfl (fun _ _ _ h => h) (Nat.le_refl _)

/-! ### Entries in memory -/

/-- What all of this works with: the length of the input, the table and the size of the tape. -/
structure EnvN (n cap : Nat) (s : State) : Prop where
  len : s.src.length = n
  tab : s.tab = strictTable
  size : s.size = 8 * cap

theorem envN_blind : Blind (EnvN n cap) := fun _ _ hl h => ⟨hl.trans h.len, h.tab, h.size⟩
theorem EnvN.env (h : EnvN n cap s) : Env s.src cap s := ⟨rfl, h.tab, h.size⟩
theorem EnvN.same {R V o} {u : State} (h : EnvN n cap s) (k : SameC R V o s u) : EnvN n cap u := ⟨k.len.trans h.len, k.tab.trans h.tab, k.size.trans h.size⟩

theorem compareEntries_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 32) (h : EnvN n cap s) {ia ib : Nat} {a b : Entry}
    (ha : s.r 6 = .ofNat 32 ia) (hb : s.r 4 = .ofNat 32 ib) (la : EntryAt s.out ia a) (lb : EntryAt s.out ib b) (ia' : ia < cap) (ib' : ib < cap)
    (ka : EntryIn n a) (kb : EntryIn n b) :
    Always compareEntries s (166 * n + 17) (fun u => SameC [0, 1, 2, 3, 4, 5, 6, 7] [] false s u) := by
  have a1 := toNat_ofNat (show ia < 2 ^ 32 by omega); have b1 := toNat_ofNat (show ib < 2 ^ 32 by omega)
  have sa : BitVec.ofNat 32 a.stop - BitVec.ofNat 32 1 = .ofNat 32 (a.stop - 1) := ofNat_sub ka.2.1
  have sb : BitVec.ofNat 32 b.stop - BitVec.ofNat 32 1 = .ofNat 32 (b.stop - 1) := ofNat_sub kb.2.1
  obtain ⟨a2, a3, a4⟩ := ka; obtain ⟨b2, b3, b4⟩ := kb
  refine (Always.same [0, 1, 2, 3, 4, 5, 6, 7] [] false (Q := fun _ => True) (n := 8 + (166 * n + 9)) (.seq ?_) (by decide)).mono (by omega) fun u hu => hu.2
  refine Isa.Always.mono (quiet_always [ldw PA 6 0, addi PA 1, ldw EA 6 1, subi EA 1, ldw PB 4 0, addi PB 1, ldw EB 4 1, subi EB 1] (Q := Pair n n) ?_ rfl (pair_blind n) (Nat.le_refl _)) (Nat.le_refl _) fun u hu => compare_always hn hu
  simp +decide only [Isa.Block, step, State.set, ok, h.size, ha, hb, a1, b1, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte,
    Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero, la.1, la.2, lb.1, lb.2, sa, sb, ← BitVec.ofNat_add]
  refine ⟨by omega, by omega, by omega, by omega, ⟨a.start + 1, a.stop - 1, ?_, ?_, by omega, by omega, by omega⟩, ⟨b.start + 1, b.stop - 1, ?_, ?_, by omega, by omega⟩, h.len, h.tab⟩ <;>
    simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]

/-- `Took`, from a state with some other input. -/
def TookC (x : Var) (i d : Nat) (e : Entry) (s u : State) : Prop := Took x i d e (s.withSrc u.src) u ∧ u.src.length = s.src.length

theorem tookC_blind {x : Var} {i d : Nat} {e : Entry} : Blind (TookC x i d e s) := fun _ _ hl ⟨h, h'⟩ => ⟨⟨h.from_, h.to, h.out, h.others, h.mid, rfl, h.tab, h.size⟩, hl.trans h'⟩

theorem take_always (hcap : cap < 2 ^ 32) (h : s.size = 8 * cap) {x : Var} (hx : x = vPI ∨ x = vPR) {i d : Nat} {e : Entry}
    (hi : s.v x = .ofNat 32 i) (hd : s.v vPD = .ofNat 32 d) (he : EntryAt s.out i e) (hi' : i < cap) (hd' : d < cap) : Always (take x) s 10 (TookC x i d e s) := by
  refine Always.quiet ((take_runs hcap h hx hi hd he hi' hd').mono (Nat.le_refl _) fun u hu => ?_) (by rcases hx with rfl | rfl <;> rfl) tookC_blind
  exact ⟨⟨hu.from_, hu.to, hu.out, hu.others, hu.mid, rfl, hu.tab, hu.size⟩, congrArg _ hu.src⟩

/-- Whatever the comparison says, one of the two entries moves. -/
theorem choose_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 32) (h : EnvN n cap s) {ia ib d : Nat} {a b : Entry} (ra : s.r 6 = .ofNat 32 ia) (rb : s.r 4 = .ofNat 32 ib)
    (va : s.v vPI = .ofNat 32 ia) (vb : s.v vPR = .ofNat 32 ib) (vd : s.v vPD = .ofNat 32 d) (la : EntryAt s.out ia a) (lb : EntryAt s.out ib b)
    (ia' : ia < cap) (ib' : ib < cap) (id : d < cap) (ka : EntryIn n a) (kb : EntryIn n b) :
    Always choose s (166 * n + 36) (fun u => TookC vPI ia d a s u ∨ TookC vPR ib d b s u) := by
  have a1 := toNat_ofNat (show ia < 2 ^ 32 by omega); have b1 := toNat_ofNat (show ib < 2 ^ 32 by omega)
  -- until something moves, only scratch registers change
  let Q := fun u : State => SameC [0, 1, 2, 3, 4, 5, 6, 7] [] false s u
  have qb : Blind Q := fun u l hl h => ⟨h.r, h.v, h.out, hl.trans h.len, h.tab, h.size⟩
  have grow : ∀ {is : List Instr} {u : State}, Q u → is.all (only [0, 1, 2, 3, 4, 5, 6, 7] [] false) = true → ∀ {m : Nat}, is.length ≤ m → is.all noInput = true →
      Isa.Block (M := isa) ok is u (fun _ => True) → Always (.block is) u m Q := by
    intro is u hu h1 m h2 h3 h4
    refine Isa.Always.mono (Always.same [0, 1, 2, 3, 4, 5, 6, 7] [] false (quiet_always is h4 h3 (fun _ _ _ h => h) h2) (by simpa [Prog.all] using h1)) (Nat.le_refl _) fun v ⟨_, k⟩ => ?_
    exact ⟨fun q hq => (k.r q hq).trans (hu.r q hq), fun i hi => (k.v i hi).trans (hu.v i hi), fun e => (k.out e).trans (hu.out e), k.len.trans hu.len, k.tab.trans hu.tab, k.size.trans hu.size⟩
  refine Isa.Always.mono (n := (166 * n + 17) + (2 + (5 + 11))) ?_ (by omega) fun _ h => h
  refine .seq ((compareEntries_always hn hcap h ra rb la lb ia' ib' ka kb).mono (Nat.le_refl _) fun u hu => ?_)
  refine .seq (Isa.Always.mono (grow (is := [.mov C VA, .sub C VB]) hu rfl (Nat.le_refl _) rfl ⟨trivial, trivial, trivial⟩) (Nat.le_refl _) fun u hu => ?_)
  refine .seq (n := 5) (m := 11) (Isa.Always.mono (P := Q) (.ite (fun _ => ?_) (fun _ => .nil hu) (n := 4)) (Nat.le_refl _) fun u hu => ?_)
  · refine grow (is := [ldv VA vPI, ldw VA VA 0, ldv VB vPR, ldw VB VB 0]) hu rfl (Nat.le_refl _) rfl ?_
    have e1 := (hu.v vPI rfl).trans va; have e2 := (hu.v vPR rfl).trans vb
    simp +decide only [Isa.Block, step, State.set, ok, hu.size.trans h.size, e1, e2, a1, b1, true_and, and_true, ite_true, Fin.isValue, Fin.reduceEq, reduceIte]
    exact ⟨by omega, by omega⟩
  · have moved : ∀ {x i e}, x = vPI ∨ x = vPR → s.v x = .ofNat 32 i → EntryAt s.out i e → i < cap → Always (take x) u 10 (TookC x i d e s) := by
      intro x i e hx hv he hi
      refine (take_always hcap (hu.size.trans h.size) hx ((hu.v x rfl).trans hv) ((hu.v vPD rfl).trans vd) (hu.out rfl ▸ he) hi id).mono (Nat.le_refl _) fun w ⟨hw, hw'⟩ => ?_
      refine ⟨⟨hw.from_, hw.to, by rw [hw.out]; exact congrArg (fun m => put m d e) (hu.out rfl), fun y h1 h2 => (hw.others y h1 h2).trans (hu.v y rfl), hw.mid.trans (hu.r MID rfl), rfl,
        hw.tab.trans hu.tab, hw.size.trans hu.size⟩, hw'.trans hu.len⟩
    exact .ite (fun _ => (moved (.inr rfl) vb lb ib').mono (Nat.le_refl _) fun _ h => .inr h) (fun _ => (moved (.inl rfl) va la ia').mono (Nat.le_refl _) fun _ h => .inl h)

/-! ### Merging -/

/-- `Merging`, for some input of `n` bytes, with entries that point into it. -/
structure MergingC (n cap w pend pi pr pd : Nat) (l r : List Entry) (s : State) : Prop where
  m : Merging s.src cap w pend pi pr pd l r s
  len : s.src.length = n
  left : ∀ e ∈ l, EntryIn n e
  right : ∀ e ∈ r, EntryIn n e

theorem _root_.VJson.Core.Strict.Merging.withSrc {src : List Byte} {w pend pi pr pd : Nat} {l r : List Entry} (h : Merging src cap w pend pi pr pd l r s) (b : List Byte) :
    Merging b cap w pend pi pr pd l r (s.withSrc b) := ⟨⟨rfl, h.env.tab, h.env.size⟩, h.vpi, h.vpr, h.vpd, h.vw, h.vpend, h.mid, h.stop, h.left, h.right⟩

theorem mergingC_blind {w pend pi pr pd : Nat} {l r : List Entry} : Blind (MergingC n cap w pend pi pr pd l r) := fun _ b hb h =>
  ⟨h.m.withSrc b, hb.trans h.len, h.left, h.right⟩

/-- The registers the merge loop tests. -/
def Heads (pi pr m1 m2 : Nat) (u : State) : Prop := u.r 0 = .ofNat 32 (pi + pr) ∧ u.r 1 = .ofNat 32 (m1 + m2)

theorem mergeHead_always {w pend pi pr pd : Nat} {l r : List Entry} (h : MergingC n cap w pend pi pr pd l r s) (h1 : pi + l.length + w < 2 ^ 32) (h2 : pend < 2 ^ 31)
    {o : Nat → Byte} (ho : s.out = o) :
    Always mergeHead s 10 (fun u => MergingC n cap w pend pi pr pd l r u ∧ Heads pi pr (pi + l.length) (pr + r.length) u ∧ u.out = o) := by
  refine Always.quiet ((mergeHead_runs h.m h1 h2).mono (Nat.le_refl _) fun u ⟨u1, u2, k⟩ => ?_) (by decide) (fun u b hb ⟨a, c, d⟩ => ⟨mergingC_blind u b hb a, c, d⟩)
  have := h.m.same k (by decide)
  rw [← k.src] at this
  exact ⟨⟨this, by rw [k.src]; exact h.len, h.left, h.right⟩, ⟨u1, u2⟩, (k.out rfl).trans ho⟩

/-- One turn moves one entry, from the left or from the right. -/
theorem mergeStep_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend pi pr pd : Nat} {l r : List Entry}
    (h : MergingC n cap w pend pi pr pd l r s) (rm : Room cap pend pi pr pd (l.length + r.length)) (hw : w < 2 ^ 31) (hm : pi + l.length ≤ pend)
    (h1 : s.r 1 = .ofNat 32 (pi + l.length + (pr + r.length))) (hne : 0 < l.length + r.length) {o : Nat → Byte} (ho : s.out = o) :
    Always mergeStep s (166 * n + 60) (fun u => ∃ e l' r' pi' pr', EntryIn n e ∧ l'.length + r'.length + 1 = l.length + r.length ∧ pi ≤ pi' ∧ pr ≤ pr' ∧
      pi' + l'.length = pi + l.length ∧ pr' + r'.length = pr + r.length ∧ MergingC n cap w pend pi' pr' (pd + 1) l' r' u ∧
      Heads pi' pr' (pi' + l'.length) (pr' + r'.length) u ∧ u.out = put o pd e) := by
  obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := id rm
  have hstop := h.m.stop
  -- the ends of the runs
  have head : Always (.block [mov 5 1, sub 5 MID, ldv 6 vPI, ldv 4 vPR]) s 4 (fun u => (MergingC n cap w pend pi pr pd l r u ∧ u.out = o) ∧
      (u.r 5 = .ofNat 32 (pr + r.length) ∧ u.r 6 = .ofNat 32 pi ∧ u.r 4 = .ofNat 32 pr)) := by
    refine Always.quiet ((runs_same [4, 5, 6] [] false (Q := fun u => u.r 5 = .ofNat 32 (pr + r.length) ∧ u.r 6 = .ofNat 32 pi ∧ u.r 4 = .ofNat 32 pr) (.block ?_) (by decide)).mono
      (Nat.le_refl _) fun u ⟨hu, k⟩ => ⟨⟨⟨by rw [k.src]; exact h.m.same k (by decide), by rw [k.src]; exact h.len, h.left, h.right⟩, (k.out rfl).trans ho⟩, hu⟩) rfl
      (AndBlind (fun u b hb ⟨a, c⟩ => ⟨mergingC_blind u b hb a, c⟩) fun _ _ _ h => h)
    simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, h1, h.m.mid, h.m.vpi, h.m.vpr, and_true]
    rw [ofNat_sub (by omega)]; congr 1; omega
  refine Isa.Always.mono (n := 4 + ((166 * n + 38) + 10)) (.seq (head.mono (Nat.le_refl _) ?_)) (by omega) fun _ h => h
  rintro u ⟨⟨hu, uo⟩, h5, h6, h4⟩
  have usize : u.size = 8 * cap := hu.m.env.size
  have uenv : EnvN n cap u := ⟨hu.len, hu.m.env.tab, usize⟩
  have leftTest : isa.test (.lt 6 MID) u = decide (0 < l.length) := by rw [test_lt h6 hu.m.mid (by omega) (by omega)]; simp
  have rightTest : isa.test (.lt 4 5) u = decide (0 < r.length) := by rw [test_lt h4 h5 (by omega) (by omega)]; simp
  -- what each choice leaves to do
  have fromLeft : ∀ {a l'} {v : State}, l = a :: l' → TookC vPI pi pd a u v → MergingC n cap w pend (pi + 1) pr (pd + 1) l' r v ∧ v.out = put o pd a := by
    rintro a l' v rfl t
    have := (hu.m.withSrc v.src).tookLeft rm hm t.1
    exact ⟨⟨this, t.2.trans hu.len, fun e he => hu.left e (List.mem_cons_of_mem _ he), hu.right⟩, by rw [t.1.out]; exact congrArg (fun m => put m pd a) uo⟩
  have fromRight : ∀ {b r'} {v : State}, r = b :: r' → TookC vPR pr pd b u v → MergingC n cap w pend pi (pr + 1) (pd + 1) l r' v ∧ v.out = put o pd b := by
    rintro b r' v rfl t
    have := (hu.m.withSrc v.src).tookRight rm hm t.1
    exact ⟨⟨this, t.2.trans hu.len, hu.left, fun e he => hu.right e (List.mem_cons_of_mem _ he)⟩, by rw [t.1.out]; exact congrArg (fun m => put m pd b) uo⟩
  -- the entry moved, and then the loop's registers are set again
  refine .seq (n := 166 * n + 38) (m := 10) (Isa.Always.mono (P := fun v => ∃ e l' r' pi' pr', EntryIn n e ∧ l'.length + r'.length + 1 = l.length + r.length ∧ pi ≤ pi' ∧ pr ≤ pr' ∧
      pi' + l'.length = pi + l.length ∧ pr' + r'.length = pr + r.length ∧ MergingC n cap w pend pi' pr' (pd + 1) l' r' v ∧ v.out = put o pd e) ?_ (Nat.le_refl _) ?_)
  · cases l with
    | nil =>
      cases r with
      | nil => simp at hne
      | cons b r =>
        simp only [List.length_cons] at m3 m5 hstop
        refine .ite (fun hc => by rw [leftTest] at hc; simp at hc) (fun _ => ?_) (n := 166 * n + 37)
        refine (take_always (by omega) usize (.inr rfl) hu.m.vpr hu.m.vpd (listAt_cons.mp hu.m.right).1 (by omega) (by omega)).mono (by omega) fun v hv => ?_
        obtain ⟨a1, a2⟩ := fromRight rfl hv
        exact ⟨b, [], r, pi, pr + 1, hu.right b (by simp), by simp, Nat.le_refl _, by omega, rfl, by simp; omega, a1, a2⟩
    | cons a l =>
      have hm' := hm
      simp only [List.length_cons] at m3 m5 hm' hstop
      have goLeft : ∀ v, TookC vPI pi pd a u v → ∃ e l' r' pi' pr', EntryIn n e ∧ l'.length + r'.length + 1 = (a :: l).length + r.length ∧ pi ≤ pi' ∧ pr ≤ pr' ∧
          pi' + l'.length = pi + (a :: l).length ∧ pr' + r'.length = pr + r.length ∧ MergingC n cap w pend pi' pr' (pd + 1) l' r' v ∧ v.out = put o pd e := fun v hv => by
        obtain ⟨a1, a2⟩ := fromLeft rfl hv
        exact ⟨a, l, r, pi + 1, pr, hu.left a (by simp), by simp; omega, by omega, Nat.le_refl _, by simp; omega, rfl, a1, a2⟩
      refine .ite (fun _ => ?_) (fun hc => by rw [leftTest] at hc; simp at hc) (n := 166 * n + 37)
      cases r with
      | nil =>
        refine .ite (fun hc => by rw [rightTest] at hc; simp at hc) (fun _ => ?_) (n := 166 * n + 36)
        exact (take_always (by omega) usize (.inl rfl) hu.m.vpi hu.m.vpd (listAt_cons.mp hu.m.left).1 (by omega) (by omega)).mono (by omega) goLeft
      | cons b r =>
        simp only [List.length_cons] at m3 m5 hstop
        refine .ite (fun _ => ?_) (fun hc => by rw [rightTest] at hc; simp at hc) (n := 166 * n + 36)
        refine (choose_always hn (by omega) uenv h6 h4 hu.m.vpi hu.m.vpr hu.m.vpd (listAt_cons.mp hu.m.left).1 (listAt_cons.mp hu.m.right).1 (by omega) (by omega) (by omega)
          (hu.left a (by simp)) (hu.right b (by simp))).mono (Nat.le_refl _) fun v hv => ?_
        rcases hv with hv | hv
        · exact goLeft v hv
        · obtain ⟨a1, a2⟩ := fromRight rfl hv
          exact ⟨b, a :: l, r, pi, pr + 1, hu.right b (by simp), by simp; omega, Nat.le_refl _, by omega, rfl, by simp; omega, a1, a2⟩
  · rintro v ⟨e, l', r', pi', pr', a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact (mergeHead_always a7 (by omega) (by omega) a8).mono (Nat.le_refl _) fun w ⟨b1, b2, b3⟩ => ⟨e, l', r', pi', pr', a1, a2, a3, a4, a5, a6, b1, b2, b3⟩

/-- `m` entries that point into the input start at index `d`, and other memory is as in `o`. -/
def Filled (n d m : Nat) (o : Nat → Byte) (u : State) : Prop := ∃ l, l.length = m ∧ ListAt u.out d l ∧ (∀ e ∈ l, EntryIn n e) ∧ ∀ x, x < 8 * d ∨ 8 * (d + m) ≤ x → u.out x = o x

theorem mergeLoop_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend : Nat} (hw : w < 2 ^ 31) :
    ∀ (m : Nat) {pi pr pd : Nat} {l r : List Entry} {s : State} {o : Nat → Byte}, m = l.length + r.length → MergingC n cap w pend pi pr pd l r s → Room cap pend pi pr pd m →
    pi + l.length ≤ pend → Heads pi pr (pi + l.length) (pr + r.length) s → s.out = o →
    Always (.while (.lt 0 1) mergeStep) s ((166 * n + 61) * m + 1) (fun u => Filled n pd m o u ∧ u.v vPR = .ofNat 32 (pr + r.length) ∧ u.v vPD = .ofNat 32 (pd + m)) := by
  intro m
  induction m with
  | zero =>
    intro pi pr pd l r s o e h rm hm hh ho
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl; subst hr
    obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := rm
    have hs := h.m.stop
    obtain ⟨h0, h1⟩ := hh
    simp only [List.length_nil, Nat.add_zero] at h1 hm hs ⊢
    refine .whileF ?_ ⟨⟨[], rfl, listAt_nil, by simp, fun _ _ => by rw [ho]⟩, h.m.vpr, h.m.vpd⟩
    rw [test_lt h0 h1 (by omega) (by omega)]; simp
  | succ m ih =>
    intro pi pr pd l r s o e h rm hm hh ho
    obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := id rm
    have hs := h.m.stop
    refine Isa.Always.mono (n := (166 * n + 60) + ((166 * n + 61) * m + 1) + 1) ?_ (by rw [Nat.mul_add]; omega) fun _ h => h
    refine .whileT (by rw [test_lt hh.1 hh.2 (by omega) (by omega), decide_eq_true_eq]; omega) ((mergeStep_always hn hcap h (e ▸ rm) hw hm hh.2 (by omega) ho).mono (Nat.le_refl _) ?_)
    rintro u ⟨a, l', r', pi', pr', ha, e2, e4, e5, e6, e7, u1, uh, u2⟩
    refine (ih (by omega) u1 ⟨⟨lo, by omega, by omega, by omega⟩, m4, by omega⟩ (by omega) uh u2).mono (Nat.le_refl _) ?_
    rintro v ⟨⟨es, v1, v2, v3, v4⟩, v5, v6⟩
    refine ⟨⟨a :: es, by simp [v1], listAt_cons.mpr ⟨(put_at o pd a).frame fun x h1 h2 => v4 x (by omega), v2⟩, ?_, fun x hx => ?_⟩, by rw [v5, e7], by rw [v6]; congr 1; omega⟩
    · intro e he; rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact v3 e he
    · rw [v4 x (by omega), put_other _ (by omega)]

/-! ### Passes and the sort -/

theorem passLoop_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend : Nat} (hw0 : 0 < w) (hw : w < 2 ^ 31) (htop : pend ≤ cap) :
    ∀ (m : Nat) {pi pd : Nat} {l : List Entry} {s : State} {o : Nat → Byte}, l.length = m → EnvN n cap s → pi + m = pend →
    (∃ lo, lo ≤ pi ∧ (pd + m ≤ lo ∨ pend ≤ pd)) → pd + m ≤ cap → s.r 0 = .ofNat 32 pi → s.r 1 = .ofNat 32 pend →
    s.v vPI = .ofNat 32 pi → s.v vPD = .ofNat 32 pd → s.v vW = .ofNat 32 w → s.v vPEND = .ofNat 32 pend → ListAt s.out pi l → (∀ e ∈ l, EntryIn n e) → s.out = o →
    Always passLoop s ((166 * n + 82) * m + 1) (fun u => Filled n pd m o u ∧ u.v vPD = .ofNat 32 (pd + m)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro pi pd l s o hl env e1 ⟨lo, r1, r2⟩ r3 h0 h1 vpi vpd vw vpend la hk ho
    have ht : isa.test (.lt 0 1) s = decide (pi < pend) := test_lt h0 h1 (by omega) (by omega)
    by_cases hz : m = 0
    · subst hz
      exact .whileF (by rw [ht, decide_eq_false_iff_not]; omega) ⟨⟨[], rfl, listAt_nil, by simp, fun _ _ => by rw [ho]⟩, vpd⟩
    · -- the two runs at the front, and what follows them
      have hsplit : l = l.take w ++ ((l.drop w).take w ++ l.drop (2 * w)) := by
        rw [show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have l1 : (l.take w).length = min w m := by rw [List.length_take, hl]
      have l2 : ((l.drop w).take w).length = min w (m - w) := by rw [List.length_take, List.length_drop, hl]
      have l3 : (l.drop (2 * w)).length = m - 2 * w := by rw [List.length_drop, hl]
      obtain ⟨a, ha⟩ : ∃ a, a = l.take w := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (l.drop w).take w := ⟨_, rfl⟩
      obtain ⟨c, hc'⟩ : ∃ c, c = l.drop (2 * w) := ⟨_, rfl⟩
      rw [← ha, ← hb, ← hc'] at hsplit
      rw [← ha] at l1; rw [← hb] at l2; rw [← hc'] at l3
      rw [hsplit] at hk la
      obtain ⟨la, lbc⟩ := listAt_append.mp la
      obtain ⟨lb, lc⟩ := listAt_append.mp lbc
      have total : (166 * n + 61) * (a.length + b.length) + 20 + ((166 * n + 82) * (m - 2 * w) + 1) + 1 ≤ (166 * n + 82) * m + 1 := by
        have e : m = (a.length + b.length) + (m - 2 * w) := by omega
        have h2 : (166 * n + 82) * m = (166 * n + 82) * (a.length + b.length) + (166 * n + 82) * (m - 2 * w) := by rw [← Nat.mul_add, ← e]
        have h3 : (166 * n + 82) * (a.length + b.length) = (166 * n + 61) * (a.length + b.length) + 21 * (a.length + b.length) := by rw [← Nat.add_mul]
        omega
      refine Isa.Always.mono (n := ((2 + 2) + (2 + ((10 + ((166 * n + 61) * (a.length + b.length) + 1)) + 3))) + ((166 * n + 82) * (m - 2 * w) + 1) + 1) ?_ (by omega) fun _ h => h
      refine .whileT (by rw [ht, decide_eq_true_eq]; omega) (Isa.Always.assoc (.seq ((Always.quiet (Q := fun u => u.r 0 = .ofNat 32 (pi + a.length) ∧ SameC [0, 2] [] false s u)
        ((runs_same [0, 2] [] false (clamp_core h0 h1 vw (by omega) (by omega)) (by decide)).mono (Nat.le_refl _) fun u ⟨hu, k⟩ => ?_) (by decide) ?_).mono (Nat.le_refl _) ?_)))
      · exact ⟨by rw [hu]; congr 1; omega, k.r, k.v, k.out, congrArg _ k.src, k.tab, k.size⟩
      · exact fun u b hb ⟨h, k⟩ => ⟨h, k.r, k.v, k.out, hb.trans k.len, k.tab, k.size⟩
      rintro u ⟨hu, k⟩
      have ov : ∀ i, u.v i = s.v i := fun i => k.v i (by simp)
      -- the runs are in place
      refine .seq (n := 2) (Isa.Always.mono (quiet_always [mov MID 0, stv vPR 0] (Q := fun u => MergingC n cap w pend pi (pi + a.length) pd a b u ∧ u.out = o)
        ⟨trivial, trivial, ⟨⟨⟨rfl, k.tab.trans env.tab, k.size.trans env.size⟩, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩, k.len.trans env.len, fun e he => hk e (by simp [he]), fun e he => hk e (by simp [he])⟩, (k.out rfl).trans ho⟩
        rfl (fun u b hb ⟨a, c⟩ => ⟨mergingC_blind u b hb a, c⟩) (Nat.le_refl _)) (Nat.le_refl _) ?_)
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpi]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpd]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vw]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpend]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu]
      · show ListAt u.out _ _; rw [k.out rfl]; exact la
      · show ListAt u.out _ _; rw [k.out rfl]; exact lb
      rintro u' ⟨hm, uo⟩
      have merged : Always mergeRuns u' (10 + ((166 * n + 61) * (a.length + b.length) + 1)) (fun v => Filled n pd (a.length + b.length) o v ∧
          v.v vPR = .ofNat 32 (pi + a.length + b.length) ∧ v.v vPD = .ofNat 32 (pd + (a.length + b.length))) := by
        refine .seq ((mergeHead_always hm (by omega) (by omega) uo).mono (Nat.le_refl _) ?_)
        rintro v ⟨v0, v1, v2⟩
        exact mergeLoop_always hn hcap hw _ rfl v0 ⟨⟨lo, by omega, by omega, by omega⟩, htop, by omega⟩ (by omega) v1 v2
      refine .seq (m := 3) ((Always.same [0, 1, 2, 3, 4, 5, 6, 7] [vPI, vPR, vPD] true merged (by decide)).mono (Nat.le_refl _) ?_)
      rintro v ⟨⟨⟨es, v1, v2, v2', v3⟩, v4, v5⟩, kv⟩
      have venv : EnvN n cap v := EnvN.same ⟨hm.len, hm.m.env.tab, hm.m.env.size⟩ kv
      -- on to the next pair of runs
      have hnext := fun x => ih (m - 2 * w) (by omega) (pi := pi + a.length + b.length) (pd := pd + (a.length + b.length)) (l := c) (s := x) (o := v.out)
      refine Isa.Always.mono (quiet_always [ldv 0 vPR, stv vPI 0, ldv 1 vPEND] (Q := fun x => EnvN n cap x ∧ x.r 0 = .ofNat 32 (pi + a.length + b.length) ∧ x.r 1 = .ofNat 32 pend ∧
          x.v vPI = .ofNat 32 (pi + a.length + b.length) ∧ x.v vPD = .ofNat 32 (pd + (a.length + b.length)) ∧ x.v vW = .ofNat 32 w ∧ x.v vPEND = .ofNat 32 pend ∧ x.out = v.out)
        ⟨trivial, trivial, trivial, ⟨venv.len, venv.tab, venv.size⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ rfl (fun u b hb ⟨h, h'⟩ => ⟨envN_blind u b hb h, h'⟩) (Nat.le_refl _)) (Nat.le_refl _) ?_
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v4]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vPEND (by decide), hm.m.vpend]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v4]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v5]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vW (by decide), hm.m.vw]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vPEND (by decide), hm.m.vpend]
      rintro x ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩
      refine (hnext x l3 x1 (by omega) ⟨lo, by omega, by omega⟩ (by omega) x2 x3 x4 x5 x6 x7 ?_ (fun e he => hk e (by simp [he])) x8).mono (Nat.le_refl _) ?_
      · rw [x8]; exact lc.frame fun y h1 h2 => by rw [v3 y (by omega), ho]
      rintro y ⟨⟨es', y1, y2, y3, y4⟩, y5⟩
      refine ⟨⟨es ++ es', by rw [List.length_append]; omega, listAt_append.mpr ⟨v2.frame fun z h1 h2 => y4 z (by omega), by rw [v1]; exact y2⟩, ?_, fun z hz => ?_⟩, by rw [y5]; congr 1; omega⟩
      · intro e he; rcases List.mem_append.mp he with he | he
        · exact v2' e he
        · exact y3 e he
      · rw [y4 z (by omega), v3 z (by omega)]

/-- `Sorting`, for some input of `n` bytes, with entries that point into it. -/
def SortingC (n cap k m w p q : Nat) (l : List Entry) (s : State) : Prop := Sorting s.src cap k m w p q l s ∧ s.src.length = n ∧ ∀ e ∈ l, EntryIn n e

theorem sortingC_blind {k m w p q : Nat} {l : List Entry} : Blind (SortingC n cap k m w p q l) := fun _ _ hb ⟨h, h1, h2⟩ =>
  ⟨⟨⟨rfl, h.env.tab, h.env.size⟩, h.vk, h.vw, h.vpi, h.vpend, h.vpd, h.len, h.at_, h.place⟩, hb.trans h1, h2⟩

theorem sort_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {k m : Nat} (htop : k + 2 * m ≤ cap) :
    ∀ (i : Nat) {w p q : Nat} {l : List Entry} {s : State} {o : Nat → Byte}, m < w * 2 ^ i → 0 < w → w < 2 ^ 31 → SortingC n cap k m w p q l s →
    s.r 0 = .ofNat 32 w → s.r 1 = .ofNat 32 m → s.out = o →
    Always sort s (i * ((166 * n + 82) * m + 17) + 1) (fun u => (∃ l' w' p' q', SortingC n cap k m w' p' q' l' u) ∧ ∀ x, x < 8 * k ∨ 8 * (k + 2 * m) ≤ x → u.out x = o x) := by
  intro i
  induction i with
  | zero =>
    intro w p q l s o hi h0 hw h r0 r1 ho
    refine Isa.Always.mono (.whileF ?_ ⟨⟨l, w, p, q, h⟩, fun _ _ => by rw [ho]⟩) (by omega) fun _ h => h
    rw [test_lt r0 r1 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | succ i ih =>
    intro w p q l s o hi h0 hw h r0 r1 ho
    have ht : isa.test (.lt 0 1) s = decide (w < m) := test_lt r0 r1 (by omega) (by omega)
    by_cases hwm : ¬ w < m
    · exact Isa.Always.mono (.whileF (by rw [ht]; simpa using hwm) ⟨⟨l, w, p, q, h⟩, fun _ _ => by rw [ho]⟩) (Nat.le_add_left _ _) fun _ h => h
    rw [Classical.not_not] at hwm
    obtain ⟨hs, hlen, hin⟩ := h
    have hp := hs.place
    refine Isa.Always.mono (n := (2 + (((166 * n + 82) * m + 1) + 13)) + (i * ((166 * n + 82) * m + 17) + 1) + 1) ?_ (by rw [Nat.add_mul i 1]; omega) fun _ h => h
    refine .whileT (by rw [ht]; simpa using hwm) (.seq (Isa.Always.mono (quiet_always [ldv 0 vPI, ldv 1 vPEND] (Q := fun x => (EnvN n cap x ∧ x.r 0 = .ofNat 32 p ∧ x.r 1 = .ofNat 32 (p + m)) ∧ x.v = s.v ∧ x.out = o)
      ⟨trivial, trivial, ⟨⟨hlen, hs.env.tab, hs.env.size⟩, ?_, ?_⟩, rfl, ho⟩ rfl (AndBlind (AndBlind envN_blind fun _ _ _ h => h) fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_))
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hs.vpi]
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hs.vpend]
    rintro x ⟨⟨x1, x2, x3⟩, xv, xo⟩
    have passed := passLoop_always hn hcap h0 hw (pend := p + m) (by omega) m (pi := p) (pd := q) (s := x) hs.len x1 rfl
      (by rcases hp with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨p, Nat.le_refl _, .inr (by omega)⟩
          · exact ⟨p, Nat.le_refl _, .inl (by omega)⟩) (by omega) x2 x3 (by rw [xv]; exact hs.vpi) (by rw [xv]; exact hs.vpd) (by rw [xv]; exact hs.vw) (by rw [xv]; exact hs.vpend)
      (by rw [xo, ← ho]; exact hs.at_) hin xo
    refine .seq ((Always.same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vPI, vPR, vPD] true passed (by decide)).mono (Nat.le_refl _) ?_)
    rintro u ⟨⟨⟨es, u1, u2, u3, u4⟩, u5⟩, ku⟩
    have ue := x1.same ku
    have uv : ∀ i, ([vPI, vPR, vPD] : List Var).contains i = false → u.v i = s.v i := fun i hi => (ku.v i hi).trans (by rw [xv])
    have swapped := swap_runs ue.env ((uv _ (by decide)).trans hs.vk) ((uv _ (by decide)).trans hs.vw) ((uv _ (by decide)).trans hs.vpend) u5 hp (by omega) (by omega) u1 u2
    refine Isa.Always.mono (Always.quiet (Q := fun v => (SortingC n cap k m (2 * w) q p es v ∧ v.r 0 = .ofNat 32 (2 * w) ∧ v.r 1 = .ofNat 32 m) ∧ v.out = u.out)
      ((runs_input swapped).mono (Nat.le_refl _) fun v ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ⟨⟨⟨by rw [a5]; exact a1, by rw [a5]; exact ue.len, u3⟩, a2, a3⟩, a4⟩) (by decide)
      (AndBlind (AndBlind sortingC_blind fun _ _ _ h => h) fun _ _ _ h => h)) (Nat.le_refl _) ?_
    rintro v ⟨⟨v1, v2, v3⟩, v4⟩
    refine (ih (by rw [Nat.pow_succ] at hi; rw [Nat.mul_comm 2 w, Nat.mul_assoc, Nat.mul_comm 2]; exact hi) (by omega) (by omega) v1 v2 v3 rfl).mono (Nat.le_refl _) ?_
    rintro y ⟨y1, y2⟩
    exact ⟨y1, fun z hz => by rw [y2 z hz, v4, u4 z (by omega)]⟩

/-! ### The scan -/

/-- `BEST` holds no position, or one that fits in 31 bits. -/
def BestOK (x : BitVec 32) : Prop := x = .ofNat 32 0 - .ofNat 32 1 ∨ ∃ b < 2 ^ 31, x = .ofNat 32 b

theorem scanLoop_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {e : Nat} (he : e ≤ cap) :
    ∀ (l : List Entry) {a : Entry} {i : Nat} {s : State}, EnvN n cap s → i + 1 + l.length = e → EntryAt s.out i a → ListAt s.out (i + 1) l →
    s.r 0 = .ofNat 32 (i + 1) → s.r 1 = .ofNat 32 e → s.v vPEND = .ofNat 32 e → BestOK (s.r BEST) → EntryIn n a → (∀ x ∈ l, EntryIn n x) →
    Always (.while (.lt 0 1) scanStep) s ((166 * n + 60) * l.length + 1) (fun u => BestOK (u.r BEST)) := by
  intro l
  induction l with
  | nil =>
    intro a i s _ hi _ _ r0 r1 _ r8 _ _
    simp only [List.length_nil] at hi
    refine .whileF ?_ r8
    rw [test_lt r0 r1 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | cons b l ih =>
    intro a i s env hi la lb r0 r1 ve r8 ka kl
    simp only [List.length_cons] at hi
    have kb := kl b (by simp)
    obtain ⟨lb, ll⟩ := listAt_cons.mp lb
    have i1 := toNat_ofNat (show i + 1 < 2 ^ 32 by omega)
    obtain ⟨o, ho⟩ : ∃ o, o = s.out := ⟨_, rfl⟩
    -- between the two halves of a turn
    let P := fun (w : State) => EnvN n cap w ∧ (w.v vPR = .ofNat 32 (i + 1) ∧ w.v vPEND = .ofNat 32 e ∧ BestOK (w.r BEST) ∧ w.out = o)
    have pb : Blind P := AndBlind envN_blind fun _ _ _ h => h
    refine Isa.Always.mono (n := (4 + ((166 * n + 17) + (2 + (5 + 3)))) + ((166 * n + 60) * l.length + 1) + 1) ?_ (by rw [List.length_cons, Nat.mul_add]; omega) fun _ h => h
    refine .whileT (by rw [test_lt r0 r1 (by omega) (by omega), decide_eq_true_eq]; omega) (.seq (Isa.Always.mono (quiet_always [stv vPR 0, mov 4 0, mov 6 0, subi 6 1]
      (Q := fun w => P w ∧ (w.r 6 = .ofNat 32 i ∧ w.r 4 = .ofNat 32 (i + 1))) ⟨trivial, trivial, trivial, trivial, ⟨⟨env.len, env.tab, env.size⟩, ?_, ?_, ?_, ho.symm⟩, ?_, ?_⟩ rfl
      (AndBlind pb fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_))
    · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
    · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, ve]
    · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact r8
    · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
      rw [ofNat_sub (by omega)]; rfl
    · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
    rintro u ⟨⟨u1, u2, u3, u4, u5⟩, u6, u7⟩
    refine .seq (n := 166 * n + 17) ((compareEntries_always hn (by omega) u1 u6 u7 (by rw [u5, ho]; exact la) (by rw [u5, ho]; exact lb) (by omega) (by omega) ka kb).mono (Nat.le_refl _) fun v k => ?_)
    have pv : P v := ⟨u1.same k, (k.v _ rfl).trans u2, (k.v _ rfl).trans u3, by rw [k.r BEST rfl]; exact u4, (k.out rfl).trans u5⟩
    refine .seq (n := 2) (Isa.Always.mono (quiet_always [.mov C VA, .sub C VB] (Q := P) ⟨trivial, trivial, ⟨pv.1.len, pv.1.tab, pv.1.size⟩, pv.2.1, pv.2.2.1, ?_, pv.2.2.2.2⟩ rfl pb (Nat.le_refl _))
      (Nat.le_refl _) fun v pv => ?_)
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact pv.2.2.2.1
    refine .seq (n := 5) (m := 3) (Isa.Always.mono (P := P) (.ite (fun _ => ?_) (fun _ => .nil pv) (n := 4)) (Nat.le_refl _) ?_)
    · obtain ⟨a1, a2, a3, a4, a5⟩ := pv
      have eb : rd32 v.out (8 * (i + 1)) = .ofNat 32 b.start := by rw [a5, ho]; exact lb.1
      have hbs : b.start < 2 ^ 31 := by have := kb.1; omega
      refine .seq (n := 2) (m := 2) (Isa.Always.mono (quiet_always [ldv 0 vPR, ldw 0 0 0] (Q := fun w => P w ∧ w.r 0 = .ofNat 32 b.start) ?_ rfl (AndBlind pb fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
      · simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, a2, i1, a1.size, eb, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        refine ⟨by omega, ⟨⟨a1.len, a1.tab, rfl⟩, a2, a3, ?_, a5⟩, trivial⟩
        simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]; exact a4
      · rintro w ⟨w1, w2⟩
        refine .ite (fun _ => ?_) (fun _ => .nil w1) (n := 1)
        refine quiet_always [mov BEST 0] (Q := P) ⟨trivial, ⟨w1.1.len, w1.1.tab, w1.1.size⟩, w1.2.1, w1.2.2.1, .inr ⟨b.start, hbs, ?_⟩, w1.2.2.2.2⟩ rfl pb (Nat.le_refl _)
        simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, w2]
    · rintro w ⟨w1, w2, w3, w4, w5⟩
      refine Isa.Always.mono (quiet_always [ldv 0 vPR, addi 0 1, ldv 1 vPEND] (Q := fun x => EnvN n cap x ∧ (x.r 0 = .ofNat 32 (i + 1 + 1) ∧ x.r 1 = .ofNat 32 e ∧ x.v vPEND = .ofNat 32 e ∧ BestOK (x.r BEST) ∧ x.out = o))
        ⟨trivial, trivial, trivial, ⟨w1.len, w1.tab, w1.size⟩, ?_, ?_, w3, ?_, w5⟩ rfl (AndBlind envN_blind fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_
      · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, w2, ← BitVec.ofNat_add]
      · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, w3]
      · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact w4
      · rintro x ⟨x1, x2, x3, x4, x5, x6⟩
        exact ih x1 (by omega) (by rw [x6, ho]; exact lb) (by rw [x6, ho]; exact ll) x2 x3 x4 x5 kb (fun y hy => kl y (List.mem_cons_of_mem _ hy))

theorem scan_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {k m w p q : Nat} {l : List Entry} (h : SortingC n cap k m w p q l s) (htop : k + 2 * m ≤ cap) :
    Always scan s ((166 * n + 60) * m + 6) (fun u => BestOK (u.r BEST)) := by
  obtain ⟨hs, hlen, hin⟩ := h
  have hp := hs.place; have hl := hs.len
  obtain ⟨o, ho⟩ : ∃ o, o = s.out := ⟨_, rfl⟩
  refine Isa.Always.mono (n := 5 + ((166 * n + 60) * m + 1)) ?_ (by omega) fun _ h => h
  refine .seq (Isa.Always.mono (quiet_always [ldv 0 vPI, ldv 1 vPEND, li BEST 0, subi BEST 1, addi 0 1]
    (Q := fun u => EnvN n cap u ∧ (u.r 0 = .ofNat 32 (p + 1) ∧ u.r 1 = .ofNat 32 (p + m) ∧ u.v vPEND = .ofNat 32 (p + m) ∧ BestOK (u.r BEST) ∧ u.out = o))
    ⟨trivial, trivial, trivial, trivial, trivial, ⟨hlen, hs.env.tab, hs.env.size⟩, ?_, ?_, hs.vpend, .inl ?_, ho.symm⟩ rfl (AndBlind envN_blind fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
  · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hs.vpi, ← BitVec.ofNat_add]
  · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hs.vpend]
  · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
  rintro u ⟨u1, u2, u3, u4, u5, u6⟩
  cases l with
  | nil =>
    simp only [List.length_nil] at hl
    refine Isa.Always.mono (.whileF ?_ u5) (by omega) fun _ h => h
    rw [test_lt u2 u3 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | cons a l =>
    simp only [List.length_cons] at hl
    have la := listAt_cons.mp hs.at_
    rw [← ho, ← u6] at la
    exact (scanLoop_always hn hcap (e := p + m) (by omega) l u1 (by omega) la.1 la.2 u2 u3 u4 u5 (hin a (by simp)) (fun x hx => hin x (List.mem_cons_of_mem _ hx))).mono
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))) fun _ h => h

/-! ### One object -/

/-- `Checking`, for some input of `n` bytes and a tape that points into it. -/
def CheckingC (n cap : Nat) (t : List Entry) (j : Nat) (s : State) : Prop := Checking s.src cap t j s ∧ s.src.length = n

theorem checkingC_blind {t : List Entry} {j : Nat} : Blind (CheckingC n cap t j) := fun _ _ hb ⟨h, h1⟩ => ⟨⟨⟨rfl, h.env.tab, h.env.size⟩, h.r0, h.r2, h.vk, h.vcap, h.tape⟩, hb.trans h1⟩

/-- The check has stopped, and not with a positive result. -/
def Ended (u : State) : Prop := u.r 0 = u.r 2 ∧ (u.r 2).toInt ≤ 0

theorem verdict_always {j K : Nat} (h : BestOK (s.r BEST)) (hj : s.v vJ = .ofNat 32 j) (hK : s.v vK = .ofNat 32 K) :
    Always verdict s 5 (fun u => (u.r 0 = .ofNat 32 (j + 1) ∧ u.r 2 = .ofNat 32 K) ∨ Ended u) := by
  have b : Blind (fun u : State => (u.r 0 = .ofNat 32 (j + 1) ∧ u.r 2 = .ofNat 32 K) ∨ Ended u) := fun _ _ _ h => h
  refine .seq (n := 1) (m := 4) (Isa.Always.mono (quiet_always [addi BEST 1] (Q := fun u => (u.r BEST = .ofNat 32 0 ∨ ∃ b < 2 ^ 31, u.r BEST = .ofNat 32 (b + 1)) ∧ (u.v vJ = .ofNat 32 j ∧ u.v vK = .ofNat 32 K))
    ⟨trivial, ?_, hj, hK⟩ rfl (fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
  · rcases h with h | ⟨b, hb, h⟩
    · left; simp only [step, set_same, h]; decide
    · right; exact ⟨b, hb, by simp only [step, set_same, h, ← BitVec.ofNat_add]⟩
  · rintro u ⟨h8, uj, uk⟩
    refine .ite (fun _ => ?_) (fun hc => ?_) (n := 3)
    · refine quiet_always [ldv 0 vJ, addi 0 1, ldv 2 vK] ⟨trivial, trivial, trivial, .inl ⟨?_, ?_⟩⟩ rfl b (Nat.le_refl _) <;>
        simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, uj, uk, ← BitVec.ofNat_add]
    · rcases h8 with h8 | ⟨b', hb, h8⟩
      · simp [test, h8] at hc
      · refine quiet_always [li 2 0, sub 2 BEST, mov 0 2] ⟨trivial, trivial, trivial, .inr ⟨?_, ?_⟩⟩ rfl b (Nat.le_refl _) <;>
          simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, h8]
        rcases Nat.lt_or_ge (b' + 1) (2 ^ 31) with h | h
        · rw [toInt_neg (by omega) h]; omega
        · obtain rfl : b' = 2 ^ 31 - 1 := by omega
          decide

/-- While keys are collected: `d` is where the next copy goes, or one past the end if there was no room. -/
structure CollectC (n cap : Nat) (t : List Entry) (k : Nat) (s : State) : Prop where
  env : EnvN n cap s
  at_ : ∃ i e d es, s.r 4 = .ofNat 32 i ∧ i < 2 ^ 31 ∧ s.r 5 = .ofNat 32 e ∧ e ≤ t.length ∧ s.r 6 = .ofNat 32 d ∧ t.length ≤ d ∧ d ≤ cap + 1 ∧ cap + 1 - d ≤ k ∧
    (d = cap + 1 → i = e) ∧ t.length + es.length = min d cap ∧ ListAt s.out 0 (t ++ es) ∧ ∀ x ∈ es, EntryIn n x
  r7 : s.r 7 = .ofNat 32 cap

theorem collectC_blind {t : List Entry} {k : Nat} : Blind (CollectC n cap t k) := fun _ _ hb h => ⟨envN_blind _ _ hb h.env, h.at_, h.r7⟩

theorem collect_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {t : List Entry} (ht : ∀ e ∈ t, EntryIn n e) {k : Nat} (h : CollectC n cap t k s) :
    Always (.while (.lt 4 5) collectStep) s ((12 + 1) * k + 1) (fun u => ∃ k', CollectC n cap t k' u) := by
  refine Isa.Always.mono (Isa.Always.loop (M := isa) (CollectC n cap t) ?_ ?_ h) (Nat.le_refl _) fun u ⟨k', h, _⟩ => ⟨k', h⟩
  · rintro k u ⟨_, ⟨i, e, d, es, r4, hi, r5, he, r6, h1, h2, h3, h4, _⟩, _⟩ hc
    rw [test_lt r4 r5 (by omega) (by omega), decide_eq_true_eq] at hc
    by_cases hd : d = cap + 1
    · have := h4 hd; omega
    · omega
  · intro k u hu hc
    refine Always.once (fun l hl => ?_) (by decide) (fun s l hl ⟨k', hk, h⟩ => ⟨k', hk, collectC_blind s l hl h⟩)
    obtain ⟨env, ⟨i, e, d, es, r4, hi, r5, he, r6, h1, h2, h3, h4, h5, lt, hes⟩, r7⟩ := collectC_blind u l hl hu
    replace hc : isa.test (.lt 4 5) (u.withSrc l) = true := hc
    rw [test_lt r4 r5 (by omega) (by omega), decide_eq_true_eq] at hc
    generalize u.withSrc l = u at env r4 r5 r6 lt r7 ⊢
    have hd : d ≤ cap := by by_cases hd : d = cap + 1; have := h4 hd; omega; omega
    have t2 : isa.test (.lt 6 7) u = decide (d < cap) := test_lt r6 r7 (by omega) (by omega)
    refine .ite (fun hc' => ?_) (fun hc' => ?_) (n := 11) <;> rw [t2] at hc' <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc'
    · have a1 := toNat_ofNat (show i < 2 ^ 32 by omega); have a2 := toNat_ofNat (show i + 1 < 2 ^ 32 by omega); have a3 := toNat_ofNat (show d < 2 ^ 32 by omega)
      have hlen : (t ++ es).length = d := by rw [List.length_append]; omega
      -- the entry copied, and the tape with the copy
      have hki := ent_get (t := t ++ es) (i := i) (by omega)
      obtain ⟨x, hx⟩ : ∃ x, x = ent (t ++ es) i := ⟨_, rfl⟩
      rw [← hx] at hki
      have hxin : EntryIn n x := by
        have := List.mem_of_getElem? hki
        rcases List.mem_append.mp this with h | h
        · exact ht x h
        · exact hes x h
      have k1 := lt _ _ hki
      rw [Nat.zero_add] at k1
      have lt' : ListAt (put u.out d x) 0 (t ++ (es ++ [x])) := by
        rw [← List.append_assoc, listAt_append, Nat.zero_add, hlen]
        exact ⟨lt.frame fun y _ hy => put_other _ (.inl (by omega)), listAt_cons.mpr ⟨put_at _ _ _, listAt_nil⟩⟩
      -- the entry after it
      have hvi := ent_get (t := t ++ (es ++ [x])) (i := i + 1) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      obtain ⟨v, hv⟩ : ∃ v, v = ent (t ++ (es ++ [x])) (i + 1) := ⟨_, rfl⟩
      rw [← hv] at hvi
      have hvin : EntryIn n v := by
        have := List.mem_of_getElem? hvi
        rcases List.mem_append.mp this with h | h
        · exact ht v h
        · rcases List.mem_append.mp h with h | h
          · exact hes v h
          · simp only [List.mem_singleton] at h; rw [h]; exact hxin
      have k2 := lt' _ _ hvi
      rw [Nat.zero_add] at k2
      have a4 := toNat_ofNat (show v.start < 2 ^ 32 by have := hvin.1; omega)
      have e1 : rd32 (wr32 u.out (8 * d) (.ofNat 32 x.start)) (8 * i + 4) = .ofNat 32 x.stop := by rw [rd32_wr32_ne _ (by omega)]; exact k1.2
      have e2 : rd32 (wr32 (wr32 u.out (8 * d) (.ofNat 32 x.start)) (8 * d + 4) (.ofNat 32 x.stop)) (8 * (i + 1)) = .ofNat 32 v.start := k2.1
      have e3 : rd32 (put u.out d x) (8 * (i + 1) + 4) = .ofNat 32 v.stop := k2.2
      refine .seq (n := 9) (m := 2) (.block ?_)
      simp +decide only [Isa.Block, step, State.set, ok, env.size, r4, r6, a1, a2, a3, true_and, Fin.isValue, Fin.reduceEq, reduceIte,
        Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero, k1.1, e1, e2, ← BitVec.ofNat_add, env.len, a4]
      refine ⟨by omega, by omega, by omega, by omega, by omega, hvin.1, ?_⟩
      have fin : ∀ (i' : Nat) (w : State), i' < 2 ^ 31 → w.r 4 = .ofNat 32 i' → w.r 5 = .ofNat 32 e → w.r 6 = .ofNat 32 (d + 1) → w.r 7 = .ofNat 32 cap → w.out = put u.out d x → EnvN n cap w →
          ∃ k' < k, CollectC n cap t k' w := by
        intro i' w g1 g2 g3 g4 g5 g6 g7
        refine ⟨cap + 1 - (d + 1), by omega, g7, ⟨i', e, d + 1, es ++ [x], g2, g1, g3, he, g4, by omega, by omega, Nat.le_refl _, by omega, by simp; omega, by rw [g6]; exact lt', ?_⟩, g5⟩
        intro y hy; rcases List.mem_append.mp hy with hy | hy
        · exact hes y hy
        · simp only [List.mem_singleton] at hy; rw [hy]; exact hxin
      refine .ite (fun _ => .block ?_) (fun _ => .block ?_) (n := 1)
      · simp +decide only [Isa.Block, step, State.set, ok, env.size, a2, true_and, Fin.isValue, Fin.reduceEq, reduceIte, Fin.val_one, Nat.mul_one]
        refine ⟨by omega, fin v.stop _ (by have := hvin.2.2; omega) ?_ ?_ ?_ ?_ rfl ⟨env.len, env.tab, rfl⟩⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
        · exact e3
        · exact r5
        · exact r7
      · simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, ← BitVec.ofNat_add]
        refine fin (i + 1 + 1) _ (by omega) ?_ ?_ ?_ ?_ rfl ⟨env.len, env.tab, rfl⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
        · exact r5
        · exact r7
    · have hd' : d = cap := by omega
      subst hd'
      refine block_run (by decide) ⟨trivial, trivial, k - 1, by omega, ⟨env.len, env.tab, env.size⟩, ⟨e, e, d + 1, es, ?_, by omega, ?_, he, ?_, by omega, Nat.le_refl _, by omega, fun _ => rfl, by omega, lt, hes⟩, ?_⟩ <;>
        simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, r5, r6, r7, ← BitVec.ofNat_add]

/-- Steps for one object, at most, when there are fewer than `2 ^ I` keys. -/
def objectSteps (n cap I : Nat) : Nat := (I + 1) * ((166 * n + 82) * cap + 17) + 13 * cap + 50

theorem object_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {t : List Entry} (htc : t.length ≤ cap) (htn : t.length ≤ n) (ht : ∀ e ∈ t, EntryIn n e) {j I : Nat} (hj : j < t.length)
    (hI : cap < 2 ^ I) (h : CheckingC n cap t j s) : Always object s (objectSteps n cap I) (fun u => CheckingC n cap t (j + 1) u ∨ Ended u) := by
  obtain ⟨h, hlen⟩ := h
  have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
  have ho := h.tape _ _ (ent_get hj)
  rw [Nat.zero_add] at ho
  have hoin := ht _ (List.mem_of_getElem? (ent_get hj))
  have hstop : (ent t j).stop < 2 ^ 31 := by have := hoin.2.2; omega
  -- what the rest of the object needs
  let Kept := fun u : State => u.r 2 = .ofNat 32 t.length ∧ u.v vK = .ofNat 32 t.length ∧ u.v vCAP = .ofNat 32 cap ∧ u.v vJ = .ofNat 32 j
  have kb : Blind Kept := fun _ _ _ h => h
  have total : objectSteps n cap I = 6 + (2 + (((12 + 1) * (cap + 1) + 1) + (3 + ((I + 1) * ((166 * n + 82) * cap + 17) + 13 * cap + 50 - 25 - 13 * cap)))) := by
    unfold objectSteps
    have : 17 ≤ (I + 1) * ((166 * n + 82) * cap + 17) := Nat.le_trans (Nat.le_add_left 17 _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos I))
    omega
  rw [total]
  refine .seq (Isa.Always.mono (quiet_always [stv vJ 0, ldw 5 0 1, mov 4 0, addi 4 1, mov 6 2, ldv 7 vCAP]
    (Q := fun u => (EnvN n cap u ∧ Kept u) ∧ (u.r 4 = .ofNat 32 (j + 1) ∧ u.r 5 = .ofNat 32 (ent t j).stop ∧ u.r 6 = .ofNat 32 t.length ∧ u.r 7 = .ofNat 32 cap ∧ u.out = s.out)) ?_ rfl
    (AndBlind (AndBlind envN_blind kb) fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
  · simp +decide only [Isa.Block, step, State.set, State.setV, ok, h.env.size, h.r0, h.r2, h.vcap, a1, true_and, Fin.isValue, Fin.reduceEq, reduceIte, Fin.val_one, Nat.mul_one, ho.2, ← BitVec.ofNat_add]
    refine ⟨by omega, ⟨⟨hlen, h.env.tab, rfl⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, and_true]
    · exact h.r2
    · exact h.vk
    · exact h.vcap
  rintro u ⟨⟨u1, u2, u3, u4, u5⟩, u6, u7, u8, u9, uo⟩
  refine .seq (n := 2) (Isa.Always.mono (P := fun u => (EnvN n cap u ∧ Kept u) ∧ (u.r 4 = .ofNat 32 (j + 1) ∧ (∃ e, u.r 5 = .ofNat 32 e ∧ e ≤ t.length) ∧ u.r 6 = .ofNat 32 t.length ∧ u.r 7 = .ofNat 32 cap ∧ u.out = s.out))
    (.ite (fun _ => ?_) (fun hc => ?_) (n := 1)) (Nat.le_refl _) ?_)
  · refine quiet_always [mov 5 2] (Q := fun u => (EnvN n cap u ∧ Kept u) ∧ (u.r 4 = .ofNat 32 (j + 1) ∧ (∃ e, u.r 5 = .ofNat 32 e ∧ e ≤ t.length) ∧ u.r 6 = .ofNat 32 t.length ∧ u.r 7 = .ofNat 32 cap ∧ u.out = s.out)) ⟨trivial, ⟨⟨u1.len, u1.tab, u1.size⟩, ?_, u3, u4, u5⟩, ?_, ⟨t.length, ?_, Nat.le_refl _⟩, ?_, ?_, uo⟩ rfl (AndBlind (AndBlind envN_blind kb) fun _ _ _ h => h) (Nat.le_refl _) <;>
      simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption
  · rw [test_lt u2 u7 (by omega) (by omega), decide_eq_false_iff_not] at hc
    exact .nil ⟨⟨u1, u2, u3, u4, u5⟩, u6, ⟨_, u7, by omega⟩, u8, u9, uo⟩
  rintro w ⟨⟨w1, w2, w3, w4, w5⟩, w6, ⟨e, w7, he⟩, w8, w9, wo⟩
  have hc : CollectC n cap t (cap + 1) w := ⟨w1, ⟨j + 1, e, t.length, [], w6, by omega, w7, he, w8, Nat.le_refl _, by omega, by omega, fun h => by omega, by simp; omega, by rw [List.append_nil, wo]; exact h.tape, by simp⟩, w9⟩
  refine .seq ((Always.same [4, 6, 8] [] true (collect_always hn hcap ht hc) (by decide)).mono (Nat.le_refl _) ?_)
  rintro x ⟨⟨_, x1, ⟨_, _, d, es, _, _, _, _, x6, hd1, hd2, _, _, x7, x8, x9⟩, x10⟩, k⟩
  have kx : Kept x := ⟨(k.r 2 (by decide)).trans w2, (k.v _ rfl).trans w3, (k.v _ rfl).trans w4, (k.v _ rfl).trans w5⟩
  -- is there room for sorting?
  refine .seq (n := 3) (Isa.Always.mono (quiet_always [mov 8 6, sub 8 2, add 8 6]
    (Q := fun u => (EnvN n cap u ∧ Kept u) ∧ (u.r 8 = .ofNat 32 (d - t.length + d) ∧ u.r 7 = .ofNat 32 cap ∧ u.r 6 = .ofNat 32 d ∧ u.out = x.out)) ?_ rfl
    (AndBlind (AndBlind envN_blind kb) fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
  · refine ⟨trivial, trivial, trivial, ⟨⟨x1.len, x1.tab, x1.size⟩, ?_, kx.2.1, kx.2.2.1, kx.2.2.2⟩, ?_, ?_, ?_, rfl⟩ <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, x6, x10]
    · exact kx.1
    · rw [kx.1, ofNat_sub hd1, ← BitVec.ofNat_add]
  rintro v ⟨⟨v1, v2, v3, v4, v5⟩, v6, v7, v8, vo⟩
  obtain ⟨M, hM⟩ : ∃ M, M = d - t.length := ⟨_, rfl⟩
  have hcost : (I + 1) * ((166 * n + 82) * M + 17) ≤ (I + 1) * ((166 * n + 82) * cap + 17) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hsplit : (I + 1) * ((166 * n + 82) * M + 17) = I * ((166 * n + 82) * M + 17) + ((166 * n + 82) * M + 17) := by rw [Nat.add_mul, Nat.one_mul]
  have hscan : (166 * n + 60) * M ≤ (166 * n + 82) * M := Nat.mul_le_mul_right _ (by omega)
  refine Isa.Always.mono (n := (7 + ((I * ((166 * n + 82) * M + 17) + 1) + (((166 * n + 60) * M + 6) + 5))) + 1) ?_ (by omega) fun _ h => h
  refine .ite (fun _ => ?_) (fun hroom => ?_)
  · refine quiet_always [li 2 0, mov 0 2] ⟨trivial, trivial, .inr ⟨?_, ?_⟩⟩ rfl (fun u b hb h => h.imp (checkingC_blind u b hb) fun h => h) (by simp; omega) <;>
      simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
  · rw [test_lt v7 v6 (by omega) (by omega), decide_eq_false_iff_not, Nat.not_lt] at hroom
    have hdc : d ≤ cap := by omega
    have hes : es.length = M := by omega
    rw [listAt_append, Nat.zero_add] at x8
    refine .seq (Isa.Always.mono (quiet_always [stv vPI 2, stv vPD 6, stv vPEND 6, mov 1 6, sub 1 2, li 0 1, stv vW 0]
      (Q := fun y => SortingC n cap t.length M 1 t.length (t.length + M) es y ∧ (y.r 0 = .ofNat 32 1 ∧ y.r 1 = .ofNat 32 M ∧ y.out = x.out ∧ y.v vJ = .ofNat 32 j ∧ y.v vCAP = .ofNat 32 cap)) ?_ rfl
      (AndBlind sortingC_blind fun _ _ _ h => h) (Nat.le_refl _)) (Nat.le_refl _) ?_)
    · refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ⟨⟨⟨rfl, v1.tab, v1.size⟩, ?_, ?_, ?_, ?_, ?_, hes, ?_, .inl ⟨rfl, rfl⟩⟩, v1.len, x9⟩, ?_, ?_, vo, ?_, ?_⟩
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact v3
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact v2
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v8]; congr 1; omega
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v8]; congr 1; omega
      · show ListAt v.out _ _; rw [vo]; exact x8.2
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v8, v2]; rw [ofNat_sub hd1, hM]
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact v5
      · simp +decide only [step, State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact v4
    rintro y ⟨y1, y2, y3, y4, y5, y6⟩
    refine .seq ((Always.same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vW, vPI, vPR, vPD, vPEND] true
      (sort_always hn hcap (k := t.length) (m := M) (by omega) I (by omega) (by decide) (by decide) y1 y2 y3 y4) (by decide)).mono (Nat.le_refl _) ?_)
    rintro z ⟨⟨⟨l', w', p', q', z1⟩, z2⟩, kz⟩
    refine .seq ((Always.same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vPR] false (scan_always hn hcap z1 (by omega)) (by decide)).mono (Nat.le_refl _) ?_)
    rintro a ⟨a1, ka⟩
    have aj : a.v vJ = .ofNat 32 j := (ka.v _ rfl).trans ((kz.v _ rfl).trans y5)
    have ak : a.v vK = .ofNat 32 t.length := (ka.v _ rfl).trans z1.1.vk
    have ac : a.v vCAP = .ofNat 32 cap := (ka.v _ rfl).trans ((kz.v _ rfl).trans y6)
    refine (Always.same [0, 2, 8] [] false (verdict_always a1 aj ak) (by decide)).mono (Nat.le_refl _) ?_
    rintro b ⟨b1, kb⟩
    rcases b1 with ⟨b1, b2⟩ | b1
    · refine .inl ⟨⟨⟨rfl, kb.tab.trans (ka.tab.trans z1.1.env.tab), kb.size.trans (ka.size.trans z1.1.env.size)⟩, b1, b2, (kb.v _ rfl).trans ak, (kb.v _ rfl).trans ac, ?_⟩, kb.len.trans (ka.len.trans z1.2.1)⟩
      exact x8.1.frame fun i _ hi => by rw [kb.out rfl, ka.out rfl, z2 i (by omega)]
    · exact .inr b1

/-! ### All objects -/

theorem check_always (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 31) {t : List Entry} (htc : t.length ≤ cap) (htn : t.length ≤ n) (ht : ∀ e ∈ t, EntryIn n e) {I : Nat} (hI : cap < 2 ^ I)
    (hlen : s.src.length = n) (htab : s.tab = strictTable) (hsize : s.size = 8 * cap) (r2 : s.r 2 = .ofNat 32 t.length) (r3 : s.r 3 = .ofNat 32 cap) (lt : ListAt s.out 0 t) :
    Always check s ((objectSteps n cap I + 4) * n + 4) (fun u => InRange n cap u.out (u.r 2)) := by
  let Inv := fun (k : Nat) (u : State) => (∃ j, j ≤ t.length ∧ t.length - j ≤ k ∧ CheckingC n cap t j u) ∨ Ended u
  have ib : ∀ k, Blind (Inv k) := fun k u b hb h => h.imp (fun ⟨j, h0, h1, h2⟩ => ⟨j, h0, h1, checkingC_blind u b hb h2⟩) fun h => h
  refine Isa.Always.mono (n := 3 + ((objectSteps n cap I + 4) * t.length + 1)) ?_ (by have := Nat.mul_le_mul_left (objectSteps n cap I + 4) htn; omega) fun _ h => h
  refine .seq (Isa.Always.mono (quiet_always [stv vK 2, stv vCAP 3, li 0 0] (Q := CheckingC n cap t 0) ?_ rfl checkingC_blind (Nat.le_refl _)) (Nat.le_refl _) fun u hu => ?_)
  · refine ⟨trivial, trivial, trivial, ⟨⟨rfl, htab, hsize⟩, ?_, ?_, ?_, ?_, lt⟩, hlen⟩ <;> simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte] <;> assumption
  have over : ∀ {u : State}, Ended u → isa.test (.lt 0 2) u = false := fun h => by simp only [test, h.1, BitVec.lt_irrefl, decide_false]
  refine Isa.Always.mono (Isa.Always.loop (M := isa) Inv ?_ ?_ (.inl ⟨0, Nat.zero_le _, by omega, hu⟩)) (Nat.le_refl _) ?_
  · rintro k u (⟨j, h0, h1, h, _⟩ | h) hc
    · rw [test_lt h.r0 h.r2 (by omega) (by omega), decide_eq_true_eq] at hc; omega
    · rw [over h] at hc; cases hc
  · rintro k u (⟨j, h0, h1, h⟩ | h) hc
    · rw [test_lt h.1.r0 h.1.r2 (by omega) (by omega), decide_eq_true_eq] at hc
      have next : ∀ {v : State}, CheckingC n cap t (j + 1) v ∨ Ended v → ∃ k' < k, Inv k' v := fun h => ⟨k - 1, by omega, h.imp (fun h => ⟨j + 1, by omega, by omega, h⟩) fun h => h⟩
      have nb : Blind (fun v => ∃ k' < k, Inv k' v) := fun u b hb ⟨k', h1, h2⟩ => ⟨k', h1, ib k' u b hb h2⟩
      -- the byte that begins entry `j`
      refine Isa.Always.mono (n := 2 + (objectSteps n cap I + 1)) (.seq ((Always.once (p := .block [ldw 4 0 0, ldsrc 4 4]) (Q := CheckingC n cap t j) (fun l hl => .block ?_) rfl checkingC_blind).mono (Nat.le_refl _) fun v hv => ?_)) (by omega) fun _ h => h
      · obtain ⟨h, hl'⟩ := checkingC_blind u l hl h
        generalize u.withSrc l = u at h hl' ⊢
        have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
        have ho := h.tape _ _ (ent_get hc)
        have hin := ht _ (List.mem_of_getElem? (ent_get hc))
        rw [Nat.zero_add] at ho
        have a2 := toNat_ofNat (show (ent t j).start < 2 ^ 32 by have := hin.1; omega)
        simp +decide only [Isa.Block, step, State.set, ok, h.env.size, h.r0, a1, true_and, Fin.isValue, Fin.reduceEq, reduceIte, Fin.val_zero, Nat.mul_zero, Nat.add_zero, ho.1, a2, hl']
        refine ⟨by omega, hin.1, ⟨⟨rfl, h.env.tab, rfl⟩, ?_, ?_, h.vk, h.vcap, h.tape⟩, hl'⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
        · exact h.r0
        · exact h.r2
      · refine .ite (fun _ => (object_always hn hcap htc htn ht hc hI hv).mono (Nat.le_refl _) fun _ h => next h) (fun _ => ?_)
        obtain ⟨h, hl⟩ := hv
        refine quiet_always [addi 0 1] (Q := fun v => ∃ k' < k, Inv k' v) ⟨trivial, next (.inl ⟨⟨⟨rfl, h.env.tab, h.env.size⟩, ?_, ?_, h.vk, h.vcap, h.tape⟩, hl⟩)⟩ rfl nb (by unfold objectSteps; simp) <;>
          simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, h.r0, h.r2, ← BitVec.ofNat_add]
    · rw [over h] at hc; cases hc
  · rintro u ⟨k, (⟨j, _, _, h, hl⟩ | h), hc⟩
    · exact .inr ⟨t, htc, h.r2, tapeAt_iff.mpr h.tape, ht⟩
    · exact .inl h.2

end VJson.Core.Strict

namespace VJson.Core
open Strict

/-- Steps that are always enough for the strict parser while the input changes. -/
def _root_.VJson.changingSteps (wide : Bool) (n cap : Nat) : Nat := (objectSteps n cap (Nat.log2 cap + 1) + 4) * n + loopSteps wide n + 13

/-- **The strict parser, whatever happens to the input.** -/
theorem parseStrict_always {wide : Bool} {o₀ : Nat → Byte} {n cap : Nat} {s : State} (hn : n < 2 ^ 31 - 1) (hcap : cap < 2 ^ 31) (hs : s.src.length = n) (h : ParsePre o₀ s.src cap s)
    (htab : s.tab = strictTable) : Always (parseStrict wide) s (changingSteps wide n cap) (fun u => InRange n cap u.out (u.r K)) := by
  refine (parse_then_always hn (by omega) hs h (q := check) (m := (objectSteps n cap (Nat.log2 cap + 1) + 4) * n + 4) ?_ (fun u h => .inl h)).mono
    (by unfold changingSteps; omega) fun _ h => h
  intro t u h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact check_always (by omega) hcap h1 h2 h3 Nat.lt_log2_self h4 (h5.trans htab) h6 h7 h8 (tapeAt_iff.mp h9)

end VJson.Core
