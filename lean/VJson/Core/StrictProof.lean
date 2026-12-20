import VJson.Core.StrictSort
import VJson.KeyFacts

/-! The strict parser reports exactly the documents in which no object repeats a key. -/

namespace VJson

/-- What the strict parser may answer, for the portable program's memory. -/
def StrictResult (src : List Byte) (cap : Nat) (m : Nat → Byte) (r : BitVec 32) : Prop :=
  (0 < r.toInt ∧ ∃ t, Document src t ∧ t.length ≤ cap ∧ r = .ofNat 32 t.length ∧ TapeAt m t ∧
    ∀ j, Spare src t cap j ∧ ∀ i, ¬ Repeats src t j i) ∨
  (r = 0 ∧ ((∃ i, NeedsMore src cap i) ∨ ∃ t j, Document src t ∧ ¬ Spare src t cap j ∧ ∀ j' < j, ∀ i, ¬ Repeats src t j' i)) ∨
  (∃ off : Nat, r.toInt = -((off : Int) + 1) ∧ ((StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i) ∨
    ∃ t j i e, Document src t ∧ FirstRepeat src t j i ∧ (∀ j' ≤ j, Spare src t cap j') ∧ t[i]? = some e ∧ off = e.start))

namespace Core.Strict
open Instr Cond

variable {src : List Byte} {s : State} {cap : Nat}

/-! ### Looking for equal neighbours -/

/-- How `BEST` holds the least start so far. -/
def bestReg (b : Nat) : BitVec 32 := if b = 0 then .ofNat 32 0 - .ofNat 32 1 else .ofNat 32 b

theorem below_best {x b : Nat} (hx : x < 2 ^ 31) (hb : b < 2 ^ 31) : decide (BitVec.ofNat 32 x < bestReg b) = decide (b = 0 ∨ x < b) := by
  unfold bestReg
  by_cases h : b = 0
  · have : (BitVec.ofNat 32 0 - BitVec.ofNat 32 1).toNat = 2 ^ 32 - 1 := by decide
    simp only [h, ite_true, BitVec.lt_def, this, toNat_ofNat (show x < 2 ^ 32 by omega), true_or, decide_true, decide_eq_true_eq]; omega
  · simp only [h, ite_false, false_or]; exact ofNat_lt (by omega) (by omega)

theorem scanLoop_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {e : Nat} (he : e ≤ cap) :
    ∀ (l : List Entry) {a : Entry} {best i : Nat} {s : State}, Env src cap s → i + 1 + l.length = e → EntryAt s.out i a → ListAt s.out (i + 1) l →
    s.r 0 = .ofNat 32 (i + 1) → s.r 1 = .ofNat 32 e → s.v vPEND = .ofNat 32 e → s.r BEST = bestReg best → best < 2 ^ 31 → KeyOK src a → (∀ x ∈ l, KeyOK src x) →
    isa.Runs ok (.while (.lt 0 1) scanStep) s (cost l + 1) (fun u => u.r BEST = bestReg (leastRepeat src best a l) ∧ leastRepeat src best a l < 2 ^ 31) := by
  intro l
  induction l with
  | nil =>
    intro a best i s _ hi _ _ r0 r1 _ r8 hb _ _
    simp only [List.length_nil] at hi
    refine .whileF ?_ ⟨by rw [leastRepeat]; exact r8, by rw [leastRepeat]; exact hb⟩
    rw [test_lt r0 r1 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | cons b l ih =>
    intro a best i s env hi la lb r0 r1 ve r8 hb ka kl
    simp only [List.length_cons] at hi
    have kb := kl b (by simp)
    have hbs : b.start < 2 ^ 31 := by have := kb.1; have := kb.2.1; omega
    obtain ⟨lb, ll⟩ := listAt_cons.mp lb
    have i1 := toNat_ofNat (show i + 1 < 2 ^ 32 by omega)
    refine Isa.Runs.mono (n := (4 + ((54 * min a.len b.len + 191) + (2 + (5 + 3)))) + (cost l + 1) + 1) ?_ (by rw [cost_cons]; omega) fun _ h => h
    refine .whileT (by rw [test_lt r0 r1 (by omega) (by omega), decide_eq_true_eq]; omega) (.seq (.block ?_))
    simp only [Isa.Block, step, ok, true_and]
    -- the two neighbours
    obtain ⟨u, hu⟩ : ∃ u, u = (((s.setV vPR (s.r 0)).set 4 ((s.setV vPR (s.r 0)).r 0)).set 6 (((s.setV vPR (s.r 0)).set 4 ((s.setV vPR (s.r 0)).r 0)).r 0)) := ⟨_, rfl⟩
    rw [← hu]
    have i6 : (u.set 6 (u.r 6 - .ofNat 32 1)).r 6 = .ofNat 32 i := by
      subst hu; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
      rw [ofNat_sub (by omega)]; rfl
    have i4 : (u.set 6 (u.r 6 - .ofNat 32 1)).r 4 = .ofNat 32 (i + 1) := by
      subst hu; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
    have i8 : (u.set 6 (u.r 6 - .ofNat 32 1)).r 8 = bestReg best := by
      subst hu; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact r8
    have vr : u.v vPR = .ofNat 32 (i + 1) := by subst hu; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, r0]
    have ve' : u.v vPEND = .ofNat 32 e := by subst hu; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte, ve]
    have uo : u.out = s.out := by subst hu; rfl
    have ue : Env src cap u := by subst hu; exact ⟨env.input, env.tab, env.size⟩
    clear hu
    refine .seq ((compareEntries_runs hn (by omega) (ue.set _ _) i6 i4 (by show EntryAt u.out _ _; rw [uo]; exact la) (by show EntryAt u.out _ _; rw [uo]; exact lb)
      (by omega) (by omega) ka kb).mono (Nat.le_refl _) ?_)
    rintro v ⟨hv, v8, vv, vo, venv⟩
    have vv' : v.v = u.v := vv
    have vo' : v.out = s.out := vo.trans uo
    refine .seq ((differ_runs v).mono (Nat.le_refl _) ?_)
    rintro _ ⟨rfl, ht⟩
    obtain ⟨best', hbest⟩ : ∃ b', b' = (open Classical in if pts src a = pts src b ∧ (best = 0 ∨ b.start < best) then b.start else best) := ⟨_, rfl⟩
    have hb' : best' < 2 ^ 31 := by rw [hbest]; split <;> assumption
    -- `BEST` moves to this start when it is a repeat and earlier
    refine .seq (n := 5) (m := 3) (Isa.Runs.mono (P := fun w : State => w.r BEST = bestReg best' ∧ w.v = u.v ∧ w.out = s.out ∧ Env src cap w) ?_ (Nat.le_refl _) ?_)
    · refine .ite (fun hc => ?_) (fun hc => ?_) (n := 4) <;> rw [ht] at hc
      · have same := hv.eq.mp (by simpa using hc)
        refine .seq (n := 2) (m := 2) (.block ?_)
        simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, vv', vr, i1, vo', venv.size, lb.1,
          Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        refine ⟨by omega, ?_⟩
        refine .ite (fun hc => ?_) (fun hc => ?_) (n := 1) <;>
          simp +decide only [test, Fin.isValue, Fin.reduceEq, reduceIte, v8, i8, below_best hbs hb, decide_eq_true_eq, decide_eq_false_iff_not] at hc
        · refine .block ⟨trivial, ?_⟩
          rw [ite_eq_left ⟨same, hc⟩] at hbest
          refine ⟨?_, rfl, rfl, venv.input, venv.tab, rfl⟩
          have : b.start ≠ 0 := by have := kb.2.2.1; omega
          simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hbest, bestReg, this, ite_false]
        · rw [ite_eq_right (fun h => hc h.2)] at hbest
          refine nop ⟨?_, rfl, rfl, venv.input, venv.tab, rfl⟩
          simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, hbest]
          exact v8.trans i8
      · have diff : ¬ pts src a = pts src b := fun h => absurd (hv.eq.mpr h) (by simpa using hc)
        rw [ite_eq_right (fun h => diff h.1)] at hbest
        refine nop ⟨?_, vv', vo', venv.input, venv.tab, venv.size⟩
        simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, hbest]
        exact v8.trans i8
    · rintro w ⟨w1, w2, w3, w4⟩
      refine .block ?_
      simp only [Isa.Block, step, ok, true_and]
      have := ih (a := b) (best := best') (i := i + 1) (s := ((w.set 0 (w.v vPR)).set 0 ((w.set 0 (w.v vPR)).r 0 + .ofNat 32 1)).set 1
        (((w.set 0 (w.v vPR)).set 0 ((w.set 0 (w.v vPR)).r 0 + .ofNat 32 1)).v vPEND)) (((w4.set _ _).set _ _).set _ _) (by omega)
        (by show EntryAt w.out _ _; rw [w3]; exact lb) (by show ListAt w.out _ _; rw [w3]; exact ll)
        (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, w2, vr, ← BitVec.ofNat_add])
        (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, w2, ve']) (by show w.v vPEND = _; rw [w2, ve'])
        (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact w1) hb' kb (fun x hx => kl x (List.mem_cons_of_mem _ hx))
      rw [leastRepeat, ← hbest]; exact this

theorem scan_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {k m w p q : Nat} {l : List Entry} (h : Sorting src cap k m w p q l s) (htop : k + 2 * m ≤ cap)
    (hk : ∀ e ∈ l, KeyOK src e) : isa.Runs ok scan s (cost l + 6) (fun u => u.r BEST = bestReg (firstRepeat src l) ∧ firstRepeat src l < 2 ^ 31) := by
  have hp := h.place; have hl := h.len
  refine Isa.Runs.mono (n := 5 + (cost l + 1)) ?_ (by omega) fun _ h => h
  refine .seq (.block ?_)
  simp only [Isa.Block, step, ok, true_and]
  obtain ⟨u, hu⟩ : ∃ u, u = (((s.set 0 (s.v vPI)).set 1 ((s.set 0 (s.v vPI)).v vPEND)).set BEST (.ofNat 32 0)) := ⟨_, rfl⟩
  rw [← hu]
  have r0 : ((u.set BEST (u.r BEST - .ofNat 32 1)).set 0 ((u.set BEST (u.r BEST - .ofNat 32 1)).r 0 + .ofNat 32 1)).r 0 = .ofNat 32 (p + 1) := by
    subst hu; simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, h.vpi, ← BitVec.ofNat_add]
  have r1 : ((u.set BEST (u.r BEST - .ofNat 32 1)).set 0 ((u.set BEST (u.r BEST - .ofNat 32 1)).r 0 + .ofNat 32 1)).r 1 = .ofNat 32 (p + m) := by
    subst hu; simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, h.vpend]
  have r8 : ((u.set BEST (u.r BEST - .ofNat 32 1)).set 0 ((u.set BEST (u.r BEST - .ofNat 32 1)).r 0 + .ofNat 32 1)).r BEST = bestReg 0 := by
    subst hu; simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, bestReg]
  have uo : u.out = s.out := by subst hu; rfl
  have uv : u.v = s.v := by subst hu; rfl
  have ue : Env src cap u := by subst hu; exact ⟨h.env.input, h.env.tab, h.env.size⟩
  clear hu
  cases l with
  | nil =>
    simp only [List.length_nil] at hl
    refine (Isa.Runs.whileF ?_ ⟨r8, Nat.two_pow_pos 31⟩).mono (by omega) fun _ h => h
    rw [test_lt r0 r1 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | cons a l =>
    simp only [List.length_cons] at hl
    have la := listAt_cons.mp h.at_
    rw [← uo] at la
    exact (scanLoop_runs hn hcap (e := p + m) (by omega) l ((ue.set _ _).set _ _) (by omega) la.1 la.2 r0 r1 (by show u.v vPEND = _; rw [uv, h.vpend]) r8 (by decide)
      (hk a (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))).mono (by rw [cost_cons]; omega) fun _ h => h

/-! ### Collecting the keys of an object -/

/-- The low five bits of the byte that begins an entry tell whether the entry has contents. -/
theorem box_bits {len j : Nat} {e : Entry} (h : EntryOK src len j e) :
    e.start < src.length ∧ ((src.getD e.start 0).toNat % 32 = 27 ↔ IsBox src e) := by
  have known : ∀ c, src[e.start]? = some c → e.start < src.length ∧ src.getD e.start 0 = c := fun c hc =>
    ⟨(List.getElem?_eq_some_iff.mp hc).1, by rw [List.getD_eq_getElem?_getD, hc]; rfl⟩
  have no : ∀ c, src[e.start]? = some c → c.toNat % 32 ≠ 27 → c ≠ ch '[' → c ≠ ch '{' →
      e.start < src.length ∧ ((src.getD e.start 0).toNat % 32 = 27 ↔ IsBox src e) := fun c hc h1 h2 h3 =>
    ⟨(known c hc).1, by rw [(known c hc).2]; exact ⟨fun h => absurd h h1, fun h => absurd h (not_box hc h2 h3)⟩⟩
  cases h with
  | box a _ _ =>
    have : ∃ c, src[e.start]? = some c ∧ c.toNat % 32 = 27 := by
      rcases a with a | a
      · exact ⟨_, a, by decide⟩
      · exact ⟨_, a, by decide⟩
    obtain ⟨c, hc, h27⟩ := this
    exact ⟨(known c hc).1, by rw [(known c hc).2]; exact ⟨fun _ => a, fun _ => h27⟩⟩
  | string a _ _ _ _ => exact no _ a (by decide) (by decide) (by decide)
  | literal a _ _ _ => rcases a with a | a | a <;> exact no _ a (by decide) (by decide) (by decide)
  | number a _ _ _ =>
    rcases a with a | ⟨b, a, hd⟩
    · exact no _ a (by decide) (by decide) (by decide)
    · have key : ∀ b, IsDigit b → b.toNat % 32 ≠ 27 := by decide
      exact no _ a (key b hd) (digit_no_bracket b hd).1 (digit_no_bracket b hd).2

/-- **Collecting** copies the keys to index `d` and up, or finds that they do not fit. -/
theorem collect_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {t : List Entry} (w : WellFormed src t) {i stop : Nat} {ks : List Nat} (h : Keys src t i stop ks) :
    ∀ {d : Nat} {s : State}, Env src cap s → s.r 4 = .ofNat 32 i → s.r 5 = .ofNat 32 stop → s.r 6 = .ofNat 32 d → s.r 7 = .ofNat 32 cap → ListAt s.out 0 t →
    t.length ≤ d → d ≤ cap → stop ≤ t.length →
    isa.Runs ok (.while (.lt 4 5) collectStep) s (13 * ks.length + 1) (fun u => (∀ x, x < 8 * d → u.out x = s.out x) ∧
      ((d + ks.length ≤ cap ∧ u.r 6 = .ofNat 32 (d + ks.length) ∧ ListAt u.out d (ks.map (ent t))) ∨ (cap < d + ks.length ∧ u.r 6 = .ofNat 32 (cap + 1)))) := by
  induction h with
  | nil =>
    intro d s _ r4 r5 r6 _ _ _ h2 h3
    refine .whileF ?_ ⟨fun _ _ => rfl, .inl ⟨by simpa using h2, r6, listAt_nil⟩⟩
    rw [test_lt r4 r5 (by omega) (by omega)]; simp
  | @cons i m stop ks a him hks ih =>
    intro d s env r4 r5 r6 r7 lt h1 h2 h3
    have hle := hks.le
    obtain ⟨v, hv, hbox, hnot⟩ := a
    have hi : i + 1 < t.length := (List.getElem?_eq_some_iff.mp hv).1
    have hki := ent_get (t := t) (i := i) (by omega)
    have t1 : isa.test (.lt 4 5) s = true := by rw [test_lt r4 r5 (by omega) (by omega), decide_eq_true_eq]; omega
    have t2 : isa.test (.lt 6 7) s = decide (d < cap) := test_lt r6 r7 (by omega) (by omega)
    by_cases hroom : ¬ d < cap
    · refine Isa.Runs.mono (n := (2 + 1) + 1 + 1) (.whileT t1 (.iteF (by rw [t2]; simpa using hroom) (n := 2) (.block ?_))) (by simp only [List.length_cons]; omega) fun _ h => h
      simp only [Isa.Block, step, ok, true_and]
      refine .whileF ?_ ⟨fun _ _ => rfl, .inr ⟨by simp only [List.length_cons]; omega, ?_⟩⟩
      · simp +decide only [test, State.set, Fin.isValue, Fin.reduceEq, reduceIte, BitVec.lt_irrefl, decide_false]
      · simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, r6, ← BitVec.ofNat_add]
        congr 1; omega
    · rw [Classical.not_not] at hroom
      have a1 := toNat_ofNat (show i < 2 ^ 32 by omega); have a2 := toNat_ofNat (show i + 1 < 2 ^ 32 by omega); have a3 := toNat_ofNat (show d < 2 ^ 32 by omega)
      obtain ⟨hvs, hbits⟩ := box_bits (w.entries _ _ hv)
      have a4 := toNat_ofNat (show v.start < 2 ^ 32 by omega)
      -- the key, read and copied, then the value after it
      have k1 := lt _ _ hki; have k2 := lt _ _ hv
      rw [Nat.zero_add] at k1 k2
      have e1 : rd32 (wr32 s.out (8 * d) (.ofNat 32 (ent t i).start)) (8 * i + 4) = .ofNat 32 (ent t i).stop := by rw [rd32_wr32_ne _ (by omega)]; exact k1.2
      have far : ∀ x < 8 * d, put s.out d (ent t i) x = s.out x := fun x hx => put_other _ (.inl hx)
      have e2 : rd32 (wr32 (wr32 s.out (8 * d) (.ofNat 32 (ent t i).start)) (8 * d + 4) (.ofNat 32 (ent t i).stop)) (8 * (i + 1)) = .ofNat 32 v.start :=
        (k2.frame fun x _ hx => far x (by omega)).1
      have k3 : rd32 (put s.out d (ent t i)) (8 * (i + 1) + 4) = .ofNat 32 v.stop := (k2.frame fun x _ hx => far x (by omega)).2
      refine Isa.Runs.mono (n := ((9 + 2) + 1) + (13 * ks.length + 1) + 1) (.whileT t1 (.iteT (by rw [t2]; simpa using hroom) (n := 11) (.seq (n := 9) (m := 2) (.block ?_))))
        (by simp only [List.length_cons]; omega) fun _ h => h
      simp +decide only [Isa.Block, step, State.set, ok, env.size, r4, r6, a1, a2, a3, true_and, Fin.isValue, Fin.reduceEq, reduceIte,
        Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero, k1.1, e1, e2, ← BitVec.ofNat_add, env.input, a4, byte_ofNat, low_mod _ 5 (by decide)]
      refine ⟨by omega, by omega, by omega, by omega, by omega, hvs, ?_⟩
      -- step over the value
      refine Isa.Runs.mono (P := fun u : State => u.r 4 = .ofNat 32 m ∧ u.r 5 = .ofNat 32 stop ∧ u.r 6 = .ofNat 32 (d + 1) ∧ u.r 7 = .ofNat 32 cap ∧
        u.out = put s.out d (ent t i) ∧ Env src cap u) ?_ (Nat.le_refl _) ?_
      · have hlow : (src.getD v.start 0).toNat % 2 ^ 5 < 2 ^ 32 := by omega
        refine .ite (fun hc => ?_) (fun hc => ?_) (n := 1) <;>
          rw [test_eqi (x := (src.getD v.start 0).toNat % 2 ^ 5) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) hlow (by decide)] at hc
        · have hb := hbits.mp (by simpa using hc)
          refine .block ?_
          simp +decide only [Isa.Block, step, State.set, ok, env.size, a2, true_and, Fin.isValue, Fin.reduceEq, reduceIte, Fin.val_one, Nat.mul_one]
          refine ⟨by omega, ?_, r5, r7, rfl, rfl, env.tab, rfl⟩
          rw [hbox hb]; exact k3
        · have hb : ¬ IsBox src v := fun h => by have := hbits.mpr h; have := of_decide_eq_false hc; omega
          refine .block ?_
          simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, ← BitVec.ofNat_add]
          exact ⟨by rw [hnot hb], r5, r7, rfl, rfl, env.tab, rfl⟩
      · rintro u ⟨u4, u5, u6, u7, uo, ue⟩
        refine (ih ue u4 u5 u6 u7 (lt.frame fun x _ hx => by rw [uo, far x (by omega)]) (by omega) (by omega) h3).mono (Nat.le_refl _) ?_
        rintro x ⟨x1, x2⟩
        refine ⟨fun y hy => by rw [x1 y (by omega), uo, far y hy], ?_⟩
        rcases x2 with ⟨x2, x3, x4⟩ | ⟨x2, x3⟩
        · refine .inl ⟨by simp only [List.length_cons]; omega, by rw [x3, List.length_cons]; congr 1; omega, ?_⟩
          rw [List.map_cons, listAt_cons]
          exact ⟨(put_at s.out d (ent t i)).frame fun y _ hy => by rw [x1 y (by omega), uo], x4⟩
        · exact .inr ⟨by simp only [List.length_cons]; omega, x3⟩

/-! ### One object -/

theorem verdict_runs {j K b : Nat} (hb : b < 2 ^ 31) (h : s.r BEST = bestReg b) (hj : s.v vJ = .ofNat 32 j) (hK : s.v vK = .ofNat 32 K) :
    isa.Runs ok verdict s 5 (fun u => u.v = s.v ∧ u.out = s.out ∧ u.src = s.src ∧ u.tab = s.tab ∧ u.size = s.size ∧
      (b = 0 → u.r 0 = .ofNat 32 (j + 1) ∧ u.r 2 = .ofNat 32 K) ∧ (b ≠ 0 → u.r 0 = u.r 2 ∧ u.r 2 = .ofNat 32 0 - .ofNat 32 (b + 1))) := by
  refine .seq (n := 1) (m := 4) (.block ⟨trivial, ?_⟩)
  have e : (step (.addi BEST 1) s).r BEST = if b = 0 then .ofNat 32 0 else .ofNat 32 (b + 1) := by
    simp only [step, set_same, h, bestReg]
    split
    · decide
    · rw [BitVec.ofNat_add]
  have ev : (step (.addi BEST 1) s).v = s.v := rfl
  have test : isa.test (.eqi BEST 0) (step (.addi BEST 1) s) = decide (b = 0) := by
    by_cases h0 : b = 0
    · rw [ite_eq_left h0] at e; rw [test_eqi e (by decide) (by decide)]; simp [h0]
    · rw [ite_eq_right h0] at e; rw [test_eqi e (by omega) (by decide)]; simp [h0]
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 3) <;> rw [test] at hc
  · have h0 : b = 0 := by simpa using hc
    refine .block ?_
    simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, hj, hK, ← BitVec.ofNat_add]
    exact ⟨fun _ => trivial, fun h => absurd h0 h⟩
  · have h0 : b ≠ 0 := by simpa using hc
    rw [ite_eq_right h0] at e
    refine .block ?_
    have e' : (s.set BEST (s.r BEST + .ofNat 32 1)).r 8 = .ofNat 32 (b + 1) := e
    simp only [Isa.Block, step, ok, true_and]
    generalize hu : s.set BEST (s.r BEST + .ofNat 32 1) = u at e' ⊢
    refine ⟨by subst hu; rfl, by subst hu; rfl, by subst hu; rfl, by subst hu; rfl, by subst hu; rfl, fun h => absurd h h0, fun _ => ?_⟩
    simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, e']

/-- Before looking at entry `j`: the tape is `t`, and `K` and `CAP` are stored. -/
structure Checking (src : List Byte) (cap : Nat) (t : List Entry) (j : Nat) (s : State) : Prop where
  env : Env src cap s
  r0 : s.r 0 = .ofNat 32 j
  r2 : s.r 2 = .ofNat 32 t.length
  vk : s.v vK = .ofNat 32 t.length
  vcap : s.v vCAP = .ofNat 32 cap
  tape : ListAt s.out 0 t

/-- What is known after object `j`: go on, or stop with the result in `r2`. -/
def ObjectDone (src : List Byte) (cap : Nat) (t : List Entry) (j : Nat) (u : State) : Prop :=
  (Checking src cap t (j + 1) u ∧ Spare src t cap j ∧ ∀ i, ¬ Repeats src t j i) ∨
  (u.r 0 = u.r 2 ∧ u.r 2 = 0 ∧ ¬ Spare src t cap j) ∨
  (u.r 0 = u.r 2 ∧ Spare src t cap j ∧ ∃ i, Repeats src t j i ∧ (∀ i' < i, ¬ Repeats src t j i') ∧ i < t.length ∧ (ent t i).start < 2 ^ 31 - 1 ∧
    u.r 2 = .ofNat 32 0 - .ofNat 32 ((ent t i).start + 1))

theorem cost_le {t : List Entry} {ks : List Nat} : cost (ks.map (ent t)) + 21 * ks.length + 17 ≤ 62 * weight t ks := by
  unfold cost weight
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem object_runs (hn : src.length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 31) {t : List Entry} (w : WellFormed src t) (ht : t.length ≤ cap) {j I : Nat} {ks : List Nat}
    (hk : ObjectKeys src t j ks) (hI : ks.length < 2 ^ I) (hks : ks.length ≤ t.length) (h : Checking src cap t j s) :
    isa.Runs ok object s (62 * (I + 1) * weight t ks + 15) (ObjectDone src cap t j) := by
  have okk := hk.ok w
  obtain ⟨o, h1, h2, h3⟩ := id hk
  have hj := (List.getElem?_eq_some_iff.mp h1).1
  have hstop : o.stop ≤ t.length := by
    cases w.entries _ _ h1 with
    | box _ _ c => exact c
    | string a _ _ _ _ => exact absurd (.inr h2) (not_box a (by decide) (by decide))
    | literal a _ _ _ => simp only [IsObject] at h2; rw [h2] at a; simp at a
    | number a _ _ _ =>
      simp only [IsObject] at h2; rw [h2] at a
      rcases a with a | ⟨b, a, a'⟩
      · simp at a
      · simp only [Option.some.injEq] at a; subst a; exact absurd a' (by decide)
  have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
  have ho := h.tape _ _ h1
  rw [Nat.zero_add] at ho
  -- total cost
  have hcost := cost_le (t := t) (ks := ks)
  have total : I * (cost (ks.map (ent t)) + 21 * ks.length + 17) + (cost (ks.map (ent t)) + 21 * ks.length + 17) ≤ 62 * (I + 1) * weight t ks := by
    rw [show 62 * (I + 1) * weight t ks = (I + 1) * (62 * weight t ks) by rw [Nat.mul_comm 62, Nat.mul_assoc], ← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ hcost
  refine Isa.Runs.mono (n := 6 + (2 + ((13 * ks.length + 1) + (3 + ((7 + ((I * (cost (ks.map (ent t)) + 21 * ks.length + 17) + 1) + ((cost (ks.map (ent t)) + 6) + 5))) + 1)))))
    ?_ (by omega) fun _ h => h
  refine .seq (.block ?_)
  simp +decide only [Isa.Block, step, State.set, State.setV, ok, h.env.size, h.r0, h.r2, h.vcap, a1, true_and, Fin.isValue, Fin.reduceEq, reduceIte,
    Fin.val_one, Nat.mul_one, ho.2, ← BitVec.ofNat_add]
  refine ⟨by omega, ?_⟩
  obtain ⟨s', hs'⟩ : ∃ s' : State, s' = { r := fun q => if q = 7 then BitVec.ofNat 32 cap else if q = 6 then BitVec.ofNat 32 t.length else if q = 4 then BitVec.ofNat 32 (j + 1) else if q = 4 then BitVec.ofNat 32 j else if q = 5 then BitVec.ofNat 32 o.stop else s.r q, v := fun i => if i = vJ then BitVec.ofNat 32 j else s.v i, src := s.src, tab := s.tab, out := s.out, size := 8 * cap } := ⟨_, rfl⟩
  rw [← hs']
  have env' : Env src cap s' := by subst hs'; exact ⟨h.env.input, h.env.tab, rfl⟩
  have out' : s'.out = s.out := by subst hs'; rfl
  have q4 : s'.r 4 = .ofNat 32 (j + 1) := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
  have q5 : s'.r 5 = .ofNat 32 o.stop := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
  have q6 : s'.r 6 = .ofNat 32 t.length := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
  have q7 : s'.r 7 = .ofNat 32 cap := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
  have q2 : s'.r 2 = .ofNat 32 t.length := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]; exact h.r2
  have wk : s'.v vK = .ofNat 32 t.length := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]; exact h.vk
  have wc : s'.v vCAP = .ofNat 32 cap := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]; exact h.vcap
  have wj : s'.v vJ = .ofNat 32 j := by subst hs'; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
  clear hs'
  -- the object does end inside the tape
  refine .seq (.iteF (by rw [test_lt q2 q5 (by omega) (by omega), decide_eq_false_iff_not]; omega) (n := 1) (nop ?_))
  refine .seq ((runs_same [4, 6, 8] [] true (collect_runs (by omega) hcap w h3 env' q4 q5 q6 q7 (out' ▸ h.tape) (Nat.le_refl _) ht hstop) (by decide)).mono (Nat.le_refl _) ?_)
  rintro u ⟨⟨u1, u2⟩, k⟩
  have r2 := (k.r 2 (by decide)).trans q2; have r7 := (k.r 7 (by decide)).trans q7
  have vk := (k.v vK (by decide)).trans wk; have vc := (k.v vCAP (by decide)).trans wc; have vj := (k.v vJ (by decide)).trans wj
  have uenv := env'.same k
  have tape' : ListAt u.out 0 t := h.tape.frame fun x _ hx => by rw [u1 x (by omega), out']
  -- is there room for sorting?
  refine .seq (n := 3) (.block ?_)
  simp only [Isa.Block, step, ok, true_and]
  obtain ⟨v, hv⟩ : ∃ v, v = (((u.set 8 (u.r 6)).set 8 ((u.set 8 (u.r 6)).r 8 - (u.set 8 (u.r 6)).r 2)).set 8 (((u.set 8 (u.r 6)).set 8 ((u.set 8 (u.r 6)).r 8 - (u.set 8 (u.r 6)).r 2)).r 8 + ((u.set 8 (u.r 6)).set 8 ((u.set 8 (u.r 6)).r 8 - (u.set 8 (u.r 6)).r 2)).r 6)) := ⟨_, rfl⟩
  rw [← hv]
  have v8 : v.r 8 = u.r 6 - .ofNat 32 t.length + u.r 6 := by subst hv; simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, r2]
  have vsame : ∀ q, q ≠ 8 → v.r q = u.r q := by intro q hq; subst hv; simp only [State.set, hq, ite_false]
  have vv : v.v = u.v := by subst hv; rfl
  have vo : v.out = u.out := by subst hv; rfl
  have ve : Env src cap v := by subst hv; exact ⟨uenv.input, uenv.tab, uenv.size⟩
  clear hv
  have spare_iff : Spare src t cap j ↔ t.length + 2 * ks.length ≤ cap := ⟨fun h => h ks hk, fun h ks' hk' => by rw [hk'.unique hk]; exact h⟩
  have test : isa.test (.lt 7 8) v = decide (cap < t.length + 2 * ks.length) := by
    rcases u2 with ⟨h1, h6, _⟩ | ⟨h1, h6⟩
    · refine test_lt ((vsame 7 (by decide)).trans r7) (y := t.length + 2 * ks.length) ?_ (by omega) (by omega)
      rw [v8, h6, ofNat_sub (by omega), ← BitVec.ofNat_add]; congr 1; omega
    · rw [test_lt ((vsame 7 (by decide)).trans r7) (y := cap + 1 - t.length + (cap + 1)) (by rw [v8, h6, ofNat_sub (by omega), ← BitVec.ofNat_add]) (by omega) ?_]
      · have e1 : cap < cap + 1 - t.length + (cap + 1) := by omega
        have e2 : cap < t.length + 2 * ks.length := by omega
        simp only [e1, e2]
      · have := Nat.lt_of_le_of_lt (Nat.zero_le _) hj; omega
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 7 + ((I * (cost (ks.map (ent t)) + 21 * ks.length + 17) + 1) + ((cost (ks.map (ent t)) + 6) + 5))) <;> rw [test] at hc
  · simp only [decide_eq_true_eq] at hc
    refine block_run (by simp only [List.length_cons, List.length_nil]; omega) ?_
    simp +decide only [Isa.Block, step, State.set, ok, true_and]
    refine .inr (.inl ⟨by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte], by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte], fun h => ?_⟩)
    have := spare_iff.mp h; omega
  · simp only [decide_eq_false_iff_not, Nat.not_lt] at hc
    have sp := spare_iff.mpr hc
    have u2 : u.r 6 = .ofNat 32 (t.length + ks.length) ∧ ListAt u.out t.length (ks.map (ent t)) := by
      rcases u2 with ⟨_, h6, lk⟩ | ⟨h1', _⟩
      · exact ⟨h6, lk⟩
      · omega
    obtain ⟨h6, lk⟩ := u2
    -- the first buffer is full, the second is free
    refine .seq (.block ?_)
    simp only [Isa.Block, step, ok, true_and]
    obtain ⟨x, hx⟩ : ∃ x, x = ((((((v.setV vPI (v.r 2)).setV vPD ((v.setV vPI (v.r 2)).r 6)).setV vPEND (((v.setV vPI (v.r 2)).setV vPD ((v.setV vPI (v.r 2)).r 6)).r 6)).set 1 ((((v.setV vPI (v.r 2)).setV vPD ((v.setV vPI (v.r 2)).r 6)).setV vPEND (((v.setV vPI (v.r 2)).setV vPD ((v.setV vPI (v.r 2)).r 6)).r 6)).r 6)))) := ⟨_, rfl⟩
    rw [← hx]
    have x1 : x.r 1 = .ofNat 32 (t.length + ks.length) := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact (vsame 6 (by decide)).trans h6
    have x2 : x.r 2 = .ofNat 32 t.length := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact (vsame 2 (by decide)).trans r2
    have xpi : x.v vPI = .ofNat 32 t.length := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact (vsame 2 (by decide)).trans r2
    have xpd : x.v vPD = .ofNat 32 (t.length + ks.length) := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact (vsame 6 (by decide)).trans h6
    have xpe : x.v vPEND = .ofNat 32 (t.length + ks.length) := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact (vsame 6 (by decide)).trans h6
    have xk : x.v vK = .ofNat 32 t.length := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; rw [vv]; exact vk
    have xc : x.v vCAP = .ofNat 32 cap := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; rw [vv]; exact vc
    have xj : x.v vJ = .ofNat 32 j := by
      subst hx; simp +decide only [State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; rw [vv]; exact vj
    have xo : x.out = u.out := by subst hx; exact vo
    have xe : Env src cap x := by subst hx; exact ⟨ve.input, ve.tab, ve.size⟩
    clear hx
    obtain ⟨y, hy⟩ : ∃ y, y = ((x.set 1 (x.r 1 - x.r 2)).set 0 (.ofNat 32 1)) := ⟨_, rfl⟩
    rw [← hy]
    have y0 : y.r 0 = .ofNat 32 1 := by subst hy; exact set_same _ _ _
    have y1 : y.r 1 = .ofNat 32 ks.length := by
      subst hy; simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, x1, x2]; rw [ofNat_sub (by omega)]; congr 1; omega
    have yv : y.v = x.v := by subst hy; rfl
    have yo : y.out = u.out := by subst hy; exact xo
    have ye : Env src cap y := by subst hy; exact ⟨xe.input, xe.tab, xe.size⟩
    clear hy
    have start : Sorting src cap t.length ks.length 1 t.length (t.length + ks.length) (ks.map (ent t)) (y.setV vW (y.r 0)) := by
      refine ⟨⟨ye.input, ye.tab, ye.size⟩, ?_, ?_, ?_, ?_, ?_, List.length_map _, ?_, .inl ⟨rfl, rfl⟩⟩
      · simp +decide only [State.setV, Fin.isValue, Fin.reduceEq, reduceIte, yv]; exact xk
      · simp +decide only [State.setV, Fin.isValue, Fin.reduceEq, reduceIte, y0]
      · simp +decide only [State.setV, Fin.isValue, Fin.reduceEq, reduceIte, yv]; exact xpi
      · simp +decide only [State.setV, Fin.isValue, Fin.reduceEq, reduceIte, yv]; exact xpe
      · simp +decide only [State.setV, Fin.isValue, Fin.reduceEq, reduceIte, yv]; exact xpd
      · show ListAt y.out _ _; rw [yo]; exact lk
    refine .seq ((runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vW, vPI, vPR, vPD, vPEND] true
      (sort_runs (by omega) hcap (k := t.length) (m := ks.length) hc I (by omega) (by decide) (by decide) start (sorted_one _ _) y0 y1 okk) (by decide)).mono (Nat.le_refl _) ?_)
    rintro z ⟨⟨l', w', p', q', z1, z2, z3, z4⟩, kz⟩
    have zo : ∀ i < 8 * t.length, z.out i = u.out i := fun i hi => (z4 i (.inl hi)).trans (by show y.out i = _; rw [yo])
    have zk : z.v vK = .ofNat 32 t.length := z1.vk
    have zc : z.v vCAP = .ofNat 32 cap := (kz.v _ (by decide)).trans (by show y.v vCAP = _; rw [yv, xc])
    have zj : z.v vJ = .ofNat 32 j := (kz.v _ (by decide)).trans (by show y.v vJ = _; rw [yv, xj])
    refine .seq ((runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vPR] false (scan_runs (by omega) hcap z1 hc (fun e he => okk e (z2.mem_iff.mp he))) (by decide)).mono
      (by rw [cost_perm z2]; exact Nat.le_refl _) ?_)
    rintro a ⟨⟨b1, b2⟩, ka⟩
    refine (verdict_runs b2 b1 ((ka.v vJ (by decide)).trans zj) ((ka.v vK (by decide)).trans zk)).mono (Nat.le_refl _) ?_
    rintro b ⟨c1, c2, c3, c4, c5, c6, c7⟩
    rcases firstRepeat_spec w hk z2 z3 with ⟨h0, hno⟩ | ⟨i, hr, h0, hil, hmin⟩
    · obtain ⟨d1, d2⟩ := c6 h0
      have ae := z1.env.same ka
      refine .inl ⟨⟨⟨c3.trans ae.input, c4.trans ae.tab, c5.trans ae.size⟩, d1, d2, by rw [c1]; exact (ka.v vK (by decide)).trans zk,
        by rw [c1]; exact (ka.v vCAP (by decide)).trans zc, ?_⟩, sp, hno⟩
      exact tape'.frame fun x _ hx => by rw [c2, ka.out rfl, zo x (by omega)]
    · obtain ⟨ks', hk', hi⟩ := not_repeats hr
      cases hk.unique hk'
      have kok := okk _ (List.mem_map_of_mem hi)
      have hne : firstRepeat src l' ≠ 0 := by rw [h0]; have := kok.2.2.1; omega
      obtain ⟨d1, d2⟩ := c7 hne
      exact .inr (.inr ⟨d1, sp, i, hr, hmin, hil, by have := kok.1; have := kok.2.1; omega, by rw [d2, h0]⟩)

/-! ### All objects -/

theorem beyond {t : List Entry} {j : Nat} (h : t.length ≤ j) : Spare src t cap j ∧ ∀ i, ¬ Repeats src t j i := by
  have none : t[j]? = none := List.getElem?_eq_none h
  constructor
  · rintro ks ⟨o, h1, _⟩; rw [none] at h1; cases h1
  · rintro i ⟨ks, _, _, _, ⟨o, h1, _⟩, _⟩; rw [none] at h1; cases h1

theorem checkLoop_runs (hn : src.length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 31) {t : List Entry} (doc : Document src t) (hpos : 0 < t.length) (ht : t.length ≤ cap) {I S : Nat}
    (hI : src.length < 2 ^ I) {j n c : Nat} (load : Load src t S j n c) :
    ∀ {s : State}, n = t.length → Checking src cap t j s → (∀ j' < j, Spare src t cap j' ∧ ∀ i, ¬ Repeats src t j' i) →
    isa.Runs ok (.while (.lt 0 2) checkStep) s (62 * (I + 1) * c + 19 * (n - j) + 1) (fun u => StrictResult src cap u.out (u.r 2)) := by
  have w := doc.wellFormed
  have hlen := doc.length_le
  -- look at the byte that begins entry `j`
  have look : ∀ {j : Nat} {s : State} {e : Entry} {p q : P} {b : Bool} {m : Nat} {Q : State → Prop}, t[j]? = some e → Checking src cap t j s → (b = true ↔ IsObject src e) →
      (∀ u, Checking src cap t j u → isa.Runs ok (if b then p else q) u m Q) →
      isa.Runs ok (.seq (.block [ldw 4 0 0, ldsrc 4 4]) (.ite (eqi 4 0x7B) p q)) s (3 + m) Q := by
    intro j s e p q b m Q he h hb hq
    have hj := (List.getElem?_eq_some_iff.mp he).1
    have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
    obtain ⟨hs, _⟩ := box_bits (w.entries _ _ he)
    have a2 := toNat_ofNat (show e.start < 2 ^ 32 by omega)
    have ho := h.tape _ _ he
    rw [Nat.zero_add] at ho
    refine Isa.Runs.mono (n := 2 + (m + 1)) (.seq (.block ?_)) (by omega) fun _ h => h
    simp +decide only [Isa.Block, step, State.set, ok, h.env.size, h.r0, a1, true_and, Fin.isValue, Fin.reduceEq, reduceIte, Fin.val_zero, Nat.mul_zero, Nat.add_zero,
      ho.1, h.env.input, a2, byte_ofNat]
    refine ⟨by omega, hs, ?_⟩
    generalize hu : ({ r := _, v := _, src := _, tab := _, out := _, size := _ } : State) = u
    have hc : Checking src cap t j u := by
      subst hu
      refine ⟨⟨rfl, h.env.tab, rfl⟩, ?_, ?_, h.vk, h.vcap, h.tape⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
      · exact h.r0
      · exact h.r2
    have r4 : u.r 4 = .ofNat 32 (src.getD e.start 0).toNat := by subst hu; simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
    have hbyte := (src.getD e.start 0).isLt
    have test : isa.test (.eqi 4 0x7B) u = b := by
      rw [test_eqi r4 (by omega) (by decide), Bool.eq_iff_iff, decide_eq_true_eq, hb, IsObject, List.getElem?_eq_getElem hs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      constructor
      · intro h; exact congrArg some (BitVec.eq_of_toNat_eq h)
      · intro h; rw [Option.some.injEq] at h; rw [Option.getD_some, h]; rfl
    have := hq u hc
    cases b with
    | true => exact .iteT test this
    | false => exact .iteF test this
  induction load with
  | @nil i =>
    intro s e h before
    refine (Isa.Runs.whileF ?_ ?_).mono (by omega) fun _ h => h
    · rw [test_lt h.r0 h.r2 (by omega) (by omega)]; simp [e]
    · refine .inl ⟨by rw [h.r2, toInt_pos (by omega)]; omega, t, doc, ht, h.r2, tapeAt_iff.mpr h.tape, fun j => ?_⟩
      by_cases hj : j < t.length
      · exact before j (by omega)
      · exact beyond (by omega)
  | @other j n e c he hno rest ih =>
    intro s en h before
    have hj := (List.getElem?_eq_some_iff.mp he).1
    refine Isa.Runs.mono (n := (3 + 1) + (62 * (I + 1) * c + 19 * (n - (j + 1)) + 1) + 1) ?_ (by omega) fun _ h => h
    refine .whileT (by rw [test_lt h.r0 h.r2 (by omega) (by omega), decide_eq_true_eq]; omega) (look he h (b := false) (by simpa using hno) fun u hu => ?_)
    refine .block ⟨trivial, ih en ⟨⟨hu.env.input, hu.env.tab, hu.env.size⟩, ?_, ?_, hu.vk, hu.vcap, hu.tape⟩ fun j' hj' => ?_⟩
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu.r0, ← BitVec.ofNat_add]
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu.r2]
    · by_cases e' : j' = j
      · subst e'
        constructor
        · rintro ks ⟨o, h1, h2, _⟩; rw [he, Option.some.injEq] at h1; subst h1; exact absurd h2 hno
        · rintro i ⟨ks, _, _, _, ⟨o, h1, h2, _⟩, _⟩; rw [he, Option.some.injEq] at h1; subst h1; exact absurd h2 hno
      · exact before j' (by omega)
  | @object j n ks c hk _ rest ih =>
    intro s en h before
    obtain ⟨o, he, hobj, hkeys⟩ := id hk
    have hj := (List.getElem?_eq_some_iff.mp he).1
    have hks : ks.length ≤ t.length := by
      have h1 := hkeys.length
      cases w.entries _ _ he with
      | box _ _ c => omega
      | string a _ _ _ _ => exact absurd (.inr hobj) (not_box a (by decide) (by decide))
      | literal a _ _ _ => simp only [IsObject] at hobj; rw [hobj] at a; simp at a
      | number a _ _ _ =>
        simp only [IsObject] at hobj; rw [hobj] at a
        rcases a with a | ⟨b, a, a'⟩
        · simp at a
        · simp only [Option.some.injEq] at a; subst a; exact absurd a' (by decide)
    refine Isa.Runs.mono (n := (3 + (62 * (I + 1) * weight t ks + 15)) + (62 * (I + 1) * c + 19 * (n - (j + 1)) + 1) + 1) ?_ (by rw [Nat.mul_add (62 * (I + 1))]; omega) fun _ h => h
    refine .whileT (by rw [test_lt h.r0 h.r2 (by omega) (by omega), decide_eq_true_eq]; omega) (look he h (b := true) (by simpa using hobj) fun u hu => ?_)
    refine (object_runs hn hcap w ht hk (by omega) hks hu).mono (Nat.le_refl _) ?_
    have over : ∀ v : State, v.r 0 = v.r 2 → StrictResult src cap v.out (v.r 2) →
        isa.Runs ok (.while (.lt 0 2) checkStep) v (62 * (I + 1) * c + 19 * (n - (j + 1)) + 1) (fun u => StrictResult src cap u.out (u.r 2)) := by
      intro v e h
      refine (Isa.Runs.whileF ?_ h).mono (by omega) fun _ h => h
      simp only [test, e, BitVec.lt_irrefl, decide_false]
    rintro v (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, i, h3, h4, h5, h6, h7⟩)
    · refine ih en h1 fun j' hj' => ?_
      by_cases e' : j' = j
      · subst e'; exact ⟨h2, h3⟩
      · exact before j' (by omega)
    · exact over v h1 (.inr (.inl ⟨h2, .inr ⟨t, j, doc, h3, fun j' hj' => (before j' hj').2⟩⟩))
    · refine over v h1 (.inr (.inr ⟨(ent t i).start, by rw [h7, toInt_neg (by omega) (by omega)]; omega, .inr ⟨t, j, i, _, doc, ⟨h3, h4, fun j' hj' => (before j' hj').2⟩, ?_, ent_get h5, rfl⟩⟩))
      intro j' hj'
      by_cases e' : j' = j
      · subst e'; exact h2
      · exact (before j' (by omega)).1

end Core.Strict

namespace Core
open Strict

/-- Steps that are always enough, for an input of `n` bytes. -/
def _root_.VJson.strictSteps (wide : Bool) (n : Nat) : Nat := (62 * (Nat.log2 n + 2) + 19) * n + loopSteps wide n + 13

/-- **The strict parser** answers as `StrictResult` says, in `n log n` steps for every input. -/
theorem parseStrict_runs {wide : Bool} {o₀ : Nat → Byte} {src : List Byte} {cap : Nat} {s : State} (hn : src.length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 31)
    (h : ParsePre o₀ src cap s) (htab : s.tab = strictTable) :
    isa.Runs ok (parseStrict wide) s (strictSteps wide src.length) (fun u => StrictResult src cap u.out (u.r K)) := by
  refine (parse_then hn (by omega) h (q := check) (m := 62 * (Nat.log2 src.length + 2) * src.length + 19 * src.length + 4) ?_
    (fun u i h h' => .inr (.inl ⟨h, .inl ⟨i, h'⟩⟩)) (fun u off h1 h2 h3 => .inr (.inr ⟨off, h1, .inl ⟨h2, h3⟩⟩))).mono (by unfold strictSteps; rw [Nat.add_mul]; omega) fun _ h => h
  intro x u doc hne hfit hlen hrel same
  obtain ⟨S, c, load, _, hc⟩ := doc.load
  have hcost : 62 * (Nat.log2 src.length + 1 + 1) * c ≤ 62 * (Nat.log2 src.length + 2) * src.length := Nat.mul_le_mul_left _ hc
  refine Isa.Runs.mono (n := 3 + (62 * (Nat.log2 src.length + 1 + 1) * c + 19 * (x.tape.length - 0) + 1)) ?_ (by omega) fun _ h => h
  refine .seq (.block ⟨trivial, trivial, trivial, ?_⟩)
  refine checkLoop_runs hn hcap doc hne hfit Nat.lt_log2_self load rfl ⟨⟨hrel.input, same.trans htab, hrel.size⟩, ?_, ?_, ?_, ?_, tapeAt_iff.mp hrel.out⟩ (by omega)
  · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]
  · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact hrel.k
  · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact hrel.k
  · simp +decide only [step, State.set, State.setV, Fin.isValue, Fin.reduceEq, reduceIte]; exact hrel.capacity

end Core
end VJson
