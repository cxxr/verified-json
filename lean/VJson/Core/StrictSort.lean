import VJson.Core.StrictText

/-! Merging, sorting and scanning entries in memory. -/

namespace VJson

/-- Tape entry `k` in memory is `e`. -/
def EntryAt (m : Nat → Byte) (k : Nat) (e : Entry) : Prop := rd32 m (8 * k) = .ofNat 32 e.start ∧ rd32 m (8 * k + 4) = .ofNat 32 e.stop

/-- The entries from index `k` on are `l`. -/
def ListAt (m : Nat → Byte) (k : Nat) (l : List Entry) : Prop := ∀ j e, l[j]? = some e → EntryAt m (k + j) e

theorem tapeAt_iff {m : Nat → Byte} {t : List Entry} : TapeAt m t ↔ ListAt m 0 t := by simp only [TapeAt, ListAt, EntryAt, Nat.zero_add]

theorem EntryAt.frame {m m' : Nat → Byte} {k : Nat} {e : Entry} (h : EntryAt m k e) (hm : ∀ x, 8 * k ≤ x → x < 8 * (k + 1) → m' x = m x) :
    EntryAt m' k e :=
  ⟨(rd32_eq fun i hi => hm _ (by omega) (by omega)).trans h.1, (rd32_eq fun i hi => hm _ (by omega) (by omega)).trans h.2⟩

theorem ListAt.frame {m m' : Nat → Byte} {k : Nat} {l : List Entry} (h : ListAt m k l)
    (hm : ∀ x, 8 * k ≤ x → x < 8 * (k + l.length) → m' x = m x) : ListAt m' k l := by
  intro j e hj
  have := (List.getElem?_eq_some_iff.mp hj).1
  exact (h j e hj).frame fun x h1 h2 => hm x (by omega) (by omega)

theorem listAt_nil {m k} : ListAt m k [] := by intro j e h; simp at h

theorem listAt_cons {m : Nat → Byte} {k : Nat} {e : Entry} {l : List Entry} : ListAt m k (e :: l) ↔ EntryAt m k e ∧ ListAt m (k + 1) l := by
  constructor
  · intro h
    refine ⟨h 0 e (by simp), fun j f hj => ?_⟩
    have := h (j + 1) f (by simpa using hj)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this
  · rintro ⟨h1, h2⟩ j f hj
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact h1
    | succ j =>
      have := h2 j f (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem listAt_append {m : Nat → Byte} {k : Nat} {l l' : List Entry} : ListAt m k (l ++ l') ↔ ListAt m k l ∧ ListAt m (k + l.length) l' := by
  induction l generalizing k with
  | nil => simp [listAt_nil]
  | cons e l ih => rw [List.cons_append, listAt_cons, listAt_cons, ih, and_assoc, List.length_cons, show k + 1 + l.length = k + (l.length + 1) by omega]

/-- Memory with the entry `e` stored at index `d`. -/
def put (m : Nat → Byte) (d : Nat) (e : Entry) : Nat → Byte := wr32 (wr32 m (8 * d) (.ofNat 32 e.start)) (8 * d + 4) (.ofNat 32 e.stop)

theorem put_other {m : Nat → Byte} {d x : Nat} (e : Entry) (h : x < 8 * d ∨ 8 * (d + 1) ≤ x) : put m d e x = m x := by
  unfold put; rw [wr32_other _ (by omega), wr32_other _ (by omega)]

theorem put_at (m : Nat → Byte) (d : Nat) (e : Entry) : EntryAt (put m d e) d e := by
  unfold put; exact ⟨by rw [rd32_wr32_ne _ (by omega), rd32_wr32], rd32_wr32 _ _ _⟩

theorem KeyOK.slice {src : List Byte} {e : Entry} (h : KeyOK src e) :
    (∃ r, src.drop (e.start + 1) = VJson.slice src (e.start + 1) (e.stop - 1) ++ r) ∧ (VJson.slice src (e.start + 1) (e.stop - 1)).length = e.len := by
  obtain ⟨h1, h2, _, _⟩ := h
  refine ⟨⟨_, (List.take_append_drop _ _).symm⟩, ?_⟩
  unfold VJson.slice Entry.len
  rw [List.length_take, List.length_drop]; omega

namespace Core.Strict
open Instr Cond

variable {src : List Byte} {s : State} {cap : Nat}

/-- What stays the same throughout: the input, the table and the size of the tape. -/
structure Env (src : List Byte) (cap : Nat) (s : State) : Prop where
  input : s.src = src
  tab : s.tab = strictTable
  size : s.size = 8 * cap

theorem Env.same {R V o} {s u : State} (h : Env src cap s) (k : Same R V o s u) : Env src cap u :=
  ⟨k.src.trans h.input, k.tab.trans h.tab, k.size.trans h.size⟩

theorem compareEntries_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 32) (h : Env src cap s) {ia ib : Nat} {a b : Entry}
    (ha : s.r 6 = .ofNat 32 ia) (hb : s.r 4 = .ofNat 32 ib) (la : EntryAt s.out ia a) (lb : EntryAt s.out ib b) (ia' : ia < cap) (ib' : ib < cap)
    (ka : KeyOK src a) (kb : KeyOK src b) :
    isa.Runs ok compareEntries s (54 * min a.len b.len + 191) (fun u => Verdict (pts src a) (pts src b) u ∧
      u.r 8 = s.r 8 ∧ u.v = s.v ∧ u.out = s.out ∧ Env src cap u) := by
  obtain ⟨⟨ra, ea⟩, na⟩ := ka.slice
  obtain ⟨⟨rb, eb⟩, nb⟩ := kb.slice
  have a1 := toNat_ofNat (show ia < 2 ^ 32 by omega); have b1 := toNat_ofNat (show ib < 2 ^ 32 by omega)
  have ka' := ka; have kb' := kb
  obtain ⟨a2, a3, _⟩ := ka'; obtain ⟨b2, b3, _⟩ := kb'
  have sa : BitVec.ofNat 32 a.stop - BitVec.ofNat 32 1 = .ofNat 32 (a.start + 1 + a.len) := by
    rw [ofNat_sub (by omega)]; congr 1; unfold Entry.len; omega
  have sb : BitVec.ofNat 32 b.stop - BitVec.ofNat 32 1 = .ofNat 32 (b.start + 1 + b.len) := by
    rw [ofNat_sub (by omega)]; congr 1; unfold Entry.len; omega
  have main : isa.Runs ok compareEntries s (8 + (54 * min a.len b.len + 183)) (Verdict (pts src a) (pts src b)) := by
    refine .seq (.block ?_)
    simp +decide only [Isa.Block, step, State.set, ok, h.size, ha, hb, a1, b1, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte,
      Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero, la.1, la.2, lb.1, lb.2, sa, sb, ← BitVec.ofNat_add]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    refine (compare_runs hn (pts_spec ka) (pts_spec kb) ea eb (by rw [na]; unfold Entry.len; omega) (by rw [nb]; unfold Entry.len; omega) ?_).mono
      (by rw [na, nb]; exact Nat.le_refl _) fun _ h => h
    constructor <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, na, nb, h.input, h.tab]
  refine (runs_same [0, 1, 2, 3, 4, 5, 6, 7] [] false main (by decide)).mono (by omega) ?_
  rintro u ⟨hu, k⟩
  exact ⟨hu, k.r 8 (by decide), funext fun i => k.v i (by simp), k.out rfl, h.same k⟩

/-- `u` is `s` after moving entry `e` from index `i`, held in `x`, to index `d`. -/
structure Took (x : Var) (i d : Nat) (e : Entry) (s u : State) : Prop where
  from_ : u.v x = .ofNat 32 (i + 1)
  to : u.v vPD = .ofNat 32 (d + 1)
  out : u.out = put s.out d e
  others : ∀ y, y ≠ x → y ≠ vPD → u.v y = s.v y
  mid : u.r MID = s.r MID
  src : u.src = s.src
  tab : u.tab = s.tab
  size : u.size = s.size

theorem take_runs (hcap : cap < 2 ^ 32) (h : s.size = 8 * cap) {x : Var} (hx : x = vPI ∨ x = vPR) {i d : Nat} {e : Entry}
    (hi : s.v x = .ofNat 32 i) (hd : s.v vPD = .ofNat 32 d) (he : EntryAt s.out i e) (hi' : i < cap) (hd' : d < cap) :
    isa.Runs ok (take x) s 10 (Took x i d e s) := by
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega); have b1 := toNat_ofNat (show d < 2 ^ 32 by omega)
  have hx' : x ≠ vPD := by rcases hx with rfl | rfl <;> decide
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, State.setV, ok, h, hi, hd, a1, b1, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte,
    Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero, he.1, he.2, ← BitVec.ofNat_add]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  constructor <;> try rfl
  · simp only [ite_true]
  · simp only [Ne.symm hx', ite_false, ite_true]
  · intro y h1 h2; simp only [h1, h2, ite_false]
  · exact h.symm

/-- **Which key goes first** is decided as `keyLe` says. -/
theorem choose_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 32) (h : Env src cap s) {ia ib d : Nat} {a b : Entry}
    (ra : s.r 6 = .ofNat 32 ia) (rb : s.r 4 = .ofNat 32 ib)
    (va : s.v vPI = .ofNat 32 ia) (vb : s.v vPR = .ofNat 32 ib) (vd : s.v vPD = .ofNat 32 d) (la : EntryAt s.out ia a) (lb : EntryAt s.out ib b)
    (ia' : ia < cap) (ib' : ib < cap) (id : d < cap) (ka : KeyOK src a) (kb : KeyOK src b) :
    isa.Runs ok choose s (54 * min a.len b.len + 209) (fun u => if keyLe src a b then Took vPI ia d a s u else Took vPR ib d b s u) := by
  have a1 := toNat_ofNat (show ia < 2 ^ 32 by omega); have b1 := toNat_ofNat (show ib < 2 ^ 32 by omega)
  have as : a.start < 2 ^ 31 := by have := ka.1; have := ka.2.1; omega
  have bs : b.start < 2 ^ 31 := by have := kb.1; have := kb.2.1; omega
  refine Isa.Runs.mono (n := (54 * min a.len b.len + 191) + (2 + (5 + 11))) ?_ (by omega) fun _ h => h
  refine .seq ((compareEntries_runs hn hcap h ra rb la lb ia' ib' ka kb).mono (Nat.le_refl _) ?_)
  rintro u ⟨hv, u8, uv, uo, ue⟩
  refine .seq ((differ_runs u).mono (Nat.le_refl _) ?_)
  rintro _ ⟨rfl, ht⟩
  -- now `VB < VA` exactly when `b` goes first
  refine .seq (n := 5) (m := 11) (Isa.Runs.mono (P := fun w : State => decide (w.r VB < w.r VA) = !keyLe src a b ∧ w.r 8 = s.r 8 ∧ w.v = s.v ∧ w.out = s.out ∧ Env src cap w)
    ?_ (Nat.le_refl _) ?_)
  · refine .ite (fun he => ?_) (fun he => ?_) (n := 4) <;> rw [ht] at he
    · have he' := hv.eq.mp (by simpa using he)
      refine .block ?_
      simp +decide only [Isa.Block, step, State.set, ok, ue.size, uv, uo, va, vb, a1, b1, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte,
        Fin.val_zero, Nat.mul_zero, Nat.add_zero, la.1, lb.1]
      refine ⟨by omega, by omega, ?_, u8, ue.input, ue.tab, rfl⟩
      rw [ofNat_lt (by omega) (by omega)]
      simp only [keyLe, he', lexLt_irrefl, beq_self_eq_true, Bool.true_and, Bool.false_or]
      by_cases hle : a.start ≤ b.start
      · simp [hle]
      · simp [hle]; omega
    · have he' : pts src a ≠ pts src b := fun e => absurd (hv.eq.mpr e) (by simpa using he)
      refine nop ⟨?_, by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, u8], uv, uo, ue.input, ue.tab, ue.size⟩
      have : decide (u.r VB < u.r VA) = !keyLe src a b := by
        rw [hv.gt]
        have e1 : (pts src a == pts src b) = false := by simpa using he'
        simp only [keyLe, e1, Bool.false_and, Bool.or_false]
        rcases lexLt_total (pts src a) (pts src b) with h | h | h
        · rw [h]
          cases h' : lexLt (pts src b) (pts src a) with
          | false => rfl
          | true => have := lexLt_trans h h'; rw [lexLt_irrefl] at this; cases this
        · exact absurd h he'
        · rw [h]
          cases h' : lexLt (pts src a) (pts src b) with
          | false => rfl
          | true => have := lexLt_trans h h'; rw [lexLt_irrefl] at this; cases this
      simpa +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte] using this
  · rintro w ⟨hw, w8, wv, wo, we⟩
    refine .ite (fun hc => ?_) (fun hc => ?_) (n := 10)
    · have hk : keyLe src a b = false := by have : decide (w.r VB < w.r VA) = true := hc; rw [hw] at this; simpa using this
      refine (take_runs hcap we.size (.inr rfl) (wv ▸ vb) (wv ▸ vd) (wo ▸ lb) ib' id).mono (Nat.le_refl _) fun x hx => ?_
      rw [hk]
      exact ⟨hx.from_, hx.to, wo ▸ hx.out, fun y h1 h2 => (hx.others y h1 h2).trans (by rw [wv]), hx.mid.trans w8,
        hx.src.trans (we.input.trans h.input.symm), hx.tab.trans (we.tab.trans h.tab.symm), hx.size.trans (we.size.trans h.size.symm)⟩
    · have hk : keyLe src a b = true := by have : decide (w.r VB < w.r VA) = false := hc; rw [hw] at this; simpa using this
      refine (take_runs hcap we.size (.inl rfl) (wv ▸ va) (wv ▸ vd) (wo ▸ la) ia' id).mono (Nat.le_refl _) fun x hx => ?_
      rw [hk]
      exact ⟨hx.from_, hx.to, wo ▸ hx.out, fun y h1 h2 => (hx.others y h1 h2).trans (by rw [wv]), hx.mid.trans w8,
        hx.src.trans (we.input.trans h.input.symm), hx.tab.trans (we.tab.trans h.tab.symm), hx.size.trans (we.size.trans h.size.symm)⟩

/-! ### Merging two runs -/

/-- The left run `l` starts at `pi`, the right run `r` at `pr`, and output goes to `pd`. -/
structure Merging (src : List Byte) (cap w pend pi pr pd : Nat) (l r : List Entry) (s : State) : Prop where
  env : Env src cap s
  vpi : s.v vPI = .ofNat 32 pi
  vpr : s.v vPR = .ofNat 32 pr
  vpd : s.v vPD = .ofNat 32 pd
  vw : s.v vW = .ofNat 32 w
  vpend : s.v vPEND = .ofNat 32 pend
  mid : s.r MID = .ofNat 32 (pi + l.length)
  /-- the right run ends where the program says it does -/
  stop : pr + r.length = min (pi + l.length + w) pend
  left : ListAt s.out pi l
  right : ListAt s.out pr r

theorem mergeHead_runs (h : Merging src cap w pend pi pr pd l r s) (h1 : pi + l.length + w < 2 ^ 32) (h2 : pend < 2 ^ 31) :
    isa.Runs ok mergeHead s 10 (fun u => u.r 0 = .ofNat 32 (pi + pr) ∧ u.r 1 = .ofNat 32 (pi + l.length + (pr + r.length)) ∧ Same [0, 1, 2] [] false s u) := by
  have main : isa.Runs ok mergeHead s (4 + (2 + 4)) (fun u => u.r 0 = .ofNat 32 (pi + pr) ∧ u.r 1 = .ofNat 32 (pi + l.length + (pr + r.length))) := by
    refine .seq (n := 4) (m := 6) (.block ?_)
    simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, h.mid, h.vw, h.vpend, ← BitVec.ofNat_add]
    refine .seq (n := 2) (m := 4) (Isa.Runs.mono (P := fun u : State => u.r 1 = .ofNat 32 (pr + r.length) ∧ u.r MID = .ofNat 32 (pi + l.length) ∧ u.v = s.v)
      ?_ (Nat.le_refl _) ?_)
    · refine .ite (fun hc => ?_) (fun hc => ?_) (n := 1) <;>
        rw [test_lt (x := pend) (y := pi + l.length + w) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) (by omega) h1] at hc
      · simp only [decide_eq_true_eq] at hc
        refine .block ?_
        simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, and_true]
        rw [h.stop]; exact ⟨congrArg _ (by omega), h.mid⟩
      · simp only [decide_eq_false_iff_not] at hc
        refine nop ⟨?_, ?_, rfl⟩ <;> simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
        · rw [h.stop]; congr 1; omega
        · exact h.mid
    · rintro u ⟨u1, u2, u3⟩
      refine .block ?_
      simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, u1, u2, u3, h.vpi, h.vpr, ← BitVec.ofNat_add]
      exact congrArg _ (by omega)
  refine (runs_same [0, 1, 2] [] false main (by decide)).mono (by decide) ?_
  rintro u ⟨⟨a, b⟩, k⟩; exact ⟨a, b, k⟩

/-- An upper bound on the work one key causes in one pass. -/
def cost (l : List Entry) : Nat := (l.map fun e => 54 * e.len + 226).sum

theorem cost_cons (e : Entry) (l : List Entry) : cost (e :: l) = 54 * e.len + 226 + cost l := by simp [cost]
theorem cost_nil : cost [] = 0 := rfl
theorem cost_append (l l' : List Entry) : cost (l ++ l') = cost l + cost l' := by simp [cost]
theorem cost_perm {l l' : List Entry} (h : l.Perm l') : cost l = cost l' := (h.map _).sum_nat

/-- The output does not overlap the runs, and everything is on the tape. -/
structure Room (cap pend pi pr pd n : Nat) : Prop where
  /-- both runs lie between `lo` and `pend` -/
  apart : ∃ lo, lo ≤ pi ∧ lo ≤ pr ∧ (pd + n ≤ lo ∨ pend ≤ pd)
  top : pend ≤ cap
  room : pd + n ≤ cap

theorem Merging.same {w pend pi pr pd : Nat} {l r : List Entry} {R : List Reg} {u : State} (h : Merging src cap w pend pi pr pd l r s)
    (k : Same R [] false s u) (hR : R.contains MID = false) : Merging src cap w pend pi pr pd l r u :=
  ⟨h.env.same k, (k.v _ (by simp)).trans h.vpi, (k.v _ (by simp)).trans h.vpr, (k.v _ (by simp)).trans h.vpd, (k.v _ (by simp)).trans h.vw,
    (k.v _ (by simp)).trans h.vpend, (k.r _ hR).trans h.mid, h.stop, k.out rfl ▸ h.left, k.out rfl ▸ h.right⟩

theorem Merging.tookLeft {w pend pi pr pd : Nat} {a : Entry} {l r : List Entry} {u : State} (h : Merging src cap w pend pi pr pd (a :: l) r s)
    (rm : Room cap pend pi pr pd ((a :: l).length + r.length)) (hm : pi + (a :: l).length ≤ pend) (t : Took vPI pi pd a s u) :
    Merging src cap w pend (pi + 1) pr (pd + 1) l r u := by
  obtain ⟨⟨lo, r1, r2, r3⟩, _, _⟩ := rm
  have hs := h.stop
  simp only [List.length_cons] at r3 hm hs
  refine ⟨⟨t.src.trans h.env.input, t.tab.trans h.env.tab, t.size.trans h.env.size⟩, t.from_, (t.others _ (by decide) (by decide)).trans h.vpr, t.to,
    (t.others _ (by decide) (by decide)).trans h.vw, (t.others _ (by decide) (by decide)).trans h.vpend,
    t.mid.trans (h.mid.trans (by rw [List.length_cons]; congr 1; omega)), by rw [h.stop, List.length_cons]; congr 1; omega, ?_, ?_⟩
  · rw [t.out]; exact (listAt_cons.mp h.left).2.frame fun x h1 h2 => put_other _ (by omega)
  · rw [t.out]; exact h.right.frame fun x h1 h2 => put_other _ (by omega)

theorem Merging.tookRight {w pend pi pr pd : Nat} {b : Entry} {l r : List Entry} {u : State} (h : Merging src cap w pend pi pr pd l (b :: r) s)
    (rm : Room cap pend pi pr pd (l.length + (b :: r).length)) (hm : pi + l.length ≤ pend) (t : Took vPR pr pd b s u) :
    Merging src cap w pend pi (pr + 1) (pd + 1) l r u := by
  obtain ⟨⟨lo, r1, r2, r3⟩, _, _⟩ := rm
  have hs := h.stop
  simp only [List.length_cons] at r3 hs
  refine ⟨⟨t.src.trans h.env.input, t.tab.trans h.env.tab, t.size.trans h.env.size⟩, (t.others _ (by decide) (by decide)).trans h.vpi, t.from_, t.to,
    (t.others _ (by decide) (by decide)).trans h.vw, (t.others _ (by decide) (by decide)).trans h.vpend, t.mid.trans h.mid, by omega, ?_, ?_⟩
  · rw [t.out]; exact h.left.frame fun x h1 h2 => put_other _ (by omega)
  · rw [t.out]; exact (listAt_cons.mp h.right).2.frame fun x h1 h2 => put_other _ (by omega)

theorem mergeStep_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend pi pr pd : Nat} {l r : List Entry}
    (h : Merging src cap w pend pi pr pd l r s) (rm : Room cap pend pi pr pd (l.length + r.length)) (hw : w < 2 ^ 31) (hm : pi + l.length ≤ pend)
    (h1 : s.r 1 = .ofNat 32 (pi + l.length + (pr + r.length)))
    (hl : ∀ e ∈ l, KeyOK src e) (hr : ∀ e ∈ r, KeyOK src e) (hne : 0 < l.length + r.length) :
    ∃ e l' r' pi' pr', l.merge r (keyLe src) = e :: l'.merge r' (keyLe src) ∧ (∀ x ∈ l', x ∈ l) ∧ (∀ x ∈ r', x ∈ r) ∧
      l'.length + r'.length + 1 = l.length + r.length ∧ cost l' + cost r' + (54 * e.len + 226) = cost l + cost r ∧
      pi ≤ pi' ∧ pr ≤ pr' ∧ pi' + l'.length = pi + l.length ∧ pr' + r'.length = pr + r.length ∧
      isa.Runs ok mergeStep s (54 * e.len + 225) (fun u => Merging src cap w pend pi' pr' (pd + 1) l' r' u ∧ u.out = put s.out pd e ∧
        u.r 0 = .ofNat 32 (pi' + pr') ∧ u.r 1 = .ofNat 32 (pi' + l'.length + (pr' + r'.length))) := by
  obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := id rm
  have hstop := h.stop
  -- the ends of the runs
  have head : isa.Runs ok (.block [mov 5 1, sub 5 MID, ldv 6 vPI, ldv 4 vPR]) s 4 (fun u => Merging src cap w pend pi pr pd l r u ∧ u.out = s.out ∧
      u.r 5 = .ofNat 32 (pr + r.length) ∧ u.r 6 = .ofNat 32 pi ∧ u.r 4 = .ofNat 32 pr) := by
    refine (runs_same [4, 5, 6] [] false (Q := fun u => u.r 5 = .ofNat 32 (pr + r.length) ∧ u.r 6 = .ofNat 32 pi ∧ u.r 4 = .ofNat 32 pr) (.block ?_) (by decide)).mono
      (Nat.le_refl _) fun u ⟨hu, k⟩ => ⟨h.same k (by decide), k.out rfl, hu⟩
    simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, h1, h.mid, h.vpi, h.vpr, and_true]
    rw [ofNat_sub (by omega)]; congr 1; omega
  -- what is left after moving the entry `e`
  have finish : ∀ {pick : P} {n : Nat} {e : Entry} {l' r' : List Entry} {pi' pr' : Nat}, pi' + l'.length = pi + l.length → pr' + r'.length = pr + r.length → n ≤ 54 * e.len + 211 →
      (∀ u, Merging src cap w pend pi pr pd l r u → u.r 5 = .ofNat 32 (pr + r.length) → u.r 6 = .ofNat 32 pi → u.r 4 = .ofNat 32 pr →
        isa.Runs ok pick u n (fun v => Merging src cap w pend pi' pr' (pd + 1) l' r' v ∧ v.out = put u.out pd e)) →
      isa.Runs ok (seqs [.block [mov 5 1, sub 5 MID, ldv 6 vPI, ldv 4 vPR], pick, mergeHead]) s (54 * e.len + 225) (fun u =>
        Merging src cap w pend pi' pr' (pd + 1) l' r' u ∧ u.out = put s.out pd e ∧ u.r 0 = .ofNat 32 (pi' + pr') ∧
        u.r 1 = .ofNat 32 (pi' + l'.length + (pr' + r'.length))) := by
    intro pick n e l' r' pi' pr' e1 e2 hn hp
    refine Isa.Runs.mono (n := 4 + (n + 10)) ?_ (by omega) fun _ h => h
    refine .seq (head.mono (Nat.le_refl _) ?_)
    rintro u ⟨u1, u2, u3, u4, u5⟩
    refine .seq ((hp u u1 u3 u4 u5).mono (Nat.le_refl _) ?_)
    rintro v ⟨v1, v2⟩
    refine (mergeHead_runs v1 (by omega) (by omega)).mono (Nat.le_refl _) ?_
    rintro w ⟨w1, w2, k⟩
    exact ⟨v1.same k (by decide), (k.out rfl).trans (v2.trans (by rw [u2])), w1, w2⟩
  have leftTest : ∀ u, Merging src cap w pend pi pr pd l r u → u.r 6 = .ofNat 32 pi → isa.test (.lt 6 MID) u = decide (0 < l.length) := by
    intro u hu h6; rw [test_lt h6 hu.mid (by omega) (by omega)]; simp
  have rightTest : ∀ u : State, u.r 5 = .ofNat 32 (pr + r.length) → u.r 4 = .ofNat 32 pr → isa.test (.lt 4 5) u = decide (0 < r.length) := by
    intro u h5 h4; rw [test_lt h4 h5 (by omega) (by omega)]; simp
  cases l with
  | nil =>
    cases r with
    | nil => simp at hne
    | cons b r =>
      refine ⟨b, [], r, pi, pr + 1, by simp, fun _ h => h, fun x hx => List.mem_cons_of_mem _ hx, by simp, by rw [cost_cons, cost_nil]; omega, Nat.le_refl _, by omega,
        rfl, by simp; omega, finish (n := 11) rfl (by simp; omega) (by omega) ?_⟩
      intro u hu h5 h6 h4
      refine .iteF (by rw [leftTest u hu h6]; rfl) (n := 10) ?_
      simp only [List.length_cons] at m3 m5 hstop
      exact (take_runs (by omega) hu.env.size (.inr rfl) hu.vpr hu.vpd (listAt_cons.mp hu.right).1 (by omega) (by omega)).mono (Nat.le_refl _)
        fun v hv => ⟨hu.tookRight rm hm hv, hv.out⟩
  | cons a l =>
    cases r with
    | nil =>
      refine ⟨a, l, [], pi + 1, pr, by simp, fun x hx => List.mem_cons_of_mem _ hx, fun _ h => h, by simp, by rw [cost_cons, cost_nil]; omega, by omega, Nat.le_refl _,
        by simp; omega, rfl, finish (n := 12) (by simp; omega) rfl (by omega) ?_⟩
      intro u hu h5 h6 h4
      refine .iteT (by rw [leftTest u hu h6]; simp) (n := 11) (.iteF (by rw [rightTest u h5 h4]; rfl) (n := 10) ?_)
      simp only [List.length_cons] at m3 m5 hm
      exact (take_runs (by omega) hu.env.size (.inl rfl) hu.vpi hu.vpd (listAt_cons.mp hu.left).1 (by omega) (by omega)).mono (Nat.le_refl _)
        fun v hv => ⟨hu.tookLeft rm (by simpa using hm) hv, hv.out⟩
    | cons b r =>
      have hm' := hm
      simp only [List.length_cons] at m3 m5 hm' hstop
      have pick : ∀ u, Merging src cap w pend pi pr pd (a :: l) (b :: r) u → u.r 5 = .ofNat 32 (pr + (b :: r).length) → u.r 6 = .ofNat 32 pi → u.r 4 = .ofNat 32 pr →
          isa.Runs ok (.ite (.lt 6 MID) (.ite (.lt 4 5) choose (take vPI)) (take vPR)) u (54 * min a.len b.len + 211)
            (fun v => if keyLe src a b then Took vPI pi pd a u v else Took vPR pr pd b u v) := by
        intro u hu h5 h6 h4
        refine .iteT (by rw [leftTest u hu h6]; simp) (n := 54 * min a.len b.len + 210) (.iteT (by rw [rightTest u h5 h4]; simp) (n := 54 * min a.len b.len + 209) ?_)
        exact choose_runs hn (by omega) hu.env h6 h4 hu.vpi hu.vpr hu.vpd (listAt_cons.mp hu.left).1 (listAt_cons.mp hu.right).1 (by omega) (by omega) (by omega)
          (hl a (by simp)) (hr b (by simp))
      by_cases hk : keyLe src a b = true
      · simp only [hk, ite_true] at pick
        refine ⟨a, l, b :: r, pi + 1, pr, List.cons_merge_cons_pos _ _ _ hk, fun x hx => List.mem_cons_of_mem _ hx, fun _ h => h, by simp; omega,
          by rw [cost_cons a]; omega, by omega, Nat.le_refl _, by simp; omega, rfl, finish (n := 54 * min a.len b.len + 211) (by simp; omega) rfl (by omega) ?_⟩
        intro u hu h5 h6 h4
        exact (pick u hu h5 h6 h4).mono (Nat.le_refl _) fun v hv => ⟨hu.tookLeft rm hm hv, hv.out⟩
      · simp only [hk, ite_false] at pick
        refine ⟨b, a :: l, r, pi, pr + 1, List.cons_merge_cons_neg _ _ _ hk, fun _ h => h, fun x hx => List.mem_cons_of_mem _ hx, by simp; omega,
          by rw [cost_cons b]; omega, Nat.le_refl _, by omega, rfl, by simp; omega, finish (n := 54 * min a.len b.len + 211) rfl (by simp; omega) (by omega) ?_⟩
        intro u hu h5 h6 h4
        exact (pick u hu h5 h6 h4).mono (Nat.le_refl _) fun v hv => ⟨hu.tookRight rm hm hv, hv.out⟩

/-- **Merging two runs** writes `List.merge` of them and nothing else. -/
theorem mergeLoop_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend : Nat} (hw : w < 2 ^ 31) :
    ∀ (n : Nat) {pi pr pd : Nat} {l r : List Entry} {s : State}, n = l.length + r.length →
    Merging src cap w pend pi pr pd l r s → Room cap pend pi pr pd n → pi + l.length ≤ pend →
    s.r 0 = .ofNat 32 (pi + pr) → s.r 1 = .ofNat 32 (pi + l.length + (pr + r.length)) →
    (∀ e ∈ l, KeyOK src e) → (∀ e ∈ r, KeyOK src e) →
    isa.Runs ok (.while (.lt 0 1) mergeStep) s (cost l + cost r + 1) (fun u => ListAt u.out pd (l.merge r (keyLe src)) ∧
      (∀ x, x < 8 * pd ∨ 8 * (pd + n) ≤ x → u.out x = s.out x) ∧ u.v vPR = .ofNat 32 (pr + r.length) ∧ u.v vPD = .ofNat 32 (pd + n)) := by
  intro n
  induction n with
  | zero =>
    intro pi pr pd l r s e h rm hm h0 h1 _ _
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl; subst hr
    obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := rm
    have hs := h.stop
    simp only [List.length_nil, Nat.add_zero] at h1 hm hs ⊢
    refine (Isa.Runs.whileF ?_ ⟨by simpa using listAt_nil, fun _ _ => rfl, h.vpr, h.vpd⟩).mono (by omega) fun _ h => h
    rw [test_lt h0 h1 (by omega) (by omega)]; simp
  | succ n ih =>
    intro pi pr pd l r s e h rm hm h0 h1 hl hr
    obtain ⟨⟨lo, m1, m2, m3⟩, m4, m5⟩ := id rm
    have hs := h.stop
    obtain ⟨a, l', r', pi', pr', e1, el, er, e2, e3, e4, e5, e6, e7, run⟩ := mergeStep_runs hn hcap h (e ▸ rm) hw hm h1 hl hr (by omega)
    refine Isa.Runs.mono (n := (54 * a.len + 225) + (cost l' + cost r' + 1) + 1) ?_ (by omega) fun _ h => h
    refine .whileT (by rw [test_lt h0 h1 (by omega) (by omega), decide_eq_true_eq]; omega) (run.mono (Nat.le_refl _) ?_)
    rintro u ⟨u1, u2, u3, u4⟩
    refine (ih (by omega) u1 ⟨⟨lo, by omega, by omega, by omega⟩, m4, by omega⟩ (by omega) u3 u4 (fun x hx => hl x (el x hx)) (fun x hx => hr x (er x hx))).mono
      (Nat.le_refl _) ?_
    rintro v ⟨v1, v2, v3, v4⟩
    refine ⟨?_, fun x hx => ?_, by rw [v3, e7], by rw [v4]; congr 1; omega⟩
    · rw [e1, listAt_cons]
      refine ⟨(put_at s.out pd a).frame fun x h1 h2 => ?_, v1⟩
      rw [v2 x (by omega), u2]
    · rw [v2 x (by omega), u2, put_other _ (by omega)]

/-! ### A pass over the whole buffer, and the sort -/

theorem Env.set (h : Env src cap s) (q : Reg) (v : BitVec 32) : Env src cap (s.set q v) := ⟨h.input, h.tab, h.size⟩

theorem clamp_core {x w e : Nat} (h0 : s.r 0 = .ofNat 32 x) (h1 : s.r 1 = .ofNat 32 e) (hw : s.v vW = .ofNat 32 w) (hx : x + w < 2 ^ 32) (he : e < 2 ^ 32) :
    isa.Runs ok (.seq (.block [ldv 2 vW, add 0 2]) (.ite (.lt 1 0) (.block [mov 0 1]) (.block []))) s (2 + 2) (fun u => u.r 0 = .ofNat 32 (min (x + w) e)) := by
  refine .seq (.block ?_)
  simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, h0, hw, ← BitVec.ofNat_add]
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 1) <;>
    rw [test_lt (x := e) (y := x + w) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, h1]) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) he hx] at hc
  · simp only [decide_eq_true_eq] at hc
    refine .block ?_
    simp +decide only [Isa.Block, step, State.set, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, h1]
    congr 1; omega
  · simp only [decide_eq_false_iff_not] at hc
    refine nop ?_
    simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
    congr 1; omega

/-- `r0 := min(r0 + W, r1)`. -/
theorem clamp_runs {x w e : Nat} (h0 : s.r 0 = .ofNat 32 x) (h1 : s.r 1 = .ofNat 32 e) (hw : s.v vW = .ofNat 32 w) (hx : x + w < 2 ^ 32) (he : e < 2 ^ 32)
    {q : P} {n : Nat} {Q : State → Prop} (hq : ∀ u, u.r 0 = .ofNat 32 (min (x + w) e) → Same [0, 2] [] false s u → isa.Runs ok q u n Q) :
    isa.Runs ok (.seq (.block [ldv 2 vW, add 0 2]) (.seq (.ite (.lt 1 0) (.block [mov 0 1]) (.block [])) q)) s (2 + (2 + n)) Q := by
  have main := clamp_core h0 h1 hw hx he
  have := (runs_same [0, 2] [] false main (by decide)).mono (Nat.le_refl _) (Q := fun u => isa.Runs ok q u n Q) fun u ⟨a, b⟩ => hq u a b
  have := Isa.Runs.assoc (.seq this)
  rw [show 2 + 2 + n = 2 + (2 + n) by omega] at this; exact this

/-- **One pass** merges neighbouring runs of `w` keys into the other buffer. -/
theorem passLoop_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {w pend : Nat} (hw0 : 0 < w) (hw : w < 2 ^ 31) (htop : pend ≤ cap) :
    ∀ (n : Nat) {pi pd : Nat} {l : List Entry} {s : State}, l.length = n → Env src cap s → pi + n = pend →
    (∃ lo, lo ≤ pi ∧ (pd + n ≤ lo ∨ pend ≤ pd)) → pd + n ≤ cap → s.r 0 = .ofNat 32 pi → s.r 1 = .ofNat 32 pend →
    s.v vPI = .ofNat 32 pi → s.v vPD = .ofNat 32 pd → s.v vW = .ofNat 32 w → s.v vPEND = .ofNat 32 pend → ListAt s.out pi l → (∀ e ∈ l, KeyOK src e) →
    isa.Runs ok passLoop s (cost l + 21 * n + 1) (fun u => ListAt u.out pd (pass (keyLe src) w l) ∧
      (∀ x, x < 8 * pd ∨ 8 * (pd + n) ≤ x → u.out x = s.out x) ∧ u.v vPD = .ofNat 32 (pd + n)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pi pd l s hl env e1 ⟨lo, r1, r2⟩ r3 h0 h1 vpi vpd vw vpend la hk
    have ht : isa.test (.lt 0 1) s = decide (pi < pend) := test_lt h0 h1 (by omega) (by omega)
    by_cases hz : n = 0
    · subst hz
      have : l = [] := List.length_eq_zero_iff.mp hl
      subst this
      refine (Isa.Runs.whileF (by rw [ht, decide_eq_false_iff_not]; omega) ⟨by rw [pass_nil]; exact listAt_nil, fun _ _ => rfl, vpd⟩).mono (by omega) fun _ h => h
    · -- the two runs at the front, and what follows them
      have hsplit : l = l.take w ++ ((l.drop w).take w ++ l.drop (2 * w)) := by
        rw [show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have hlen := congrArg List.length hsplit
      simp only [List.length_append] at hlen
      have l1 : (l.take w).length = min w n := by rw [List.length_take, hl]
      have l2 : ((l.drop w).take w).length = min w (n - w) := by rw [List.length_take, List.length_drop, hl]
      have l3 : (l.drop (2 * w)).length = n - 2 * w := by rw [List.length_drop, hl]
      have hc := congrArg cost hsplit
      rw [cost_append, cost_append] at hc
      obtain ⟨a, ha⟩ : ∃ a, a = l.take w := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (l.drop w).take w := ⟨_, rfl⟩
      obtain ⟨c, hc'⟩ : ∃ c, c = l.drop (2 * w) := ⟨_, rfl⟩
      rw [← ha, ← hb, ← hc'] at hsplit hc
      rw [← ha] at l1; rw [← hb] at l2; rw [← hc'] at l3
      have hkab : (∀ e ∈ a, KeyOK src e) ∧ (∀ e ∈ b, KeyOK src e) ∧ ∀ e ∈ c, KeyOK src e := by
        rw [hsplit] at hk
        exact ⟨fun e he => hk e (by simp [he]), fun e he => hk e (by simp [he]), fun e he => hk e (by simp [he])⟩
      rw [hsplit] at la
      obtain ⟨la, lbc⟩ := listAt_append.mp la
      obtain ⟨lb, lc⟩ := listAt_append.mp lbc
      refine Isa.Runs.mono (n := (2 + (2 + (2 + ((10 + (cost a + cost b + 1)) + 3)))) + (cost c + 21 * (n - 2 * w) + 1) + 1) ?_ (by omega) fun _ h => h
      refine .whileT (by rw [ht, decide_eq_true_eq]; omega) (clamp_runs h0 h1 vw (by omega) (by omega) fun u hu k => ?_)
      -- the runs are in place
      refine .seq (.block ?_)
      simp only [Isa.Block, step, ok, true_and, set_same]
      have hm : Merging src cap w pend pi (pi + a.length) pd a b ((u.set MID (u.r 0)).setV vPR ((u.set MID (u.r 0)).r 0)) := by
        have hmin : min (pi + w) pend = pi + a.length := by omega
        rw [hmin] at hu
        have ov : ∀ i, u.v i = s.v i := fun i => k.v i (by simp)
        refine ⟨⟨k.src.trans env.input, k.tab.trans env.tab, k.size.trans env.size⟩, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpi]
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu]
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpd]
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vw]
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, ov, vpend]
        · simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, hu]
        · show ListAt u.out _ _; rw [k.out rfl]; exact la
        · show ListAt u.out _ _; rw [k.out rfl]; exact lb
      have hout : ((u.set MID (u.r 0)).setV vPR ((u.set MID (u.r 0)).r 0)).out = s.out := k.out rfl
      generalize (u.set MID (u.r 0)).setV vPR ((u.set MID (u.r 0)).r 0) = u' at hm hout ⊢
      have merged : isa.Runs ok mergeRuns u' (10 + (cost a + cost b + 1)) (fun v => ListAt v.out pd (a.merge b (keyLe src)) ∧
          (∀ x, x < 8 * pd ∨ 8 * (pd + (a.length + b.length)) ≤ x → v.out x = u'.out x) ∧ v.v vPR = .ofNat 32 (pi + a.length + b.length) ∧
          v.v vPD = .ofNat 32 (pd + (a.length + b.length))) := by
        refine .seq ((mergeHead_runs hm (by omega) (by omega)).mono (Nat.le_refl _) ?_)
        rintro v ⟨v0, v1, kv⟩
        refine (mergeLoop_runs hn hcap hw _ rfl (hm.same kv (by decide)) ⟨⟨lo, by omega, by omega, by omega⟩, htop, by omega⟩ (by omega) v0 v1 hkab.1 hkab.2.1).mono
          (Nat.le_refl _) ?_
        rw [← kv.out rfl]; exact fun _ h => h
      refine .seq ((runs_same [0, 1, 2, 3, 4, 5, 6, 7] [vPI, vPR, vPD] true merged (by decide)).mono (Nat.le_refl _) ?_)
      rintro v ⟨⟨v1, v2, v3, v4⟩, kv⟩
      refine .block ?_
      simp only [Isa.Block, step, ok, true_and]
      -- on to the next pair of runs
      have hnext := ih (n - 2 * w) (by omega) (pi := pi + a.length + b.length) (pd := pd + (a.length + b.length)) (l := c)
        (s := ((v.set 0 (v.v vPR)).setV vPI ((v.set 0 (v.v vPR)).r 0)).set 1 (((v.set 0 (v.v vPR)).setV vPI ((v.set 0 (v.v vPR)).r 0)).v vPEND))
        l3 ⟨(hm.env.same kv).input, (hm.env.same kv).tab, (hm.env.same kv).size⟩ (by omega) ⟨lo, by omega, by omega⟩ (by omega)
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v3])
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vPEND (by decide), hm.vpend])
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v3])
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v4])
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vW (by decide), hm.vw])
        (by simp +decide only [State.setV, State.set, Fin.isValue, Fin.reduceEq, reduceIte, kv.v vPEND (by decide), hm.vpend])
        (by
          show ListAt v.out _ _
          exact lc.frame fun x h1 h2 => by rw [v2 x (by omega), hout])
        hkab.2.2
      refine hnext.mono (Nat.le_refl _) ?_
      rintro x ⟨x1, x2, x3⟩
      have x2' : ∀ y, y < 8 * (pd + (a.length + b.length)) ∨ 8 * (pd + (a.length + b.length) + (n - 2 * w)) ≤ y → x.out y = v.out y := x2
      refine ⟨?_, fun y hy => ?_, by rw [x3]; congr 1; omega⟩
      · rw [pass_eq _ hw0, ← ha, ← hb, ← hc', listAt_append, List.length_merge]
        exact ⟨v1.frame fun y h1 h2 => x2' y (by rw [List.length_merge] at h2; omega), x1⟩
      · rw [x2' y (by omega), v2 y (by omega), hout]

/-- `m` keys from index `p` on, a free buffer at `q`, and runs of length `w`. The two buffers start at `k` and `k + m`. -/
structure Sorting (src : List Byte) (cap k m w p q : Nat) (l : List Entry) (s : State) : Prop where
  env : Env src cap s
  vk : s.v vK = .ofNat 32 k
  vw : s.v vW = .ofNat 32 w
  vpi : s.v vPI = .ofNat 32 p
  vpend : s.v vPEND = .ofNat 32 (p + m)
  vpd : s.v vPD = .ofNat 32 q
  len : l.length = m
  at_ : ListAt s.out p l
  place : p = k ∧ q = k + m ∨ p = k + m ∧ q = k

/-- The buffers trade places and `W` doubles. -/
theorem swap_runs {k m w p q : Nat} {l : List Entry} {u : State} (env : Env src cap u) (uk : u.v vK = .ofNat 32 k) (uw : u.v vW = .ofNat 32 w)
    (ue : u.v vPEND = .ofNat 32 (p + m)) (u3 : u.v vPD = .ofNat 32 (q + m)) (hp : p = k ∧ q = k + m ∨ p = k + m ∧ q = k) (hm : 0 < m) (htop : k + 2 * m < 2 ^ 31)
    (hlen : l.length = m) (u1 : ListAt u.out q l) :
    isa.Runs ok swap u 13 (fun v => Sorting src cap k m (2 * w) q p l v ∧ v.r 0 = .ofNat 32 (2 * w) ∧ v.r 1 = .ofNat 32 m ∧ v.out = u.out) := by
  have two : w + w = 2 * w := by omega
  have dif : BitVec.ofNat 32 (q + m) - BitVec.ofNat 32 q = .ofNat 32 m := by rw [ofNat_sub (by omega)]; congr 1; omega
  refine .seq (n := 4) (m := 9) (.block ?_)
  simp +decide only [Isa.Block, step, State.set, State.setV, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, ue, u3, uk]
  refine .seq (n := 3) (m := 6) (Isa.Runs.mono (P := fun v : State => v.v vPI = .ofNat 32 q ∧ v.v vPD = .ofNat 32 p ∧ v.v vPEND = .ofNat 32 (q + m) ∧ v.v vK = .ofNat 32 k ∧
    v.v vW = .ofNat 32 w ∧ v.out = u.out ∧ Env src cap v) ?_ (Nat.le_refl _) ?_)
  · refine .ite (fun hc => ?_) (fun hc => ?_) (n := 2) <;>
      rw [test_lt (x := q + m) (y := p + m) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) (by simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]) (by omega) (by omega)] at hc
    · simp only [decide_eq_true_eq] at hc
      refine block_run (by decide) ?_
      simp +decide only [Isa.Block, step, State.set, State.setV, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, u3, uk, uw, and_true]
      exact ⟨congrArg _ (by omega), congrArg _ (by omega), env.input, env.tab, env.size⟩
    · simp only [decide_eq_false_iff_not] at hc
      refine .block ?_
      simp +decide only [Isa.Block, step, State.set, State.setV, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, uk, uw]
      exact ⟨congrArg _ (by omega), congrArg _ (by omega), env.input, env.tab, env.size⟩
  · rintro v ⟨v1, v2, v3, v4, v5, v6, v7⟩
    refine .block ?_
    simp +decide only [Isa.Block, step, State.set, State.setV, ok, true_and, Fin.isValue, Fin.reduceEq, reduceIte, v1, v3, v5, ← BitVec.ofNat_add, two, dif, v6, and_true]
    refine ⟨⟨v7.input, v7.tab, v7.size⟩, ?_, ?_, ?_, ?_, ?_, hlen, ?_, by omega⟩
    · simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, v4]
    · simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte]
    · simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, v1]
    · simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, v3]
    · simp +decide only [Fin.isValue, Fin.reduceEq, reduceIte, v2]
    · exact u1

/-- **The sort** leaves the keys in order, in one of the two buffers. -/
theorem sort_runs (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 31) {k m : Nat} (htop : k + 2 * m ≤ cap) :
    ∀ (i : Nat) {w p q : Nat} {l : List Entry} {s : State}, m < w * 2 ^ i → 0 < w → w < 2 ^ 31 → Sorting src cap k m w p q l s → Sorted (keyLe src) w l →
    s.r 0 = .ofNat 32 w → s.r 1 = .ofNat 32 m → (∀ e ∈ l, KeyOK src e) →
    isa.Runs ok sort s (i * (cost l + 21 * m + 17) + 1) (fun u => ∃ l' w' p' q', Sorting src cap k m w' p' q' l' u ∧ l'.Perm l ∧
      l'.Pairwise (fun a b => keyLe src a b = true) ∧ ∀ x, x < 8 * k ∨ 8 * (k + 2 * m) ≤ x → u.out x = s.out x) := by
  intro i
  induction i with
  | zero =>
    intro w p q l s hi h0 hw h hs r0 r1 hk
    refine (Isa.Runs.whileF ?_ ⟨l, w, p, q, h, .refl _, sorted_all _ hs (by have := h.len; omega), fun _ _ => rfl⟩).mono (by omega) fun _ h => h
    rw [test_lt r0 r1 (by omega) (by omega), decide_eq_false_iff_not]; omega
  | succ i ih =>
    intro w p q l s hi h0 hw h hs r0 r1 hk
    have ht : isa.test (.lt 0 1) s = decide (w < m) := test_lt r0 r1 (by omega) (by omega)
    by_cases hwm : ¬ w < m
    · refine (Isa.Runs.whileF (by rw [ht]; simpa using hwm) ⟨l, w, p, q, h, .refl _, sorted_all _ hs (by have := h.len; omega), fun _ _ => rfl⟩).mono (by omega) fun _ h => h
    rw [Classical.not_not] at hwm
    have hp := h.place
    have perm := pass_perm (keyLe src) h0 l
    refine Isa.Runs.mono (n := (2 + ((cost l + 21 * m + 1) + 13)) + (i * (cost l + 21 * m + 17) + 1) + 1) ?_
      (by rw [Nat.add_mul i 1]; omega) fun _ h => h
    refine .whileT (by rw [ht]; simpa using hwm) (.seq (.block ?_))
    simp only [Isa.Block, step, ok, true_and]
    have passed := passLoop_runs hn hcap h0 hw (pend := p + m) (by omega) m (pi := p) (pd := q) (s := (s.set 0 (s.v vPI)).set 1 ((s.set 0 (s.v vPI)).v vPEND)) h.len
      ((h.env.set _ _).set _ _) rfl
      (by rcases hp with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨p, Nat.le_refl _, .inr (by omega)⟩
          · exact ⟨p, Nat.le_refl _, .inl (by omega)⟩) (by omega)
      (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, h.vpi]) (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, h.vpend])
      h.vpi h.vpd h.vw h.vpend h.at_ hk
    refine .seq ((runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [vPI, vPR, vPD] true passed (by decide)).mono (Nat.le_refl _) ?_)
    rintro u ⟨⟨u1, u2, u3⟩, ku⟩
    have u2' : ∀ x, x < 8 * q ∨ 8 * (q + m) ≤ x → u.out x = s.out x := u2
    have env : Env src cap u := ((h.env.set _ _).set _ _).same ku
    have uk : u.v vK = .ofNat 32 k := (ku.v _ (by decide)).trans h.vk
    have uw : u.v vW = .ofNat 32 w := (ku.v _ (by decide)).trans h.vw
    have ue : u.v vPEND = .ofNat 32 (p + m) := (ku.v _ (by decide)).trans h.vpend
    -- the buffers trade places
    have swapped := swap_runs env uk uw ue u3 hp (by omega) (by omega) (perm.length_eq.trans h.len) u1
    refine swapped.mono (Nat.le_refl _) ?_
    rintro v ⟨v1, v2, v3, v4⟩
    have hc := cost_perm perm
    refine (ih (by rw [Nat.pow_succ] at hi; rw [Nat.mul_comm 2 w, Nat.mul_assoc, Nat.mul_comm 2]; exact hi) (by omega) (by omega) v1
      (pass_sorted (keyLe src) (keyLe_trans src) (keyLe_total src) h0 hs) v2 v3 (fun e he => hk e (perm.mem_iff.mp he))).mono (by rw [hc]; exact Nat.le_refl _) ?_
    rintro x ⟨l', w', p', q', x1, x2, x3, x4⟩
    exact ⟨l', w', p', q', x1, x2.trans perm, x3, fun y hy => by rw [x4 y hy, v4, u2' y (by omega)]⟩

end Core.Strict
end VJson
