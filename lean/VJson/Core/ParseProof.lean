import VJson.Core.Memory
import VJson.Core.TableProof
import VJson.Core.Rules
import VJson.Outcome

/-! The portable parser follows the automaton step for step. -/

namespace VJson

/-- The first `t.length` entries in memory are `t`. -/
def TapeAt (m : Nat → Byte) (t : List Entry) : Prop :=
  ∀ j e, t[j]? = some e → rd32 m (8 * j) = .ofNat 32 e.start ∧ rd32 m (8 * j + 4) = .ofNat 32 e.stop

theorem TapeAt.push {m t} (h : TapeAt m t) {a b : BitVec 32} {e : Entry}
    (ha : a = .ofNat 32 e.start) (hb : b = .ofNat 32 e.stop) :
    TapeAt (wr32 (wr32 m (8 * t.length) a) (8 * t.length + 4) b) (t ++ [e]) := by
  intro j f hj
  by_cases hlt : j < t.length
  · rw [List.getElem?_append_left hlt] at hj
    rw [rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega)]
    exact h j f hj
  · have : j = t.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    subst this
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    rw [rd32_wr32_ne _ (by omega), rd32_wr32, rd32_wr32]
    exact ⟨ha, hb⟩

theorem TapeAt.setStop {m t} (h : TapeAt m t) {j v : Nat} {a : BitVec 32} (ha : a = .ofNat 32 v) :
    TapeAt (wr32 m (8 * j + 4) a) (setStop t j v) := by
  intro i f hi
  rw [setStop_getElem?] at hi
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Option.map_eq_some_iff] at hi
    obtain ⟨e, he, rfl⟩ := hi
    rw [rd32_wr32_ne _ (by omega), rd32_wr32]
    exact ⟨(h i e he).1, ha⟩
  · rw [ite_eq_right hij] at hi
    rw [rd32_wr32_ne _ (by omega), rd32_wr32_ne _ (by omega)]
    exact h i f hi

/-- `ParseOK` for the portable program's memory. -/
def ParseResult (src : List Byte) (cap : Nat) (m₀ m : Nat → Byte) (r : BitVec 32) : Prop :=
  (0 < r.toInt ∧ ∃ t, Document src t ∧ t.length ≤ cap ∧ r = .ofNat 32 t.length ∧ TapeAt m t ∧
    ∀ i, 8 * t.length ≤ i → m i = m₀ i) ∨
  (r = 0 ∧ ∃ i, NeedsMore src cap i) ∨
  (∃ off : Nat, r.toInt = -((off : Int) + 1) ∧ StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i)

/-- A table that starts with the parser's. -/
def Covers (T : List Byte) : Prop := 3136 ≤ T.length ∧ ∀ i < 3136, T.getD i 0 = parseTable.getD i 0

theorem covers_self : Covers parseTable := ⟨by rw [parseTable_length]; exact Nat.le_refl _, fun _ _ => rfl⟩

namespace Core

structure Rel (o₀ : Nat → Byte) (src : List Byte) (cap : Nat) (x : Cfg) (s : State) : Prop where
  i : s.r I = .ofNat 32 x.pos
  n : s.r N = .ofNat 32 src.length
  k : s.r K = .ofNat 32 x.tape.length
  capacity : s.r CAP = .ofNat 32 cap
  st : s.r ST = .ofNat 32 x.st.enc
  af : s.r AF = .ofNat 32 x.after.enc
  ctx : s.r CTX = .ofNat 32 x.ctx
  input : s.src = src
  tab : Covers s.tab
  size : s.size = 8 * cap
  out : TapeAt s.out x.tape
  /-- past the entries so far, memory is as it was -/
  fresh : ∀ i, 8 * x.tape.length ≤ i → s.out i = o₀ i

variable {o₀ : Nat → Byte} {src : List Byte} {cap : Nat} {x : Cfg} {s : State}

theorem ofNat_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (BitVec.ofNat 32 a < BitVec.ofNat 32 b) = decide (a < b) := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro h; rw [h]

theorem toNat_ofNat {a : Nat} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 32 a - BitVec.ofNat 32 b = .ofNat 32 (a - b) := by
  have : a = (a - b) + b := by omega
  rw [this, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

theorem widen {v : Nat} (h : v < 256) : (BitVec.ofNat 8 v).setWidth 32 = .ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- After the two lookups `A` holds the table's code for the next action. -/
def Looked (o₀ : Nat → Byte) (src : List Byte) (cap : Nat) (x : Cfg) (s : State) : Prop :=
  Rel o₀ src cap x s ∧ s.r A = .ofNat 32 (code x.st x.next)

theorem Act.enc_lt (a : Act) : a.enc < 133 := by
  cases a <;> simp [Act.enc] <;> (rename_i s; have := s.enc_le; omega)

theorem code_lt (s : St) (a : Act) : code s a < 133 := by
  unfold code; split
  · decide
  · exact Act.enc_lt a

theorem code_enc {s : St} {a : Act} (h : ¬ (s = .str ∧ a = .go .str)) : code s a = a.enc := ite_eq_right h

/-- Registers `C` and `A` are scratch. -/
theorem Rel.scratch (h : Rel o₀ src cap x s) {r : Reg → BitVec 32} (hr : ∀ q, q ≠ C → q ≠ A → r q = s.r q) :
    Rel o₀ src cap x { s with r := r } :=
  ⟨(hr I (by decide) (by decide)).trans h.i, (hr N (by decide) (by decide)).trans h.n,
   (hr K (by decide) (by decide)).trans h.k, (hr CAP (by decide) (by decide)).trans h.capacity,
   (hr ST (by decide) (by decide)).trans h.st, (hr AF (by decide) (by decide)).trans h.af,
   (hr CTX (by decide) (by decide)).trans h.ctx, h.input, h.tab, h.size, h.out, h.fresh⟩

theorem run_lookup (hn : src.length < 2 ^ 31) (g : Good src cap x) (h : Rel o₀ src cap x s) (hl : x.st.live = true) :
    isa.Runs ok (.seq classify (.block lookup)) s 7 (Looked o₀ src cap x) := by
  have hp := g.live_pos hl
  obtain ⟨tl, tg⟩ := h.tab
  -- the class of the next byte, or of the end
  have h1 : isa.Runs ok classify s 3 (fun u => ∃ k, k < 64 ∧ u = s.set C (.ofNat 32 k) ∧
      parseTable.getD (64 * x.st.enc + k) 0 = .ofNat 8 (code x.st x.next)) := by
    have ht : isa.test (.lt I N) s = decide (x.pos < src.length) := by
      simp only [test, h.i, h.n]; exact ofNat_lt (by omega) (by omega)
    refine .ite (fun hc => ?_) (fun hc => ?_) (n := 2)
    · rw [ht, decide_eq_true_eq] at hc
      have hr : x.rest = src[x.pos] :: src.drop (x.pos + 1) := by rw [g.rest]; exact List.drop_eq_getElem_cons hc
      refine .block ⟨?_, ?_, ?_⟩
      · simp only [ok, h.i, h.input, toNat_ofNat (show x.pos < 2 ^ 32 by omega)]; exact hc
      · have := (src[x.pos]).isLt
        simp +decide only [ok, step, State.set, h.i, h.input, toNat_ofNat (show x.pos < 2 ^ 32 by omega), ite_true,
          BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
        omega
      · refine ⟨cls src[x.pos], by have := cls_lt src[x.pos]; omega, ?_, ?_⟩
        · have hb : ((src[x.pos]).setWidth 32).toNat = (src[x.pos]).toNat := by
            have := (src[x.pos]).isLt
            rw [BitVec.toNat_setWidth]; omega
          have hv := (tg (src[x.pos]).toNat (by have := (src[x.pos]).isLt; omega)).trans (table_class src[x.pos])
          rw [List.getD_eq_getElem?_getD] at hv
          simp +decide only [step, State.set, h.i, h.input, toNat_ofNat (show x.pos < 2 ^ 32 by omega), ite_true,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hb, hv,
            widen (show cls src[x.pos] < 256 by have := cls_lt src[x.pos]; omega)]
          congr 1
          funext q; split <;> rfl
        · rw [table_delta hl]; simp only [Cfg.next, hr]
    · rw [ht, decide_eq_false_iff_not] at hc
      have hr : x.rest = [] := by rw [g.rest]; exact List.drop_eq_nil_of_le (by omega)
      refine Isa.Runs.mono (Isa.Runs.block (Q := _) ⟨trivial, ?_⟩) (by decide) (fun _ h => h)
      refine ⟨endClass, by decide, rfl, ?_⟩
      rw [table_end hl, code_enc (by rintro ⟨h1, h2⟩; simp only [Cfg.next, hr, h1] at h2; cases h2)]; simp only [Cfg.next, hr]
  refine .seq (h1.mono (Nat.le_refl _) ?_) (m := 4)
  rintro u ⟨k, hk, rfl, ht⟩
  obtain ⟨e1, e2, _⟩ := enc_live hl
  have e3 := code_lt x.st x.next
  have sh : BitVec.ofNat 32 x.st.enc <<< 6 + BitVec.ofNat 32 k = .ofNat 32 (64 * x.st.enc + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  refine .block ?_
  rw [← tg _ (by omega)] at ht
  simp +decide only [lookup, Isa.Block, step, State.set, ok, h.st, true_and, ite_true, reduceIte, Fin.isValue,
    Fin.reduceEq, sh, toNat_ofNat (show 64 * x.st.enc + k < 2 ^ 32 by omega), ht,
    widen (show code x.st x.next < 256 by omega)]
  exact ⟨by omega, h.scratch (r := _) (fun q hc ha => by simp only [hc, ha, ite_false]), rfl⟩

/-! ### One lemma per action -/

/-- The step a branch of `dispatch` has to take. -/
def StepTo (o₀ : Nat → Byte) (src : List Byte) (cap : Nat) (x : Cfg) (p : P) (n : Nat) : Prop :=
  ∀ s, Rel o₀ src cap x s ∧ s.r A = .ofNat 32 x.next.enc → isa.Runs ok p s n (Rel o₀ src cap (x.adv cap))

theorem run_go {t : St} (hn : x.next = .go t) : StepTo o₀ src cap x doGo 2 := by
  rintro s ⟨h, ha⟩
  rw [hn] at ha
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, ha, h.i]
  simp only [Cfg.adv, hn, Cfg.act]
  constructor <;> simp +decide [h.n, h.k, h.capacity, h.af, h.ctx, h.input, h.tab, h.size, BitVec.ofNat_add, Act.enc]
  · exact h.out
  · exact h.fresh

theorem St.enc_inj {a b : St} (h : a.enc = b.enc) : a = b := by
  have : ∀ s : St, (allStates ++ [St.accept, St.reject, St.full]).getD (s.enc - 4) .reject = s := by
    intro s; cases s <;> rfl
  rw [← this a, ← this b, h]

theorem st_test {q : Reg} {a b : St} (h : s.r q = .ofNat 32 a.enc) : isa.test (.eqi q b.enc) s = decide (a = b) := by
  have h1 := a.enc_le; have h2 := b.enc_le
  simp only [test, h]
  rw [ofNat_beq (by omega) (by omega)]
  by_cases e : a = b
  · simp [e]
  · simp only [e, decide_false, decide_eq_false_iff_not]; exact fun h => e (St.enc_inj h)

theorem run_push (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 32) (g : Good src cap x)
    (hl : x.st.live = true) {t : St} (ht : x.next = .push t) : StepTo o₀ src cap x doPush 13 := by
  rintro s ⟨h, ha⟩
  rw [ht] at ha
  have hk := g.len; have hp := g.live_pos hl
  have te := t.enc_le
  have hc : isa.test (.lt K CAP) s = decide (x.tape.length < cap) := by
    simp only [test, h.k, h.capacity]; exact ofNat_lt (by omega) hcap
  have ok1 : BitVec.ofNat 32 (Act.push t).enc - BitVec.ofNat 32 64 = .ofNat 32 t.enc := by
    rw [ofNat_sub (by simp [Act.enc])]; simp [Act.enc]
  by_cases hroom : x.tape.length < cap
  · refine .iteT (by rw [hc]; simpa using hroom) (n := 12) ?_
    refine .seq (n := 6) (m := 6) (.block ?_)
    have a1 := toNat_ofNat (show x.tape.length < 2 ^ 32 by omega)
    simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, ha, h.i,
      h.k, h.ctx, h.size, BitVec.ofNat_eq_ofNat, ok1, a1, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    refine ⟨by omega, by omega, ?_⟩
    have hout := h.out.push (e := ⟨x.pos, x.ctx⟩) rfl rfl
    have hfr : ∀ i, 8 * (x.tape.length + 1) ≤ i → wr32 (wr32 s.out (8 * x.tape.length) (.ofNat 32 x.pos)) (8 * x.tape.length + 4)
        (.ofNat 32 x.ctx) i = o₀ i := fun i hi => by
      rw [wr32_other _ (by omega), wr32_other _ (by omega)]; exact h.fresh i (by omega)
    -- everything except the context and the state to return to
    have hadv : x.adv cap = x.act cap (.push t) := by rw [Cfg.adv, ht]
    rw [hadv]; simp only [Cfg.act, hroom, ite_true]
    have two : BitVec.ofNat 32 x.tape.length + 1#32 + (BitVec.ofNat 32 x.tape.length + 1#32) =
        .ofNat 32 (2 * (x.tape.length + 1)) := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
    refine Isa.Runs.mono (n := 6) ?_ (Nat.le_refl _) (fun _ h => h)
    refine .ite (fun hs => ?_) (fun hs => ?_) (n := 5)
    · rw [st_test (a := t) (by simp +decide only [ite_true, ite_false]), decide_eq_true_eq] at hs
      subst hs
      refine Isa.Runs.mono (Isa.Runs.block (Q := Rel o₀ src cap _) ?_) (by decide) (fun _ h => h)
      simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, two]
      constructor <;> simp +decide [h.n, h.capacity, h.input, h.tab, h.size, BitVec.ofNat_add]
      · exact hout
      · exact hfr
    · rw [st_test (a := t) (by simp +decide only [ite_true, ite_false]), decide_eq_false_iff_not] at hs
      refine .ite (fun hs' => ?_) (fun hs' => ?_) (n := 4)
      · rw [st_test (a := t) (by simp +decide only [ite_true, ite_false]), decide_eq_true_eq] at hs'
        subst hs'
        refine Isa.Runs.mono (Isa.Runs.block (Q := Rel o₀ src cap _) ?_) (by decide) (fun _ h => h)
        simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, two]
        constructor <;> simp +decide [h.n, h.capacity, h.input, h.tab, h.size, BitVec.ofNat_add]
        · exact hout
        · exact hfr
      · rw [st_test (a := t) (by simp +decide only [ite_true, ite_false]), decide_eq_false_iff_not] at hs'
        refine Isa.Runs.mono (Isa.Runs.block (Q := Rel o₀ src cap _) ?_) (Nat.zero_le _) (fun _ h => h)
        simp only [Isa.Block]
        constructor <;> simp +decide [h.n, h.capacity, h.input, h.tab, h.size, h.af, h.ctx, hs, hs', BitVec.ofNat_add]
        · exact hout
        · exact hfr
  · refine .iteF (by rw [hc]; simpa using hroom) ?_
    refine Isa.Runs.mono (Isa.Runs.block (Q := Rel o₀ src cap _) ?_) (by decide : 1 ≤ 12) (fun _ h => h)
    have hadv : x.adv cap = { x with st := .full } := by
      simp only [Cfg.adv, ht, Cfg.act, hroom, ite_false]
    rw [hadv]
    simp +decide only [Isa.Block, step, State.set, ok, true_and]
    constructor <;> simp +decide [h.i, h.n, h.k, h.capacity, h.af, h.ctx, h.input, h.tab, h.size]
    · exact h.out
    · exact h.fresh

theorem set_self (s : State) (q : Reg) : s.set q (s.r q) = s := by
  cases s; simp only [State.set, State.mk.injEq, and_true]
  funext y; split <;> simp_all

theorem set_set (s : State) (q : Reg) (a b : BitVec 32) : (s.set q a).set q b = s.set q b := by
  simp only [State.set, State.mk.injEq, and_true]
  funext y; split <;> rfl

theorem set_same (s : State) (q : Reg) (a : BitVec 32) : (s.set q a).r q = a := by simp [State.set]

theorem run_stop (hn : src.length < 2 ^ 31) (g : Good src cap x) (hl : x.st.live = true)
    (ht : x.next = .stop ∨ x.next = .stopBefore) : StepTo o₀ src cap x doStop 6 := by
  rintro s ⟨h, ha⟩
  have hk := g.len; have hp := g.live_pos hl; have hf := g.fits
  have htok : x.st.token = true := by
    have := allowed_next hl
    rcases ht with ht | ht <;> rw [ht] at this <;> exact this
  have hpos : 0 < x.tape.length := by
    obtain ⟨t, e, h1, _⟩ := g.open_token htok; rw [h1]; simp
  -- the end offset, one further when this byte belongs to the token
  let q := if x.next = .stop then x.pos + 1 else x.pos
  have h1 : isa.Runs ok (.ite (.eqi A 128) (.block [.addi I 1]) (.block [])) s 2
      (fun u => u = s.set I (.ofNat 32 q)) := by
    rcases ht with ht | ht <;> rw [ht] at ha
    · refine .iteT (by simp only [test, ha]; decide) (n := 1) (.block ?_)
      simp +decide only [Isa.Block, step, ok, true_and, h.i, q, ht, ite_true, BitVec.ofNat_add]
    · refine .iteF (by simp only [test, ha]; decide) (n := 1) ?_
      refine Isa.Runs.mono (Isa.Runs.block (Q := _) ?_) (Nat.zero_le _) (fun _ h => h)
      simp only [Isa.Block, q, ht, reduceCtorEq, ite_false, ← h.i, set_self]
  refine .seq (h1.mono (Nat.le_refl _) ?_) (m := 4)
  rintro u rfl
  have a1 : BitVec.ofNat 32 x.tape.length - BitVec.ofNat 32 1 = .ofNat 32 (x.tape.length - 1) := ofNat_sub hpos
  have a2 := toNat_ofNat (show x.tape.length - 1 < 2 ^ 32 by omega)
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, h.k, h.size,
    a1, a2, h.af, Fin.val_one, Nat.mul_one]
  refine ⟨by omega, ?_⟩
  have hout := h.out.setStop (j := x.tape.length - 1) (v := q) rfl
  have hfr : ∀ i, 8 * x.tape.length ≤ i → wr32 s.out (8 * (x.tape.length - 1) + 4) (.ofNat 32 q) i = o₀ i := fun i hi => by
    rw [wr32_other _ (by omega)]; exact h.fresh i hi
  rcases ht with ht | ht
  all_goals
    simp only [Cfg.adv, ht, Cfg.act]
    simp only [q, ht, reduceCtorEq, ite_true, ite_false] at hout hfr ⊢
    constructor <;> simp +decide [h.n, h.k, h.capacity, h.af, h.ctx, h.input, h.tab, h.size, setStop_length]
    · exact hout
    · exact hfr

theorem and_one (n : Nat) : BitVec.ofNat 32 n &&& BitVec.ofNat 32 (2 ^ 1 - 1) = .ofNat 32 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 1 - 1) % 2 ^ 32 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Work out the state to return to from a context word. -/
theorem run_endOf {p : Nat} (hp : p < 2 ^ 32) (hv : s.r CTX = .ofNat 32 p) :
    isa.Runs ok (.ite (.eqi CTX 0) (.block [.li AF St.afterTop.enc])
      (.block [.mov AF CTX, .low AF 1, .addi AF St.afterElement.enc])) s 4
      (fun u => u = s.set AF (.ofNat 32 (endOf p).enc)) := by
  have hz : isa.test (.eqi CTX 0) s = decide (p = 0) := by
    simp only [test, hv]; exact ofNat_beq hp (by decide)
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 3)
  · rw [hz, decide_eq_true_eq] at hc
    refine Isa.Runs.mono (Isa.Runs.block (Q := _) ?_) (by decide : 1 ≤ 3) (fun _ h => h)
    simp only [Isa.Block, step, ok, true_and, hc]; rfl
  · rw [hz, decide_eq_false_iff_not] at hc
    refine .block ?_
    simp only [Isa.Block, step, ok, true_and, hv, set_same, set_set, and_one, ← BitVec.ofNat_add]
    congr 2
    rcases endOf_cases p with ⟨_, h⟩ | ⟨h, _, h'⟩ | ⟨h, _, h'⟩
    · exact absurd h hc
    · rw [h, h']; rfl
    · rw [h, h']; rfl

theorem run_close (hn : src.length < 2 ^ 31) (g : Good src cap x) (hl : x.st.live = true)
    (ht : x.next = .close) : StepTo o₀ src cap x doClose 11 := by
  rintro s ⟨h, ha⟩
  have hk := g.len; have hp := g.live_pos hl; have hf := g.fits
  have hclose : x.st.closes = true := by have := allowed_next hl; rw [ht] at this; exact this
  obtain ⟨e, h1, h2, h3, h4⟩ := g.link hclose
  have hj := (List.getElem?_eq_some_iff.mp h2).1
  have hc : BitVec.ofNat 32 x.ctx >>> 1 - BitVec.ofNat 32 1 = .ofNat 32 (x.ctx / 2 - 1) := by
    have : BitVec.ofNat 32 x.ctx >>> 1 = .ofNat 32 (x.ctx / 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [this]; exact ofNat_sub (by omega)
  have a2 := toNat_ofNat (show x.ctx / 2 - 1 < 2 ^ 32 by omega)
  have a3 := (h.out _ _ h2).2
  have he : (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop = e.stop := by rw [h2]; rfl
  have hout := h.out.setStop (j := x.ctx / 2 - 1) (v := x.tape.length) rfl
  have hfr : ∀ i, 8 * x.tape.length ≤ i → wr32 s.out (8 * (x.ctx / 2 - 1) + 4) (.ofNat 32 x.tape.length) i = o₀ i := fun i hi => by
    rw [wr32_other _ (by omega)]; exact h.fresh i hi
  refine .seq (n := 6) (m := 5) (.block ?_)
  simp +decide only [Isa.Block, step, State.set, ok, true_and, ite_true, Fin.isValue, Fin.reduceEq, reduceIte, h.k, h.i,
    h.size, h.ctx, hc, a2, a3, Fin.val_one, Nat.mul_one]
  refine ⟨by omega, by omega, ?_⟩
  refine .seq ((run_endOf (p := e.stop) (by omega) (by simp +decide only [ite_true, ite_false])).mono (Nat.le_refl _) ?_)
    (m := 1)
  rintro u rfl
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, ok, true_and]
  simp only [Cfg.adv, ht, Cfg.act, he]
  constructor <;> simp +decide [h.n, h.k, h.capacity, h.input, h.tab, setStop_length, BitVec.ofNat_add]
  · exact hout
  · exact hfr

theorem run_colon (ht : x.next = .colon) : StepTo o₀ src cap x doColon 3 := by
  rintro s ⟨h, ha⟩
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, ok, true_and, Cfg.adv, ht, Cfg.act]
  constructor <;> simp +decide [h.i, h.n, h.k, h.capacity, h.ctx, h.input, h.tab, h.size, BitVec.ofNat_add]
  · exact h.out
  · exact h.fresh

theorem run_comma (ht : x.next = .comma) : StepTo o₀ src cap x doComma 3 := by
  rintro s ⟨h, ha⟩
  refine .block ?_
  simp +decide only [Isa.Block, step, State.set, ok, true_and, Cfg.adv, ht, Cfg.act]
  constructor <;> simp +decide [h.i, h.n, h.k, h.capacity, h.ctx, h.input, h.tab, h.size, BitVec.ofNat_add]
  · exact h.out
  · exact h.fresh

theorem run_other (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 32) (g : Good src cap x)
    (hl : x.st.live = true) (h64 : 64 < x.next.enc) : StepTo o₀ src cap x other 14 := by
  rintro s ⟨h, ha⟩
  have lt : ∀ m, m < 2 ^ 32 → isa.test (.lti A m) s = decide (x.next.enc < m) := by
    intro m hm; simp only [test, ha]; exact ofNat_lt (by have := Act.enc_lt x.next; omega) hm
  have eq : ∀ m, m < 2 ^ 32 → isa.test (.eqi A m) s = decide (x.next.enc = m) := by
    intro m hm; simp only [test, ha]; exact ofNat_beq (by have := Act.enc_lt x.next; omega) hm
  have se : ∀ t : St, t.enc ≤ 51 := fun t => t.enc_le.2
  cases hx : x.next with
  | go t => rw [hx] at h64; have := se t; simp only [Act.enc] at h64; omega
  | push t =>
    refine .iteT ?_ (run_push hn hcap g hl hx s ⟨h, ha⟩)
    rw [lt _ (by decide), hx]; have := se t; exact decide_eq_true (show 64 + t.enc < 128 by omega)
  | stop =>
    refine .mono (.iteF ?_ (.iteT ?_ (run_stop hn g hl (.inl hx) s ⟨h, ha⟩))) (by decide) (fun _ h => h)
    all_goals rw [lt _ (by decide), hx]; rfl
  | stopBefore =>
    refine .mono (.iteF ?_ (.iteT ?_ (run_stop hn g hl (.inr hx) s ⟨h, ha⟩))) (by decide) (fun _ h => h)
    all_goals rw [lt _ (by decide), hx]; rfl
  | close =>
    refine .iteF ?_ (.iteF ?_ (.iteT ?_ (run_close hn g hl hx s ⟨h, ha⟩)))
    all_goals first | (rw [lt _ (by decide), hx]; rfl) | (rw [eq _ (by decide), hx]; rfl)
  | colon =>
    refine .mono (.iteF ?_ (.iteF ?_ (.iteF ?_ (.iteT ?_ (run_colon hx s ⟨h, ha⟩))))) (by decide) (fun _ h => h)
    all_goals first | (rw [lt _ (by decide), hx]; rfl) | (rw [eq _ (by decide), hx]; rfl)
  | comma =>
    refine .mono (.iteF ?_ (.iteF ?_ (.iteF ?_ (.iteF ?_ (run_comma hx s ⟨h, ha⟩))))) (by decide) (fun _ h => h)
    all_goals first | (rw [lt _ (by decide), hx]; rfl) | (rw [eq _ (by decide), hx]; rfl)

/-! ### Skipping ordinary characters -/

/-- `k` bytes further on, with nothing else changed. -/
def _root_.VJson.Cfg.skip (x : Cfg) (k : Nat) : Cfg := { x with pos := x.pos + k, rest := x.rest.drop k }

theorem delta_plain : ∀ b, plainByte b = true → delta .str b = .go .str := by decide

/-- The automaton would have gone the same way one byte at a time. -/
theorem reach_skip (g : Good src cap x) (hs : x.st = .str) {k : Nat} (hk : x.pos + k ≤ src.length)
    (hp : ∀ j < k, plainByte (src.getD (x.pos + j) 0) = true) : Reach cap x (x.skip k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    refine (ih (by omega) fun j hj => hp j (by omega)).trans (.one (by simp only [Cfg.skip, hs]; rfl) ?_)
    have hr : x.rest.drop k = src.getD (x.pos + k) 0 :: x.rest.drop (k + 1) := by
      rw [g.rest, List.drop_drop, List.drop_drop, List.drop_eq_getElem_cons (show x.pos + k < src.length by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    have hd := delta_plain _ (hp k (by omega))
    simp only [Cfg.adv, Cfg.next, Cfg.skip, hr, hs, hd, Cfg.act, List.tail_cons]
    rfl

theorem fuel_skip (k : Nat) : (x.skip k).fuel ≤ x.fuel := by
  show (if x.st.live then 2 * (x.rest.drop k).length + (if x.st.isAfter then 1 else 2) else 0) ≤ if x.st.live then 2 * x.rest.length + (if x.st.isAfter then 1 else 2) else 0
  rw [List.length_drop]
  generalize (if x.st.isAfter = true then 1 else 2) = a
  split <;> omega

theorem run_skip (hn : src.length < 2 ^ 31) (g : Good src cap x) (hs : x.st = .str) (h : Rel o₀ src cap x s) :
    isa.Runs ok skip s 24 (fun u => ∃ k, Reach cap x (x.skip k) ∧ Rel o₀ src cap (x.skip k) u) := by
  have hp : x.pos ≤ src.length := g.live_pos (by rw [hs]; rfl)
  have at_ : ∀ k u, (∀ q, q ≠ C → q ≠ I → u.r q = s.r q) → u.r I = .ofNat 32 (x.pos + k) → u.src = s.src → u.tab = s.tab → u.out = s.out → u.size = s.size →
      Rel o₀ src cap (x.skip k) u := fun k u hr hi h1 h2 h3 h4 =>
    ⟨hi, (hr N (by decide) (by decide)).trans h.n, (hr K (by decide) (by decide)).trans h.k, (hr CAP (by decide) (by decide)).trans h.capacity,
      (hr ST (by decide) (by decide)).trans h.st, (hr AF (by decide) (by decide)).trans h.af, (hr CTX (by decide) (by decide)).trans h.ctx, h1.trans h.input, h2 ▸ h.tab,
      h4.trans h.size, h3 ▸ h.out, h3 ▸ h.fresh⟩
  refine .seq (n := 2) (m := 22) (.block ⟨trivial, trivial, ?_⟩)
  show isa.Runs ok _ ((s.set C (s.r N)).set C ((s.set C (s.r N)).r C - (s.set C (s.r N)).r I)) 22 _
  have e1 : (s.set C (s.r N)).r C - (s.set C (s.r N)).r I = .ofNat 32 (src.length - x.pos) := by
    rw [set_same]; show s.r N - s.r I = _; rw [h.n, h.i, ofNat_sub hp]
  rw [set_set, e1]
  refine .ite (n := 21) (fun _ => ?_) (fun hc => ?_)
  · -- fewer than 16 bytes are left
    refine nop ⟨0, .refl, at_ 0 _ (fun q hq _ => by simp only [State.set, hq, ite_false]) h.i rfl rfl rfl rfl⟩
  · simp only [test, set_same] at hc
    rw [ofNat_lt (by omega) (by decide), decide_eq_false_iff_not] at hc
    have hi : (s.r I).toNat = x.pos := by rw [h.i, toNat_ofNat (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, k = run (fun k => plainByte (src.getD (x.pos + k) 0)) 16 := ⟨_, rfl⟩
    have h16 : k ≤ 16 := hk ▸ run_le _ _
    have hr : Reach cap x (x.skip k) := reach_skip g hs (by omega) fun j hj => run_holds (p := fun k => plainByte (src.getD (x.pos + k) 0)) (hk ▸ hj)
    refine .seq (n := 19) (m := 2) (block_run (Nat.le_refl _) (Isa.block_of_run (by simp +decide [Isa.okBlock, List.replicate, ok, step, State.set, hi, h.input]; omega) ?_))
    show isa.Runs ok _ (((s.set C _).set C (.ofNat 32 (run (fun k => plainByte (s.src.getD ((s.r I).toNat + k) 0)) 16)))) 2 _
    rw [set_set, h.input, hi, ← hk]
    refine .ite (n := 1) (fun hc => ?_) (fun _ => ?_)
    · simp only [test, set_same] at hc
      rw [ofNat_beq (by omega) (by decide), decide_eq_true_eq] at hc
      refine .block ⟨trivial, k, hr, at_ k _ (fun q hq hq' => by simp only [step, State.set, hq, hq', ite_false]) ?_ rfl rfl rfl rfl⟩
      simp +decide only [step, State.set, ite_true, ite_false, h.i, ← BitVec.ofNat_add, hc]
    · refine .block ⟨trivial, k, hr, at_ k _ (fun q hq hq' => by simp only [step, State.set, hq, hq', ite_false]) ?_ rfl rfl rfl rfl⟩
      simp +decide only [step, State.set, ite_true, ite_false, h.i, ← BitVec.ofNat_add]

/-- What a turn of the loop does: the next step of the automaton, and perhaps a few more. -/
def Turned (o₀ : Nat → Byte) (src : List Byte) (cap : Nat) (x : Cfg) (u : State) : Prop :=
  ∃ y, Reach cap (x.adv cap) y ∧ y.fuel ≤ (x.adv cap).fuel ∧ Rel o₀ src cap y u

theorem run_first (h : Rel o₀ src cap x s) (hs : x.st = .str) (hx : x.next = .go .str) : isa.Runs ok (.block [.addi I 1]) s 1 (Rel o₀ src cap (x.adv cap)) := by
  refine .block ⟨trivial, ?_⟩
  rw [Cfg.adv, hx]
  simp +decide only [step, State.set, h.i]
  constructor <;> simp +decide [h.n, h.k, h.capacity, h.af, h.ctx, h.input, h.tab, h.size, h.st, hs, Cfg.act, BitVec.ofNat_add]
  · exact h.out
  · exact h.fresh

theorem run_plain {wide : Bool} (hn : src.length < 2 ^ 31) (g : Good src cap x) (h : Rel o₀ src cap x s) (hs : x.st = .str) (hx : x.next = .go .str) :
    isa.Runs ok (doPlain wide) s (if wide then 25 else 1) (Turned o₀ src cap x) := by
  have hl : x.st.live = true := by rw [hs]; rfl
  have ha : x.adv cap = x.act cap (.go .str) := by rw [Cfg.adv, hx]
  have one := run_first h hs hx
  cases wide
  · refine .seq (n := 1) (m := 0) (one.mono (Nat.le_refl _) fun u hu => nop ⟨_, .refl, Nat.le_refl _, hu⟩)
  · refine .seq (n := 1) (m := 24) (one.mono (Nat.le_refl _) fun u hu => ?_)
    refine (run_skip hn (good_adv g hl) (by rw [ha]; rfl) hu).mono (Nat.le_refl _) ?_
    rintro v ⟨k, hr, hv⟩
    exact ⟨_, hr, fuel_skip k, hv⟩

/-- The most that a turn of the loop takes, with the test in front. -/
def turnSteps (wide : Bool) : Nat := if wide then 35 else 24

theorem code_test (h : s.r A = .ofNat 32 (code x.st x.next)) :
    isa.test (.lti A 64) s = decide (code x.st x.next < 64) ∧ isa.test (.eqi A 64) s = decide (code x.st x.next = 64) := by
  have := code_lt x.st x.next
  constructor
  · simp only [test, h]; exact ofNat_lt (by omega) (by decide)
  · simp only [test, h]; exact ofNat_beq (by omega) (by decide)

/-- Which branch of `dispatch` it is. -/
theorem code_cases (s : St) (a : Act) : (code s a = a.enc ∧ a.enc < 64 ∧ ∃ t, a = .go t) ∨ (code s a = 64 ∧ s = .str ∧ a = .go .str) ∨ (code s a = a.enc ∧ 64 < a.enc) := by
  by_cases h : s = .str ∧ a = .go .str
  · exact .inr (.inl ⟨ite_eq_left h, h⟩)
  · rw [code_enc h]
    cases a with
    | go t => have := t.enc_le; exact .inl ⟨rfl, by simp only [Act.enc]; omega, t, rfl⟩
    | push t => have := t.enc_le; exact .inr (.inr ⟨rfl, by simp only [Act.enc]; omega⟩)
    | _ => exact .inr (.inr ⟨rfl, by decide⟩)

theorem run_dispatch {wide : Bool} (hn : src.length < 2 ^ 31) (hcap : cap < 2 ^ 32) (g : Good src cap x)
    (hl : x.st.live = true) (h : Looked o₀ src cap x s) : isa.Runs ok (dispatch wide) s (turnSteps wide - 8) (Turned o₀ src cap x) := by
  obtain ⟨h, ha⟩ := h
  obtain ⟨t1, t2⟩ := code_test ha
  have here : ∀ u, Rel o₀ src cap (x.adv cap) u → Turned o₀ src cap x u := fun u hu => ⟨_, .refl, Nat.le_refl _, hu⟩
  rcases code_cases x.st x.next with ⟨e, h1, t, hx⟩ | ⟨e, hs, hx⟩ | ⟨e, h1⟩
  · refine .mono (.iteT (by rw [t1, e]; exact decide_eq_true h1) (run_go hx s ⟨h, e ▸ ha⟩)) (by unfold turnSteps; split <;> decide) here
  · refine .mono (.iteF (by rw [t1, e]; rfl) (.iteT (by rw [t2, e]; rfl) (run_plain hn g h hs hx))) (by unfold turnSteps; split <;> decide) fun _ h => h
  · refine .mono (.iteF (by rw [t1, e]; exact decide_eq_false (by omega)) (.iteF (by rw [t2, e]; exact decide_eq_false (by omega)) (run_other hn hcap g hl h1 s ⟨h, e ▸ ha⟩)))
      (by unfold turnSteps; split <;> decide) here

/-! ### The whole parser -/

theorem toInt_pos {a : Nat} (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_ofNat (by omega), ite_eq_left (by omega)]

theorem toInt_neg {a : Nat} (h0 : 0 < a) (h : a < 2 ^ 31) : (BitVec.ofNat 32 0 - BitVec.ofNat 32 a).toInt = -a := by
  have : (BitVec.ofNat 32 0 - BitVec.ofNat 32 a).toNat = 2 ^ 32 - a := by
    rw [BitVec.toNat_sub, toNat_ofNat (by omega), toNat_ofNat (by omega)]; omega
  rw [BitVec.toInt_eq_toNat_cond, this, ite_eq_right (by omega)]; omega

/-- What the parser expects of its caller. -/
structure ParsePre (o₀ : Nat → Byte) (src : List Byte) (cap : Nat) (s : State) : Prop where
  input : s.src = src
  tab : Covers s.tab
  size : s.size = 8 * cap
  n : s.r N = .ofNat 32 src.length
  capacity : s.r CAP = .ofNat 32 cap
  out : s.out = o₀

def Inv (o₀ : Nat → Byte) (src : List Byte) (cap k : Nat) (s : State) : Prop :=
  ∃ x, Reach cap (.init src) x ∧ Good src cap x ∧ Rel o₀ src cap x s ∧ x.fuel ≤ k

theorem live_test (h : Rel o₀ src cap x s) : isa.test (.lti ST St.accept.enc) s = x.st.live := by
  have h1 := x.st.enc_le
  simp only [test, h.st]
  rw [show St.accept.enc = 49 from rfl, ofNat_lt (by omega) (by decide)]
  cases hl : x.st.live
  · have := enc_dead hl; simp; omega
  · have := (enc_live hl).2.1; simpa using this

/-- The most that the loop takes on `n` bytes. -/
def loopSteps (wide : Bool) (n : Nat) : Nat := turnSteps wide * (2 * n + 2) + 1

/-- The parser with any program `q` to run once the input is accepted. -/
theorem parse_then {wide : Bool} (hn : src.length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 32) (h : ParsePre o₀ src cap s) {q : P} {m : Nat} {Q : State → Prop}
    (accepted : ∀ (x : Cfg) (u : State), Document src x.tape → 0 < x.tape.length → x.tape.length ≤ cap → x.tape.length ≤ src.length → Rel o₀ src cap x u → u.tab = s.tab → isa.Runs ok q u m Q)
    (short : ∀ (u : State) i, u.r K = 0 → NeedsMore src cap i → Q u)
    (rejected : ∀ (u : State) (off : Nat), (u.r K).toInt = -((off : Int) + 1) → StopsAt src off → (∀ i ≤ off, ¬ NeedsMore src cap i) → Q u) :
    isa.Runs ok (seqs [.block parseInit, parseLoop wide, .ite (.eqi ST St.accept.enc) q <| .ite (.eqi ST St.reject.enc) (.block [.li K 0, .sub K I]) (.block [.li K 0])]) s
      (loopSteps wide src.length + 9 + m) Q := by
  refine Isa.Runs.mono (n := 5 + ((turnSteps wide - 1 + 1) * (2 * src.length + 2) + 1 + (m + 4))) ?_ (by unfold loopSteps turnSteps; split <;> omega) (fun _ h => h)
  -- registers start at the automaton's initial state
  refine .seq (.block ?_)
  have hstart : Inv o₀ src cap (2 * src.length + 2) (Isa.runBlock (M := isa) parseInit s) := by
    refine ⟨.init src, .refl, good_init src cap, ?_, by simp [Cfg.fuel, Cfg.init, St.live, St.isAfter]⟩
    simp only [Isa.runBlock, parseInit, step, State.set]
    constructor <;> simp +decide [h.input, h.tab, h.size, h.n, h.capacity, Cfg.init, TapeAt, h.out]
  refine Isa.block_of_run (by simp [parseInit, Isa.okBlock, ok]) ?_
  -- each turn of the loop is one step of the automaton
  refine .seq ((runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [] true (Isa.Runs.loop (m := turnSteps wide - 1) (Inv o₀ src cap) ?_ hstart) (by cases wide <;> decide)).mono (Nat.le_refl _) ?_)
  · rintro k u ⟨x, hr, g, hrel, hk⟩ ht
    rw [live_test hrel] at ht
    refine Isa.Runs.mono (Q := _) (n := 7 + (turnSteps wide - 8)) ?_ (by unfold turnSteps; split <;> decide) (fun _ h => h)
    have hl := run_lookup (by omega) g hrel ht
    refine Isa.Runs.assoc (n := 7) (m := turnSteps wide - 8) ?_
    refine .seq (hl.mono (Nat.le_refl _) fun v hv => ?_)
    refine (run_dispatch (by omega) hcap g ht hv).mono (Nat.le_refl _) fun w ⟨y, hy, hf, hw⟩ => ?_
    have := fuel_adv g ht
    have hr' := hr.trans ((Reach.one ht rfl).trans hy)
    exact ⟨y.fuel, by omega, y, hr', good_reach (good_init src cap) hr', hw, Nat.le_refl _⟩
  · rintro u ⟨⟨_, ⟨x, hr, g, hrel, _⟩, ht⟩, same⟩
    rw [live_test hrel] at ht
    have hlen := g.len; have hpos := g.pos
    cases hst : x.st <;> rw [hst] at ht <;> first | (cases ht; done) | skip
    · -- accepted
      refine .mono (.iteT ?_ (accepted x u (sound hr hst) ?_ g.fits (sound hr hst).length_le hrel same.tab)) (by omega) (fun _ h => h)
      · rw [st_test (a := x.st) hrel.st, hst]; rfl
      · refine List.length_pos_iff.mpr fun e => ?_
        have hs := sound hr hst
        rw [e] at hs; cases hs with | item _ h _ => cases h
    · -- rejected
      refine .mono (.iteF (n := 3) ?_ (.iteT (n := 2) ?_ (.block ?_))) (by omega) (fun _ h => h)
      · rw [st_test (a := x.st) hrel.st, hst]; rfl
      · rw [st_test (a := x.st) hrel.st, hst]; rfl
      · obtain ⟨off, e, hs, hf⟩ := reject_exact hr hst
        refine ⟨trivial, trivial, rejected _ off ?_ hs hf⟩
        simp +decide only [step, State.set, ite_true, ite_false, hrel.i]
        have hi : (BitVec.ofNat 32 0 - BitVec.ofNat 32 x.pos).toInt = -x.pos := toInt_neg (g.rejected hst) (by omega)
        rw [hi, e]; omega
    · -- the tape was too short
      refine .mono (.iteF (n := 2) ?_ (.iteF (n := 1) ?_ (.block ?_))) (by omega) (fun _ h => h)
      · rw [st_test (a := x.st) hrel.st, hst]; rfl
      · rw [st_test (a := x.st) hrel.st, hst]; rfl
      · obtain ⟨i, hi⟩ := full_exact hr hst
        exact ⟨trivial, short _ i rfl hi⟩

/-- The permissive parser's step count. -/
def _root_.VJson.parseSteps (wide : Bool) (n : Nat) : Nat := loopSteps wide n + 11

theorem parse_runs {wide : Bool} (hn : src.length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 32) (h : ParsePre o₀ src cap s) :
    isa.Runs ok (parse wide) s (parseSteps wide src.length) (fun u => ParseResult src cap o₀ u.out (u.r K)) := by
  refine (parse_then hn hcap h (q := .block []) (m := 0) ?_ (fun u i h h' => .inr (.inl ⟨h, i, h'⟩)) (fun u off h1 h2 h3 => .inr (.inr ⟨off, h1, h2, h3⟩))).mono (by unfold parseSteps; omega) fun _ h => h
  intro x u hs hne hfit hlen hrel _
  refine .block (.inl ⟨?_, x.tape, hs, hfit, hrel.k, hrel.out, hrel.fresh⟩)
  rw [hrel.k, toInt_pos (by omega)]; omega

end Core
end VJson
