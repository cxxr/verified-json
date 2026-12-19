import VJson.Core.StrictCode
import VJson.Core.UnescapeProof
import VJson.Core.Rules
import VJson.Dup

/-! Reading a character and comparing two keys. -/

namespace VJson

theorem strictTable_length : strictTable.length = 3648 := by
  unfold strictTable; rw [List.length_append, parseTable_length, unescapeTable_length]

theorem strictTable_parse {i : Nat} (h : i < 3136) : strictTable.getD i 0 = parseTable.getD i 0 := by
  unfold strictTable
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [parseTable_length]; exact h)]

theorem covers_strict : Covers strictTable := ⟨by rw [strictTable_length]; decide, fun _ h => strictTable_parse h⟩

theorem strictTable_unescape (i : Nat) : strictTable.getD (i + 3136) 0 = unescapeTable.getD i 0 := by
  unfold strictTable
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [parseTable_length]; omega),
    parseTable_length, Nat.add_sub_cancel]

theorem strict_escape (b : Byte) : strictTable.getD (b.toNat + 3136) 0 = escapeByte b := by
  rw [strictTable_unescape, table_escape]

theorem strict_hex (b : Byte) : strictTable.getD (b.toNat + 3392) 0 = .ofNat 8 (hexNat b) := by
  rw [show b.toNat + 3392 = (b.toNat + 256) + 3136 by omega, strictTable_unescape, table_hex]

namespace Core.Strict
open Instr Cond

/-- The registers of a reader are not the scratch registers. -/
structure Apart (p v e : Reg) : Prop where
  pv : p ≠ v
  pC : p ≠ C
  pT : p ≠ T
  vC : v ≠ C
  vT : v ≠ T
  ep : e ≠ p
  ev : e ≠ v
  eC : e ≠ C
  eT : e ≠ T

theorem apartA : Apart PA VA EA := by constructor <;> decide
theorem apartB : Apart PB VB EB := by constructor <;> decide

structure Rd (src : List Byte) (p e : Reg) (lim i : Nat) (s : State) : Prop where
  pos : s.r p = .ofNat 32 i
  lim : s.r e = .ofNat 32 lim
  input : s.src = src
  tab : s.tab = strictTable

variable {src : List Byte} {p v e : Reg} {lim i x : Nat} {s : State}

theorem low_mod (x k : Nat) (hk : k < 32) : BitVec.ofNat 32 x &&& BitVec.ofNat 32 (2 ^ k - 1) = .ofNat 32 (x % 2 ^ k) := by
  have h2 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h3) h2)]

theorem shl_add {x y k : Nat} : BitVec.ofNat 32 x <<< k + BitVec.ofNat 32 y = .ofNat 32 (2 ^ k * x + y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm (2 ^ k) x]
  rw [Nat.mod_mul_mod, ← Nat.add_mod]

theorem block_digit (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) (hi : i < src.length)
    (hv : s.r v = .ofNat 32 x) :
    Isa.Block (M := isa) ok (digit p v) s (fun u => Rd src p e lim (i + 1) u ∧ u.r v = .ofNat 32 (16 * x + hexNat (src.getD i 0)) ∧ u.r T = s.r T) := by
  have hl := strictTable_length
  have hb := (src.getD i 0).isLt
  have hh := hexVal_lt (src.getD i 0)
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega)
  have a2 := toNat_ofNat (show (src.getD i 0).toNat + 3392 < 2 ^ 32 by omega)
  have e2 := shl_add (x := x) (y := hexNat (src.getD i 0)) (k := 4)
  have tc : T ≠ C := by decide
  simp only [digit, Isa.Block, step, State.set, ok, h.pos, h.input, h.tab, a1, byte_ofNat (src.getD i 0), a.pC, a.pv, a.vC, Ne.symm a.pv,
    Ne.symm a.vC, Ne.symm a.pC, Ne.symm a.pT, Ne.symm a.vT, tc, true_and, ite_true, ite_false, ← BitVec.ofNat_add, digits, a2, strict_hex, hl, hv,
    widen (show hexNat (src.getD i 0) < 256 by omega), e2]
  exact ⟨hi, by omega, ⟨by simp only [ite_true], by simp only [a.ep, a.ev, a.eC, ite_false, h.lim], rfl, rfl⟩, trivial⟩

theorem block_quad (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) (hi : i + 4 ≤ src.length) :
    Isa.Block (M := isa) ok (quad p v) s (fun u => Rd src p e lim (i + 4) u ∧
      u.r v = .ofNat 32 (VJson.quad (src.getD i 0) (src.getD (i + 1) 0) (src.getD (i + 2) 0) (src.getD (i + 3) 0)) ∧ u.r T = s.r T) := by
  have h0 := hexVal_lt (src.getD i 0)
  have h1 := hexVal_lt (src.getD (i + 1) 0)
  have h2 := hexVal_lt (src.getD (i + 2) 0)
  refine ⟨trivial, Isa.Block.append (Isa.Block.append (Isa.Block.append ?_))⟩
  have start : Rd src p e lim i (step (.li v 0) s) := ⟨by simp only [step, State.set, a.pv, ite_false, h.pos], by simp only [step, State.set, a.ev, ite_false, h.lim], h.input, h.tab⟩
  refine (block_digit a (x := 0) hn start (by omega) (set_same _ _ _)).mono ?_
  rintro u ⟨u1, u2, u3⟩
  refine (block_digit a hn u1 (by omega) u2).mono ?_
  rintro v ⟨v1, v2, v3⟩
  refine (block_digit a hn v1 (by omega) v2).mono ?_
  rintro w ⟨w1, w2, w3⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at w1 w2
  refine (block_digit a hn w1 (by omega) w2).mono ?_
  rintro x ⟨x1, x2, x3⟩
  refine ⟨x1, by rw [x2]; congr 1; unfold VJson.quad; omega, ?_⟩
  rw [x3, w3, v3, u3]; simp only [step, State.set, Ne.symm a.vT, ite_false]

theorem block_tail (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) (hi : i < src.length)
    (hv : s.r v = .ofNat 32 x) :
    Isa.Block (M := isa) ok (tail p v) s (fun u => Rd src p e lim (i + 1) u ∧ u.r v = .ofNat 32 (64 * x + (src.getD i 0).toNat % 64)) := by
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega)
  have e2 := shl_add (x := x) (y := (src.getD i 0).toNat % 2 ^ 6) (k := 6)
  simp only [tail, Isa.Block, step, State.set, ok, h.pos, h.input, h.tab, a1, byte_ofNat (src.getD i 0), a.pC, a.pv, a.vC, Ne.symm a.pv,
    Ne.symm a.vC, Ne.symm a.pC, true_and, ite_true, ite_false, ← BitVec.ofNat_add, hv, low_mod _ 6 (by decide), e2]
  exact ⟨hi, ⟨by simp only [ite_true], by simp only [a.ep, a.ev, a.eC, ite_false, h.lim], rfl, rfl⟩, trivial⟩

/-- The bytes of a list that was found in `src`. -/
theorem read {w rest : List Byte} (h : src.drop i = w ++ rest) (k : Nat) (hk : k < w.length) :
    src.getD (i + k) 0 = w.getD k 0 ∧ i + k < src.length := by
  have e : (src.drop i)[k]? = w[k]? := by rw [h, List.getElem?_append_left hk]
  rw [List.getElem?_drop] at e
  have hs := List.getElem?_eq_getElem hk
  refine ⟨by rw [List.getD_eq_getElem?_getD, e, ← List.getD_eq_getElem?_getD], ?_⟩
  rw [hs] at e
  exact (List.getElem?_eq_some_iff.mp e).1

theorem byte_nat {n : Nat} (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega

/-- Read one byte into `v`. -/
theorem block_byte (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) (hi : i < src.length) :
    Isa.Block (M := isa) ok [ldsrc v p, addi p 1] s (fun u => Rd src p e lim (i + 1) u ∧ u.r v = .ofNat 32 (src.getD i 0).toNat) := by
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega)
  simp only [Isa.Block, step, State.set, ok, h.pos, h.input, h.tab, a1, byte_ofNat (src.getD i 0), a.pv, Ne.symm a.pv,
    true_and, ite_true, ite_false, ← BitVec.ofNat_add]
  exact ⟨hi, ⟨by simp only [ite_true], by simp only [a.ep, a.ev, ite_false, h.lim], rfl, rfl⟩, trivial⟩

theorem test_lti {q : Reg} {x m : Nat} (h : s.r q = .ofNat 32 x) (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) : isa.test (.lti q m) s = decide (x < m) := by
  simp only [test, h]; exact ofNat_lt hx hm
theorem test_eqi {q : Reg} {x m : Nat} (h : s.r q = .ofNat 32 x) (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) : isa.test (.eqi q m) s = decide (x = m) := by
  simp only [test, h]; exact ofNat_beq hx hm
theorem test_lt {q q' : Reg} {x y : Nat} (h : s.r q = .ofNat 32 x) (h' : s.r q' = .ofNat 32 y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    isa.test (.lt q q') s = decide (x < y) := by
  simp only [test, h, h']; exact ofNat_lt hx hy

/-- With enough bytes left, `need` runs what it guards. -/
theorem need_runs {t : Reg} {k n : Nat} {q : P} {Q : State → Prop} (tp : t ≠ p) (h : Rd src p e lim i s) (hk : i + k ≤ lim) (hl : lim < 2 ^ 31)
    (hq : isa.Runs ok q (s.set t (.ofNat 32 (lim - i))) n Q) : isa.Runs ok (need p e t k q) s (n + 3) Q := by
  refine Isa.Runs.mono (n := 2 + (n + 1)) (.seq (.block ⟨trivial, trivial, ?_⟩)) (by omega) fun _ h => h
  have e1 : step (.sub t p) (step (.mov t e) s) = s.set t (.ofNat 32 (lim - i)) := by
    simp only [step, h.lim, State.set, Ne.symm tp, ite_false, ite_true, h.pos]
    rw [ofNat_sub (by omega)]
    congr 1; funext x; split <;> rfl
  show isa.Runs ok _ (step (.sub t p) (step (.mov t e) s)) _ _
  rw [e1]
  refine .iteF ?_ hq
  rw [test_lti (x := lim - i) (set_same _ _ _) (by omega) (by omega), decide_eq_false_iff_not]; omega

theorem Rd.scratch (a : Apart p v e) (h : Rd src p e lim i s) {t : Reg} (ht : t = C ∨ t = T) (x : BitVec 32) : Rd src p e lim i (s.set t x) := by
  rcases ht with rfl | rfl
  · exact ⟨by simp only [State.set, a.pC, ite_false, h.pos], by simp only [State.set, a.eC, ite_false, h.lim], h.input, h.tab⟩
  · exact ⟨by simp only [State.set, a.pT, ite_false, h.pos], by simp only [State.set, a.eT, ite_false, h.lim], h.input, h.tab⟩

set_option maxRecDepth 20000 in
theorem run_unicode (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) {w rest : List Byte} {c : Nat}
    (hs : src.drop i = w ++ rest) (hw : i + w.length ≤ lim) (hl : lim < 2 ^ 31)
    (hc : (∃ x y z t, w = [x, y, z, t] ∧ hex4 x y z t = some c ∧ IsScalar c) ∨
      ∃ x y z t x' y' z' t' hi lo, w = [x, y, z, t, ch '\\', ch 'u', x', y', z', t'] ∧ hex4 x y z t = some hi ∧ 0xD800 ≤ hi ∧ hi < 0xDC00 ∧
        hex4 x' y' z' t' = some lo ∧ 0xDC00 ≤ lo ∧ lo < 0xE000 ∧ c = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) :
    isa.Runs ok (unicode p v e) s (6 * w.length + 8) (fun u => Rd src p e lim (i + w.length) u ∧ u.r v = .ofNat 32 c) := by
  have tc : T ≠ C := by decide
  -- the first four digits, and how far they are past the first high surrogate
  have h4 : 4 ≤ w.length := by rcases hc with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ <;> simp
  refine Isa.Runs.mono (n := (6 * w.length + 5) + 3) (need_runs (Ne.symm a.pT) h (by omega) hl ?_) (by omega) fun _ h => h
  have h := h.scratch a (.inr rfl) (.ofNat 32 (lim - i))
  generalize s.set T (.ofNat 32 (lim - i)) = s at h ⊢
  have first : ∀ x y z t r q, w = x :: y :: z :: t :: r → hex4 x y z t = some q →
      isa.Runs ok (.block (quad p v ++ [li C 0xD800, mov T v, sub T C])) s 28 (fun u => Rd src p e lim (i + 4) u ∧ u.r v = .ofNat 32 q ∧
        u.r T = .ofNat 32 q - .ofNat 32 0xD800) := by
    intro x y z t r q e hq
    subst e
    have r0 := read hs 0 (by simp); have r1 := read hs 1 (by simp); have r2 := read hs 2 (by simp); have r3 := read hs 3 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at r0 r1 r2 r3
    refine .block (Isa.Block.append ((block_quad a hn h (by omega)).mono ?_))
    rintro u ⟨u1, u2, -⟩
    rw [r0.1, r1.1, r2.1, r3.1, hex4_quad hq] at u2
    simp only [Isa.Block, step, State.set, ok, true_and, tc, Ne.symm tc, ite_true, ite_false, a.vC, u2, a.vT]
    exact ⟨⟨by simp only [a.pC, a.pT, ite_false, u1.pos], by simp only [a.eC, a.eT, ite_false, u1.lim], u1.input, u1.tab⟩, trivial⟩
  rcases hc with ⟨x, y, z, t, e, hq, hsc⟩ | ⟨x, y, z, t, x', y', z', t', hi, lo, e, hq, h1, h2, hq', h3, h4, hce⟩
  · have hlt : c < 65536 := by have := hex4_quad hq; have := quad_lt x y z t; omega
    refine .mono (.seq ((first _ _ _ _ _ _ e hq).mono (Nat.le_refl _) ?_) (m := 1)) (by subst e; simp) (fun _ h => h)
    rintro u ⟨u1, u2, u3⟩
    refine .iteF ?_ (nop (n := 0) ⟨by subst e; exact u1, u2⟩)
    simp only [test, u3, high_test hlt, decide_eq_false_iff_not]
    unfold IsScalar at hsc; omega
  · refine .mono (.seq ((first _ _ _ _ _ _ e hq).mono (Nat.le_refl _) ?_) (m := 34)) (by subst e; simp) (fun _ h => h)
    rintro u ⟨u1, u2, u3⟩
    refine .iteT ?_ (n := 33) ?_
    · simp only [test, u3, high_test (show hi < 65536 by omega), decide_eq_true_eq]; omega
    subst e
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
    refine need_runs (n := 30) (Ne.symm a.pC) u1 (by omega) hl ?_
    replace u3 : (u.set C (.ofNat 32 (lim - (i + 4)))).r T = .ofNat 32 hi - .ofNat 32 0xD800 := by simp only [State.set, tc, ite_false, u3]
    replace u1 := u1.scratch a (.inl rfl) (.ofNat 32 (lim - (i + 4)))
    generalize u.set C (.ofNat 32 (lim - (i + 4))) = u at u1 u3 ⊢
    have r0 := read hs 6 (by simp); have r1 := read hs 7 (by simp); have r2 := read hs 8 (by simp); have r3 := read hs 9 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at r0 r1 r2 r3
    refine .block ⟨trivial, Isa.Block.append ?_⟩
    have skip : Rd src p e lim (i + 6) (step (.addi p 2) u) :=
      ⟨by simp only [step, State.set, ite_true, u1.pos, ← BitVec.ofNat_add], by simp only [step, State.set, a.ep, ite_false, u1.lim], u1.input, u1.tab⟩
    refine (block_quad a hn skip (by omega)).mono ?_
    rintro w ⟨w1, w2, w3⟩
    simp only [Nat.add_assoc, Nat.reduceAdd] at w2 w1
    rw [r0.1, r1.1, r2.1, r3.1, hex4_quad hq'] at w2
    have w3' : w.r T = .ofNat 32 (hi - 0xD800) := by
      rw [w3]; simp only [step, State.set, Ne.symm a.pT, ite_false, u3]; exact ofNat_sub h1
    have e1 := shl_add (x := hi - 0xD800) (y := 0) (k := 10)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at e1
    simp only [Isa.Block, step, State.set, ok, true_and, tc, Ne.symm tc, ite_true, ite_false, a.vC, a.vT, Ne.symm a.vC, Ne.symm a.vT, w2, w3', e1,
      ← BitVec.ofNat_add]
    refine ⟨⟨by simp only [a.pv, a.pC, a.pT, ite_false, w1.pos, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd], by simp only [a.ev, a.eC, a.eT, ite_false, w1.lim], w1.input, w1.tab⟩, ?_⟩
    congr 1; omega

/-- **Reading one character** gives its code point and moves past it. -/
theorem next_runs (a : Apart p v e) (hn : src.length < 2 ^ 31) (h : Rd src p e lim i s) {w rest : List Byte} {c : Nat}
    (hs : src.drop i = w ++ rest) (hw : i + w.length ≤ lim) (hl : lim < 2 ^ 31) (hc : Chunk w c) :
    isa.Runs ok (next p v e) s (7 * w.length) (fun u => Rd src p e lim (i + w.length) u ∧ u.r v = .ofNat 32 c) := by
  -- the first byte
  obtain ⟨b, r, hwb⟩ : ∃ b r, w = b :: r := by
    cases w with
    | nil => exact absurd hc.pos (by simp)
    | cons b r => exact ⟨b, r, rfl⟩
  have hb := b.isLt
  have first : isa.Runs ok (.block [ldsrc v p, addi p 1]) s 2 (fun u => Rd src p e lim (i + 1) u ∧ u.r v = .ofNat 32 b.toNat) := by
    have r0 := read hs 0 (by rw [hwb]; simp)
    simp only [hwb, Nat.add_zero, List.getD_cons_zero] at r0
    rw [← r0.1]; exact .block (block_byte a hn h r0.2)
  cases hc with
  | plain hsc h1 h2 h3 =>
    unfold IsScalar at hsc
    unfold utf8 at hwb hs hw ⊢
    by_cases c1 : c < 0x80
    · simp only [c1, ite_true, List.cons.injEq] at hwb hs hw ⊢
      obtain ⟨rfl, -⟩ := hwb
      rw [byte_nat (by omega)] at first
      refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 2)) (by simp) (fun _ h => h)
      rintro u ⟨u1, u2⟩
      refine .iteT (by rw [test_lti u2 (by omega) (by decide)]; simpa using c1) (n := 1) ?_
      refine .iteF (by rw [test_eqi u2 (by omega) (by decide)]; simpa using h3) (n := 0) (nop ⟨u1, u2⟩)
    simp only [c1, ite_false] at hwb hs hw ⊢
    by_cases c2 : c < 0x800
    · simp only [c2, ite_true, List.cons.injEq] at hwb hs hw ⊢
      obtain ⟨rfl, -⟩ := hwb
      have r1 := read hs 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at r1
      rw [byte_nat (by omega)] at first
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
      refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 9)) (by simp) (fun _ h => h)
      rintro u ⟨u1, u2⟩
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 8) ?_
      refine .iteT (by rw [test_lti u2 (by omega) (by decide), decide_eq_true_eq]; omega) (n := 7) ?_
      refine .iteT (by rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq]; omega) (n := 6) (.block ⟨trivial, ?_⟩)
      have k1 : Rd src p e lim (i + 1) (step (.low v 5) u) := ⟨by simp only [step, State.set, a.pv, ite_false, u1.pos], by simp only [step, State.set, a.ev, ite_false, u1.lim], u1.input, u1.tab⟩
      refine (block_tail a (x := (0xC0 + c / 64) % 2 ^ 5) hn k1 r1.2 (by simp only [step, State.set, ite_true, u2, low_mod _ 5 (by decide)])).mono ?_
      rintro w ⟨w1, w2⟩
      refine ⟨w1, ?_⟩
      rw [w2, r1.1, byte_nat (by omega)]; congr 1; omega
    simp only [c2, ite_false] at hwb hs hw ⊢
    by_cases c3 : c < 0x10000
    · simp only [c3, ite_true, List.cons.injEq] at hwb hs hw ⊢
      obtain ⟨rfl, -⟩ := hwb
      have r1 := read hs 1 (by simp); have r2 := read hs 2 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at r1 r2
      rw [byte_nat (by omega)] at first
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
      refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 17)) (by simp) (fun _ h => h)
      rintro u ⟨u1, u2⟩
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 16) ?_
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 15) ?_
      refine .iteT (by rw [test_lti u2 (by omega) (by decide), decide_eq_true_eq]; omega) (n := 14) ?_
      refine need_runs (n := 11) (Ne.symm a.pT) u1 (by omega) hl (.block ⟨trivial, ?_⟩)
      replace u2 := (show (u.set T (.ofNat 32 (lim - (i + 1)))).r v = u.r v by simp only [State.set, a.vT, ite_false]).trans u2
      replace u1 := u1.scratch a (.inr rfl) (.ofNat 32 (lim - (i + 1)))
      generalize u.set T (.ofNat 32 (lim - (i + 1))) = u at u1 u2 ⊢
      have k1 : Rd src p e lim (i + 1) (step (.low v 4) u) := ⟨by simp only [step, State.set, a.pv, ite_false, u1.pos], by simp only [step, State.set, a.ev, ite_false, u1.lim], u1.input, u1.tab⟩
      refine Isa.Block.append ((block_tail a (x := (0xE0 + c / 4096) % 2 ^ 4) hn k1 r1.2 (by simp only [step, State.set, ite_true, u2, low_mod _ 4 (by decide)])).mono ?_)
      rintro w ⟨w1, w2⟩
      rw [r1.1, byte_nat (by omega)] at w2
      refine (block_tail a hn w1 r2.2 w2).mono ?_
      rintro x ⟨x1, x2⟩
      refine ⟨x1, ?_⟩
      rw [x2, r2.1, byte_nat (by omega)]; congr 1; omega
    · simp only [c3, ite_false, List.cons.injEq] at hwb hs hw ⊢
      obtain ⟨rfl, -⟩ := hwb
      have r1 := read hs 1 (by simp); have r2 := read hs 2 (by simp); have r3 := read hs 3 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at r1 r2 r3
      rw [byte_nat (by omega)] at first
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
      refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 22)) (by simp) (fun _ h => h)
      rintro u ⟨u1, u2⟩
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 21) ?_
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 20) ?_
      refine .iteF (by rw [test_lti u2 (by omega) (by decide), decide_eq_false_iff_not]; omega) (n := 19) ?_
      refine need_runs (n := 16) (Ne.symm a.pT) u1 (by omega) hl (.block ⟨trivial, ?_⟩)
      replace u2 := (show (u.set T (.ofNat 32 (lim - (i + 1)))).r v = u.r v by simp only [State.set, a.vT, ite_false]).trans u2
      replace u1 := u1.scratch a (.inr rfl) (.ofNat 32 (lim - (i + 1)))
      generalize u.set T (.ofNat 32 (lim - (i + 1))) = u at u1 u2 ⊢
      have k1 : Rd src p e lim (i + 1) (step (.low v 3) u) := ⟨by simp only [step, State.set, a.pv, ite_false, u1.pos], by simp only [step, State.set, a.ev, ite_false, u1.lim], u1.input, u1.tab⟩
      refine Isa.Block.append (Isa.Block.append ((block_tail a (x := (0xF0 + c / 262144) % 2 ^ 3) hn k1 r1.2 (by simp only [step, State.set, ite_true, u2, low_mod _ 3 (by decide)])).mono ?_))
      rintro w ⟨w1, w2⟩
      rw [r1.1, byte_nat (by omega)] at w2
      refine (block_tail a hn w1 r2.2 w2).mono ?_
      rintro x ⟨x1, x2⟩
      rw [r2.1, byte_nat (by omega)] at x2
      refine (block_tail a hn x1 r3.2 x2).mono ?_
      rintro y ⟨y1, y2⟩
      refine ⟨y1, ?_⟩
      rw [y2, r3.1, byte_nat (by omega)]; congr 1; omega
  | @escape e' v' he =>
    simp only [List.cons.injEq] at hwb
    obtain ⟨rfl, -⟩ := hwb
    have r1 := read hs 1 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at r1
    have hb' := e'.isLt
    have hu : e'.toNat ≠ 0x75 := by
      intro h
      have : e' = 0x75 := BitVec.eq_of_toNat_eq h
      subst this; cases he
    have hv : escapeByte e' = v' := by simp [escapeByte, he]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
    refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 8)) (by simp) (fun _ h => h)
    rintro u ⟨u1, u2⟩
    refine .iteT (by rw [test_lti u2 (by decide) (by decide)]; decide) (n := 7) ?_
    refine .iteT (by rw [test_eqi u2 (by decide) (by decide)]; decide) (n := 6) ?_
    refine .iteT (by rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq]; omega) (n := 5) ?_
    refine .seq ((Isa.Runs.block (block_byte a hn u1 r1.2)).mono (Nat.le_refl _) ?_) (m := 3)
    rintro w ⟨w1, w2⟩
    rw [r1.1] at w2
    refine .iteF (by rw [test_eqi w2 (by omega) (by decide)]; simpa using hu) (n := 2) (.block ?_)
    have a2 := toNat_ofNat (show e'.toNat + 3136 < 2 ^ 32 by omega)
    simp only [Isa.Block, step, State.set, ok, true_and, ite_true, w2, escapes, ← BitVec.ofNat_add, a2, w1.tab, strictTable_length, strict_escape, hv]
    exact ⟨by omega, ⟨by simp only [a.pv, ite_false, w1.pos]; rfl, by simp only [a.ev, ite_false, w1.lim], w1.input, rfl⟩, byte_ofNat v'⟩
  | @unicode x y z t _ hq hsc =>
    simp only [List.cons.injEq] at hwb
    obtain ⟨rfl, -⟩ := hwb
    have r1 := read hs 1 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at r1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
    refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 38)) (by simp) (fun _ h => h)
    rintro u ⟨u1, u2⟩
    refine .iteT (by rw [test_lti u2 (by decide) (by decide)]; decide) (n := 37) ?_
    refine .iteT (by rw [test_eqi u2 (by decide) (by decide)]; decide) (n := 36) ?_
    refine .iteT (by rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq]; omega) (n := 35) ?_
    refine .seq ((Isa.Runs.block (block_byte a hn u1 r1.2)).mono (Nat.le_refl _) ?_) (m := 33)
    rintro w ⟨w1, w2⟩
    rw [r1.1] at w2
    refine .iteT (by rw [test_eqi w2 (by decide) (by decide)]; decide) (n := 32) ?_
    have hs' : src.drop (i + 1 + 1) = [x, y, z, t] ++ rest := by
      rw [Nat.add_assoc, ← List.drop_drop, hs]; rfl
    exact run_unicode a hn w1 hs' (by simp; omega) hl (.inl ⟨x, y, z, t, rfl, hq, hsc⟩)
  | @pair x y z t x' y' z' t' hi lo hq h1 h2 hq' h3 h4 =>
    simp only [List.cons.injEq] at hwb
    obtain ⟨rfl, -⟩ := hwb
    have r1 := read hs 1 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at r1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hw
    refine .mono (.seq (first.mono (Nat.le_refl _) ?_) (m := 74)) (by simp) (fun _ h => h)
    rintro u ⟨u1, u2⟩
    refine .iteT (by rw [test_lti u2 (by decide) (by decide)]; decide) (n := 73) ?_
    refine .iteT (by rw [test_eqi u2 (by decide) (by decide)]; decide) (n := 72) ?_
    refine .iteT (by rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq]; omega) (n := 71) ?_
    refine .seq ((Isa.Runs.block (block_byte a hn u1 r1.2)).mono (Nat.le_refl _) ?_) (m := 69)
    rintro w ⟨w1, w2⟩
    rw [r1.1] at w2
    refine .iteT (by rw [test_eqi w2 (by decide) (by decide)]; decide) (n := 68) ?_
    have hs' : src.drop (i + 1 + 1) = [x, y, z, t, ch '\\', ch 'u', x', y', z', t'] ++ rest := by
      rw [Nat.add_assoc, ← List.drop_drop, hs]; rfl
    exact run_unicode a hn w1 hs' (by simp; omega) hl (.inr ⟨x, y, z, t, x', y', z', t', hi, lo, rfl, hq, h1, h2, hq', h3, h4, rfl⟩)

/-! ### Comparing -/

theorem chunk_length {w w' : List Byte} {c : Nat} (h : Chunk w c) (h' : Chunk w' c) : w.length ≤ 6 * w'.length ∧ w.length ≤ 12 := by
  have key : ∀ {w c}, Chunk w c → 0 < w.length ∧ w.length ≤ 12 ∧ (c < 0x10000 → w.length ≤ 6) ∧ (0x10000 ≤ c → 4 ≤ w.length) := by
    intro w c h
    have hp := h.pos
    cases h with
    | plain _ _ _ _ => refine ⟨hp, ?_⟩; unfold utf8; repeat' split
                       all_goals simp only [List.length_cons, List.length_nil]
                       all_goals omega
    | escape h => have := escape_lt h; refine ⟨hp, ?_⟩; simp only [List.length_cons, List.length_nil]; omega
    | @unicode a b c d _ h _ =>
      have := hex4_quad h; have := quad_lt a b c d; refine ⟨hp, ?_⟩; simp only [List.length_cons, List.length_nil]; omega
    | pair _ _ _ _ _ _ => refine ⟨hp, ?_⟩; simp only [List.length_cons, List.length_nil]; omega
  have := key h; have := key h'; omega

/-- `VA` and `VB` compare as `as` and `bs` do. -/
structure Verdict (as bs : List Nat) (u : State) : Prop where
  lt : decide (u.r VA < u.r VB) = lexLt as bs
  gt : decide (u.r VB < u.r VA) = lexLt bs as
  eq : u.r VA = u.r VB ↔ as = bs

/-- After the loop either `VA` and `VB` tell, or one text is the start of the other. -/
def Compared (as bs : List Nat) (u : State) : Prop :=
  (u.r VA ≠ u.r VB ∧ Verdict as bs u) ∨
  (u.r VA = u.r VB ∧ ((isa.test (.lt PB EB) u = false ∧ as = bs) ∨
    (isa.test (.lt PB EB) u = true ∧ lexLt as bs = true ∧ lexLt bs as = false ∧ as ≠ bs)))

theorem lexLt_cons (c : Nat) (as bs : List Nat) : lexLt (c :: as) (c :: bs) = lexLt as bs := by simp [lexLt]

theorem Compared.cons {as bs : List Nat} {u : State} (h : Compared as bs u) (c : Nat) : Compared (c :: as) (c :: bs) u := by
  have e : (c :: as = c :: bs) = (as = bs) := by simp
  unfold Compared at h ⊢
  simp only [lexLt_cons, ne_eq, e]
  rcases h with ⟨h, h1, h2, h3⟩ | h
  · exact .inl ⟨h, by rw [h1, lexLt_cons], by rw [h2, lexLt_cons], by rw [h3, e]⟩
  · exact .inr h

theorem ne_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a ≠ b) : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e =>
  h (by have := congrArg BitVec.toNat e; rwa [toNat_ofNat ha, toNat_ofNat hb] at this)

theorem scalar_lt {c : Nat} (h : IsScalar c) : c < 2 ^ 32 := by unfold IsScalar at h; omega

/-- `differ` sets `C` to zero exactly when `VA` and `VB` are equal. -/
theorem differ_runs (s : State) : isa.Runs ok differ s 2 (fun u => u = s.set C (s.r VA - s.r VB) ∧
    isa.test (.eqi C 0) u = decide (s.r VA = s.r VB)) := by
  refine .block ⟨trivial, trivial, ?_⟩
  have e : step (.sub C VB) (step (.mov C VA) s) = s.set C (s.r VA - s.r VB) := by
    simp +decide only [step, set_same, set_set]
    congr 1
  show step (.sub C VB) (step (.mov C VA) s) = _ ∧ isa.test (.eqi C 0) (step (.sub C VB) (step (.mov C VA) s)) = _
  rw [e]
  refine ⟨rfl, ?_⟩
  simp only [test, set_same]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have : s.r VA = s.r VA - s.r VB + s.r VB := (BitVec.sub_add_cancel _ _).symm
    rw [this, h]; simp
  · intro h; rw [h]; simp

structure Reading (src : List Byte) (i j ei ej : Nat) (s : State) : Prop where
  a : s.r PA = .ofNat 32 i
  ea : s.r EA = .ofNat 32 ei
  b : s.r PB = .ofNat 32 j
  eb : s.r EB = .ofNat 32 ej
  input : s.src = src
  tab : s.tab = strictTable

theorem compare_loop (hn : src.length < 2 ^ 31) {sa : List Byte} {as : List Nat} (ha : Pts sa as) :
    ∀ {sb : List Byte} {bs : List Nat} {ra rb : List Byte} {i j : Nat} {s : State}, Pts sb bs → src.drop i = sa ++ ra → src.drop j = sb ++ rb →
      i + sa.length < 2 ^ 31 → j + sb.length < 2 ^ 31 → Reading src i j (i + sa.length) (j + sb.length) s → s.r VA = s.r VB →
      isa.Runs ok (.while (.lt PA EA) compareStep) s (54 * min sa.length sb.length + 175) (Compared as bs) := by
  induction ha with
  | nil =>
    intro sb bs ra rb i j s hb _ _ hi hj r hv
    refine (Isa.Runs.whileF ?_ ?_).mono (by omega) fun _ h => h
    · rw [test_lt r.a r.ea (by simp only [List.length_nil] at hi; omega) (by omega)]; simp
    · refine .inr ⟨hv, ?_⟩
      rw [test_lt r.b r.eb (by omega) (by omega)]
      cases hb with
      | nil => exact .inl ⟨by simp, rfl⟩
      | cons hc _ => exact .inr ⟨by have := hc.pos; simp; omega, rfl, rfl, by simp⟩
  | @cons wa a sa as hca _ ih =>
    intro sb bs ra rb i j s hb hi hj hi' hj' r hv
    have pa := hca.pos
    rw [List.length_append] at hi'
    have ta : isa.test (.lt PA EA) s = true := by
      rw [test_lt r.a r.ea (by omega) (by rw [List.length_append]; omega), decide_eq_true_eq, List.length_append]; omega
    have over : ∀ u : State, u.r PA = u.r EA → Compared (a :: as) bs u → isa.Runs ok (.while (.lt PA EA) compareStep) u 1 (Compared (a :: as) bs) := by
      intro u e h
      refine .whileF ?_ h
      simp only [test, e, BitVec.lt_irrefl, decide_false]
    cases hb with
    | nil =>
      refine (Isa.Runs.whileT ta (n := 4) (m := 1) (.iteF ?_ (.block ?_))).mono (by omega) fun _ h => h
      · rw [test_lt r.b r.eb (by simp only [List.length_nil] at hj'; omega) (by simpa using by simp only [List.length_nil] at hj'; omega)]; simp
      · simp only [Isa.Block, step, ok, true_and]
        refine over _ (by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]) (.inl ⟨by simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte], ?_, ?_, ?_⟩)
        · simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]; rfl
        · simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]; rfl
        · simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]; simp
    | @cons wb b sb bs hcb hb =>
      have pb := hcb.pos
      rw [List.length_append] at hj'
      have la := chunk_length hca hca; have lb := chunk_length hcb hcb
      have sa' := scalar_lt hca.scalar; have sb' := scalar_lt hcb.scalar
      have hi1 : src.drop i = wa ++ (sa ++ ra) := by rw [hi, List.append_assoc]
      have hj1 : src.drop j = wb ++ (sb ++ rb) := by rw [hj, List.append_assoc]
      -- both characters are read, then compared
      have readA := runs_same [PA, VA, C, T] [] false (next_runs apartA hn ⟨r.a, r.ea, r.input, r.tab⟩ hi1 (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hca) (by decide)
      have both : isa.Runs ok (.seq (next PA VA EA) (next PB VB EB)) s (7 * wa.length + 7 * wb.length) (fun u =>
          Reading src (i + wa.length) (j + wb.length) (i + (wa ++ sa).length) (j + (wb ++ sb).length) u ∧ u.r VA = .ofNat 32 a ∧ u.r VB = .ofNat 32 b) := by
        refine .seq (readA.mono (Nat.le_refl _) ?_)
        rintro u ⟨⟨u1, u2⟩, k⟩
        refine (runs_same [PB, VB, C, T] [] false (next_runs apartB hn ⟨(k.r PB (by decide)).trans r.b, (k.r EB (by decide)).trans r.eb, u1.input, u1.tab⟩ hj1 (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hcb) (by decide)).mono (Nat.le_refl _) ?_
        rintro w ⟨⟨w1, w2⟩, k'⟩
        exact ⟨⟨(k'.r PA (by decide)).trans u1.pos, ((k'.r EA (by decide)).trans (k.r EA (by decide))).trans r.ea, w1.pos,
          ((k'.r EB (by decide)).trans (k.r EB (by decide))).trans r.eb, w1.input, w1.tab⟩, (k'.r VA (by decide)).trans u2, w2⟩
      have tb : isa.test (.lt PB EB) s = true := by
        rw [test_lt r.b r.eb (by omega) (by rw [List.length_append]; omega), decide_eq_true_eq, List.length_append]; omega
      by_cases hab : a = b
      · subst hab
        have lab := chunk_length hca hcb; have lba := chunk_length hcb hca
        refine Isa.Runs.mono (n := (7 * wa.length + 7 * wb.length + (2 + 1) + 1) + (54 * min sa.length sb.length + 175) + 1) ?_ ?_ fun _ h => h
        · refine .whileT ta (.iteT tb (Isa.Runs.assoc (.seq (both.mono (Nat.le_refl _) ?_))))
          rintro u ⟨u1, u2, u3⟩
          refine .seq (m := 1) ((differ_runs u).mono (Nat.le_refl _) ?_)
          rintro w ⟨rfl, ht⟩
          refine .iteT (by rw [ht, u2, u3]; simp) (n := 0) (nop ?_)
          have r' : Reading src (i + wa.length) (j + wb.length) (i + wa.length + sa.length) (j + wb.length + sb.length) (u.set C (u.r VA - u.r VB)) := by
            refine ⟨?_, ?_, ?_, ?_, u1.input, u1.tab⟩ <;> simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]
            · exact u1.a
            · rw [u1.ea, List.length_append, Nat.add_assoc]
            · exact u1.b
            · rw [u1.eb, List.length_append, Nat.add_assoc]
          refine (ih hb (by rw [← List.drop_drop, hi1, List.drop_left]) (by rw [← List.drop_drop, hj1, List.drop_left]) (by omega) (by omega) r' ?_).mono
            (Nat.le_refl _) fun _ h => h.cons a
          simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, u2, u3]
        · simp only [List.length_append]; omega
      · refine Isa.Runs.mono (n := (7 * wa.length + 7 * wb.length + (2 + 2) + 1) + 1 + 1) ?_ ?_ fun _ h => h
        · refine .whileT (n := 7 * wa.length + 7 * wb.length + (2 + 2) + 1) (m := 1) ta (.iteT tb (Isa.Runs.assoc (.seq (both.mono (Nat.le_refl _) ?_))))
          rintro u ⟨u1, u2, u3⟩
          have hne := ne_ofNat sa' sb' hab
          refine .seq (m := 2) ((differ_runs u).mono (Nat.le_refl _) ?_)
          rintro w ⟨rfl, ht⟩
          refine .iteF (by rw [ht, u2, u3]; simpa using hne) (n := 1) (.block ⟨trivial, ?_⟩)
          refine over _ (by simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]) (.inl ?_)
          have va : (step (.mov PA EA) (u.set C (u.r VA - u.r VB))).r VA = .ofNat 32 a := by simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, u2]
          have vb : (step (.mov PA EA) (u.set C (u.r VA - u.r VB))).r VB = .ofNat 32 b := by simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, u3]
          refine ⟨by rw [va, vb]; exact hne, ?_, ?_, ?_⟩
          · rw [va, vb, ofNat_lt sa' sb']; simp [lexLt, hab]
          · rw [va, vb, ofNat_lt sb' sa']; simp [lexLt, Ne.symm hab]
          · rw [va, vb]; simp [hab, hne]
        · omega

/-- **Comparing two keys** compares the texts they stand for, in time proportional to the shorter one. -/
theorem compare_runs (hn : src.length < 2 ^ 31) {sa sb ra rb : List Byte} {as bs : List Nat} {i j : Nat} (ha : Pts sa as) (hb : Pts sb bs)
    (hi : src.drop i = sa ++ ra) (hj : src.drop j = sb ++ rb) (hi' : i + sa.length < 2 ^ 31) (hj' : j + sb.length < 2 ^ 31)
    (r : Reading src i j (i + sa.length) (j + sb.length) s) :
    isa.Runs ok compare s (54 * min sa.length sb.length + 183) (Verdict as bs) := by
  refine Isa.Runs.mono (n := 2 + ((54 * min sa.length sb.length + 175) + (2 + 4))) ?_ (by omega) fun _ h => h
  refine .seq (.block ⟨trivial, trivial, ?_⟩)
  have r' : Reading src i j (i + sa.length) (j + sb.length) (step (.li VB 0) (step (.li VA 0) s)) := by
    refine ⟨?_, ?_, ?_, ?_, r.input, r.tab⟩ <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
    · exact r.a
    · exact r.ea
    · exact r.b
    · exact r.eb
  refine .seq ((compare_loop hn ha hb hi hj hi' hj' r' (by simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte])).mono (Nat.le_refl _) ?_)
  intro u hu
  refine .seq ((differ_runs u).mono (Nat.le_refl _) ?_)
  rintro w ⟨rfl, ht⟩
  have tb : isa.test (.lt PB EB) (u.set C (u.r VA - u.r VB)) = isa.test (.lt PB EB) u := by simp +decide only [test, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
  rcases hu with ⟨hne, h1, h2, h3⟩ | ⟨he, hu⟩
  · refine .iteF (by rw [ht]; simpa using hne) (n := 3) (nop ⟨?_, ?_, ?_⟩) <;> simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte]
    · exact h1
    · exact h2
    · exact h3
  · refine .iteT (by rw [ht]; simpa using he) (n := 3) ?_
    rcases hu with ⟨h, rfl⟩ | ⟨h, h1, h2, h3⟩
    · refine .iteF (by rw [tb, h]) (n := 2) (nop ⟨?_, ?_, ?_⟩) <;> simp +decide only [State.set, Fin.isValue, Fin.reduceEq, reduceIte, he, lexLt_irrefl]
      · simp
      · simp
    · refine .iteT (by rw [tb, h]) (n := 2) (.block ⟨trivial, trivial, ?_, ?_, ?_⟩) <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]
      · rw [h1]; rfl
      · rw [h2]; rfl
      · simpa using h3

end Core.Strict
end VJson
