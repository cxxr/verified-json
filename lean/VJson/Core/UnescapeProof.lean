import VJson.Core.ParseProof
import VJson.Unescape

/-! The portable string decoder computes `unesc` on every input, in bounds. -/

namespace VJson

/-- The first `l.length` bytes in memory are `l`. -/
def BytesAt (m : Nat → Byte) (l : List Byte) : Prop := ∀ i b, l[i]? = some b → m i = b

theorem BytesAt.push {m l} (h : BytesAt m l) {v : BitVec 32} {b : Byte} (hv : v.setWidth 8 = b) :
    BytesAt (wr8 m l.length v) (l ++ [b]) := by
  intro i c hi
  simp only [wr8]
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [ite_eq_right (by omega)]; exact h i c hi
  · have : i = l.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    subst this
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    rw [ite_eq_left rfl, hv, hi]

theorem unescapeTable_length : unescapeTable.length = 512 := by unfold unescapeTable; exact List.length_ofFn

theorem unescapeTable_get {i : Nat} (h : i < 512) : unescapeTable.getD i 0 =
    if i < 256 then escapeByte (.ofNat 8 i) else hexByte (.ofNat 8 (i - 256)) := by
  unfold unescapeTable; exact getD_ofFn _ h

theorem table_escape (b : Byte) : unescapeTable.getD b.toNat 0 = escapeByte b := by
  have := b.isLt
  rw [unescapeTable_get (by omega), ite_eq_left (by omega)]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem table_hex (b : Byte) : unescapeTable.getD (b.toNat + 256) 0 = .ofNat 8 (hexNat b) := by
  have := b.isLt
  rw [unescapeTable_get (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem drop_getD {l : List Byte} {i : Nat} (h : i < l.length) : l.drop i = l.getD i 0 :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

namespace Core

theorem Block.append {is js : List Instr} {s : State} {Q : State → Prop}
    (h : Isa.Block (M := isa) ok is s (fun u => Isa.Block (M := isa) ok js u Q)) : Isa.Block (M := isa) ok (is ++ js) s Q := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ⟨h.1, ih h.2⟩

theorem Block.mono {is : List Instr} {s : State} {P Q : State → Prop} (h : Isa.Block (M := isa) ok is s P)
    (hq : ∀ u, P u → Q u) : Isa.Block (M := isa) ok is s Q := by
  induction is generalizing s with
  | nil => exact hq _ h
  | cons i is ih => exact ⟨h.1, ih h.2⟩

/-- What the decoder keeps true: `i` bytes read, `l` written. -/
structure At (o₀ : Nat → Byte) (src : List Byte) (i : Nat) (l : List Byte) (s : State) : Prop where
  i : s.r I = .ofNat 32 i
  n : s.r N = .ofNat 32 src.length
  j : s.r J = .ofNat 32 l.length
  input : s.src = src
  tab : s.tab = unescapeTable
  size : s.size = src.length
  out : BytesAt s.out l
  /-- past the text so far, memory is as it was -/
  fresh : ∀ i, l.length ≤ i → s.out i = o₀ i

variable {o₀ : Nat → Byte} {src l : List Byte} {i : Nat} {s : State}

theorem byte_width (b : Byte) : (b.setWidth 32).toNat = b.toNat := by
  have := b.isLt; rw [BitVec.toNat_setWidth]; omega

theorem byte_ofNat (b : Byte) : b.setWidth 32 = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [byte_width, toNat_ofNat (by have := b.isLt; omega)]

/-- One hex digit moves into the low four bits of `d`. -/
theorem block_hexDigit {d : Reg} (hd : d = A ∨ d = B) {v : Nat} (_hv : v < 2 ^ 24) (hn : src.length < 2 ^ 31)
    (h : At o₀ src i l s) (hi : i < src.length) (hs : s.r d = .ofNat 32 v) :
    Isa.Block (M := isa) ok (hexDigit d) s (fun u => At o₀ src (i + 1) l u ∧
      u.r d = .ofNat 32 (16 * v + hexNat (src.getD i 0)) ∧ ∀ q, q ≠ d → q ≠ I → q ≠ C → u.r q = s.r q) := by
  have hl := unescapeTable_length
  have hb := (src.getD i 0).isLt
  have hh := hexVal_lt (src.getD i 0)
  have e1 : (BitVec.ofNat 32 (src.getD i 0).toNat + BitVec.ofNat 32 256) = .ofNat 32 ((src.getD i 0).toNat + 256) := by
    rw [BitVec.ofNat_add]
  have e2 : BitVec.ofNat 32 v <<< 4 + BitVec.ofNat 32 (hexNat (src.getD i 0)) = .ofNat 32 (16 * v + hexNat (src.getD i 0)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega)
  have a2 := toNat_ofNat (show (src.getD i 0).toNat + 256 < 2 ^ 32 by omega)
  rcases hd with rfl | rfl
  all_goals
    simp +decide only [hexDigit, Isa.Block, step, State.set, ok, h.i, h.input, h.tab, a1, byte_ofNat (src.getD i 0),
      true_and, ite_true, ite_false, e1, a2, table_hex, hl, hs, widen (show hexNat (src.getD i 0) < 256 by omega), e2]
    refine ⟨hi, by omega, ?_, ?_⟩
    · constructor <;> simp +decide [h.n, h.j, h.size, BitVec.ofNat_add]
      · exact h.out
      · exact h.fresh
    · intro q h1 h2 h3; simp only [h1, h2, h3, ite_false]

theorem block_hexQuad {d : Reg} (hd : d = A ∨ d = B) (hn : src.length < 2 ^ 31) (h : At o₀ src i l s)
    (hi : i + 4 ≤ src.length) : Isa.Block (M := isa) ok (hexQuad d) s (fun u => At o₀ src (i + 4) l u ∧
      u.r d = .ofNat 32 (quad (src.getD i 0) (src.getD (i + 1) 0) (src.getD (i + 2) 0) (src.getD (i + 3) 0)) ∧
      ∀ q, q ≠ d → q ≠ I → q ≠ C → u.r q = s.r q) := by
  have h0 := hexVal_lt (src.getD i 0)
  have h1 := hexVal_lt (src.getD (i + 1) 0)
  have h2 := hexVal_lt (src.getD (i + 2) 0)
  have start : At o₀ src i l (s.set d (.ofNat 32 0)) := by
    rcases hd with rfl | rfl <;> constructor <;> simp +decide [State.set, h.i, h.n, h.j, h.input, h.tab, h.size]
    all_goals first | exact h.out | exact h.fresh
  refine ⟨trivial, ?_⟩
  refine Block.append (Block.append (Block.append ?_))
  refine Block.mono (block_hexDigit hd (v := 0) (by decide) hn start (by omega) (set_same _ _ _)) ?_
  rintro u ⟨u1, u2, u3⟩
  refine Block.mono (block_hexDigit hd (by omega) hn u1 (by omega) u2) ?_
  rintro v ⟨v1, v2, v3⟩
  refine Block.mono (block_hexDigit hd (by omega) hn v1 (by omega) v2) ?_
  rintro w ⟨w1, w2, w3⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at w1 w2
  refine Block.mono (block_hexDigit hd (by omega) hn w1 (by omega) w2) ?_
  rintro x ⟨x1, x2, x3⟩
  refine ⟨x1, by rw [x2]; congr 1; unfold quad; omega, fun q a b c => ?_⟩
  rw [x3 q a b c, w3 q a b c, v3 q a b c, u3 q a b c]; simp only [step, State.set, a, ite_false]

/-! ### Writing a code point -/

theorem shr_ofNat {v : Nat} (hv : v < 2 ^ 32) (k : Nat) : BitVec.ofNat 32 v >>> k = .ofNat 32 (v / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat hv, Nat.shiftRight_eq_div_pow,
    toNat_ofNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem low_ofNat (v : Nat) : BitVec.ofNat 32 v &&& BitVec.ofNat 32 (2 ^ 6 - 1) = .ofNat 32 (v % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 6 - 1) % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem narrow (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = .ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `At`, but with `m` bytes already written past `J`. -/
structure Writing (o₀ : Nat → Byte) (src : List Byte) (i j v : Nat) (l : List Byte) (s : State) : Prop where
  i : s.r I = .ofNat 32 i
  n : s.r N = .ofNat 32 src.length
  j : s.r J = .ofNat 32 j
  a : s.r A = .ofNat 32 v
  input : s.src = src
  tab : s.tab = unescapeTable
  size : s.size = src.length
  out : BytesAt s.out l
  fresh : ∀ i, l.length ≤ i → s.out i = o₀ i

theorem fresh_push {m : Nat → Byte} {n : Nat} (h : ∀ i, n ≤ i → m i = o₀ i) (v : BitVec 32) :
    ∀ i, n + 1 ≤ i → wr8 m n v i = o₀ i := fun i hi => by
  simp only [wr8]; rw [ite_eq_right (by omega)]; exact h i (by omega)

theorem block_lead {j v k base : Nat} (hv : v < 2 ^ 32) (hj : l.length = j) (hn : src.length < 2 ^ 31)
    (hr : j < src.length) (h : Writing o₀ src i j v l s) :
    Isa.Block (M := isa) ok (lead k base) s (Writing o₀ src i j v (l ++ [.ofNat 8 (base + v / 2 ^ k)])) := by
  have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
  simp +decide only [lead, Isa.Block, step, State.set, ok, true_and, ite_true, ite_false, h.a, h.j, shr_ofNat hv,
    ← BitVec.ofNat_add, a1, h.size, Nat.add_zero]
  refine ⟨hr, ?_⟩
  constructor <;> simp +decide [h.i, h.n, h.j, h.a, h.input, h.tab]
  all_goals subst hj
  · exact h.out.push (by rw [narrow, Nat.add_comm])
  · exact fresh_push h.fresh _

theorem block_trail {j v k : Nat} {off : Fin 4} (hv : v < 2 ^ 32) (hj : l.length = j + off.val)
    (hn : src.length < 2 ^ 31) (hr : j + off.val < src.length) (h : Writing o₀ src i j v l s) :
    Isa.Block (M := isa) ok (trail k off) s (Writing o₀ src i j v (l ++ [.ofNat 8 (0x80 + v / 2 ^ k % 64)])) := by
  have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
  simp +decide only [trail, Isa.Block, step, State.set, ok, true_and, ite_true, ite_false, h.a, h.j, shr_ofNat hv,
    low_ofNat, ← BitVec.ofNat_add, a1, h.size]
  refine ⟨hr, ?_⟩
  constructor <;> simp +decide [h.i, h.n, h.j, h.a, h.input, h.tab]
  all_goals rw [← hj]
  · exact h.out.push (by rw [narrow, Nat.add_comm])
  · exact fresh_push h.fresh _

theorem block_last {j v : Nat} {off : Fin 4} (hj : l.length = j + off.val)
    (hn : src.length < 2 ^ 31) (hr : j + off.val < src.length) (h : Writing o₀ src i j v l s) :
    Isa.Block (M := isa) ok (last off) s (Writing o₀ src i j v (l ++ [.ofNat 8 (0x80 + v % 64)])) := by
  have a1 := toNat_ofNat (show j < 2 ^ 32 by omega)
  simp +decide only [last, Isa.Block, step, State.set, ok, true_and, ite_true, ite_false, h.a, h.j,
    low_ofNat, ← BitVec.ofNat_add, a1, h.size]
  refine ⟨hr, ?_⟩
  constructor <;> simp +decide [h.i, h.n, h.j, h.a, h.input, h.tab]
  all_goals rw [← hj]
  · exact h.out.push (by rw [narrow, Nat.add_comm])
  · exact fresh_push h.fresh _

theorem block_advance {j v m : Nat} (hj : l.length = j + m) (h : Writing o₀ src i j v l s) :
    Isa.Block (M := isa) ok [.addi J m] s (At o₀ src i l) := by
  simp +decide only [Isa.Block, step, State.set, ok, true_and]
  constructor <;> simp +decide [h.i, h.n, h.j, h.input, h.tab, h.size, hj, BitVec.ofNat_add]
  · exact h.out
  · rw [← hj]; exact h.fresh

theorem run_putUtf8 {v : Nat} (hv : v < 2 ^ 32) (hn : src.length < 2 ^ 31) (h : At o₀ src i l s)
    (ha : s.r A = .ofNat 32 v) (hr : l.length + (utf8 v).length ≤ src.length) :
    isa.Runs ok putUtf8 s 23 (At o₀ src i (l ++ utf8 v)) := by
  have lt : ∀ m, m < 2 ^ 32 → isa.test (.lti A m) s = decide (v < m) := by
    intro m hm; simp only [test, ha]; exact ofNat_lt hv hm
  have w : Writing o₀ src i l.length v l s := ⟨h.i, h.n, h.j, ha, h.input, h.tab, h.size, h.out, h.fresh⟩
  unfold utf8 at hr ⊢
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 22) <;> rw [lt _ (by decide)] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · simp only [hc, ite_true, List.length_cons, List.length_nil] at hr ⊢
    have a1 := toNat_ofNat (show l.length < 2 ^ 32 by omega)
    refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src i _) ?_) (by decide) (fun _ h => h)
    simp +decide only [Isa.Block, step, State.set, ok, true_and, h.j, a1, h.size, ha, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    constructor <;> simp +decide [h.i, h.n, h.input, h.tab, BitVec.ofNat_add]
    · exact h.out.push (narrow v)
    · exact fresh_push h.fresh _
  simp only [hc, ite_false] at hr ⊢
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 21) <;> rw [lt _ (by decide)] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · simp only [hc, ite_true, List.length_cons, List.length_nil] at hr ⊢
    refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src i _) ?_) (by decide) (fun _ h => h)
    refine Block.append (Block.append (Block.mono (block_lead hv rfl hn (by omega) w) fun u hu => ?_))
    refine Block.mono (block_last (by simp) hn (by simp; omega) hu) fun u hu => ?_
    simpa using block_advance (by simp) hu
  simp only [hc, ite_false] at hr ⊢
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 20) <;> rw [lt _ (by decide)] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · simp only [hc, ite_true, List.length_cons, List.length_nil] at hr ⊢
    refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src i _) ?_) (by decide) (fun _ h => h)
    refine Block.append (Block.append (Block.append (Block.mono (block_lead hv rfl hn (by omega) w) fun u hu => ?_)))
    refine Block.mono (block_trail hv (by simp) hn (by simp; omega) hu) fun u hu => ?_
    refine Block.mono (block_last (by simp) hn (by simp; omega) hu) fun u hu => ?_
    simpa using block_advance (by simp) hu
  simp only [hc, ite_false, List.length_cons, List.length_nil] at hr ⊢
  refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src i _) ?_) (by decide) (fun _ h => h)
  refine Block.append (Block.append (Block.append (Block.append (Block.mono (block_lead hv rfl hn (by omega) w) fun u hu => ?_))))
  refine Block.mono (block_trail hv (by simp) hn (by simp; omega) hu) fun u hu => ?_
  refine Block.mono (block_trail hv (by simp) hn (by simp; omega) hu) fun u hu => ?_
  refine Block.mono (block_last (by simp; rfl) hn (by show l.length + 3 < _; omega) hu) fun u hu => ?_
  simpa using block_advance (by simp) hu

/-! ### One escape or byte at a time -/

/-- The loop invariant: what is written plus what is still to come is the whole answer. -/
def Decoding (o₀ : Nat → Byte) (src : List Byte) (i : Nat) (s : State) : Prop :=
  ∃ l, At o₀ src i l s ∧ i ≤ src.length ∧ l.length ≤ i ∧ l ++ unesc (src.drop i) = unesc src

theorem utf8_length (v : Nat) : (utf8 v).length ≤ 4 ∧ (v < 65536 → (utf8 v).length ≤ 3) := by
  unfold utf8; repeat' split
  all_goals simp only [List.length_cons, List.length_nil]
  all_goals omega

/-- `T`, `B`, `C` and `A` are scratch. -/
theorem At.set (h : At o₀ src i l s) {q : Reg} (hq : q ≠ I ∧ q ≠ N ∧ q ≠ J) (v : BitVec 32) : At o₀ src i l (s.set q v) := by
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨by simp only [State.set, Ne.symm h1, ite_false, h.i], by simp only [State.set, Ne.symm h2, ite_false, h.n],
    by simp only [State.set, Ne.symm h3, ite_false, h.j], h.input, h.tab, h.size, h.out, h.fresh⟩

theorem At.skip (h : At o₀ src i l s) (m : Nat) : At o₀ src (i + m) l (step (.addi I m) s) :=
  ⟨by simp +decide only [step, State.set, ite_true, h.i, BitVec.ofNat_add], by simp +decide only [step, State.set, ite_false, h.n],
    by simp +decide only [step, State.set, ite_false, h.j], h.input, h.tab, h.size, h.out, h.fresh⟩

theorem set_get (s : State) (q : Reg) (v : BitVec 32) (x : Reg) : (s.set q v).r x = if x = q then v else s.r x := rfl

theorem unesc_nil : unesc [] = [] := by rw [unesc.eq_def]

theorem unesc_short {r : List Byte} (h : r.length < 4) : unesc (0x5C :: 0x75 :: r) = [] := by
  rw [unesc.eq_def]
  match r, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp only [ite_true]

theorem unesc_short_pair {a b c d : Byte} {r : List Byte} (h : 0xD800 ≤ quad a b c d ∧ quad a b c d < 0xDC00)
    (hr : r.length < 6) : unesc (0x5C :: 0x75 :: a :: b :: c :: d :: r) = [] := by
  rw [unesc.eq_def]
  match r, hr with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ =>
    simp only [h, and_self, ite_true]

theorem run_truncated (h : At o₀ src i l s) (hl : l.length ≤ src.length) (hu : l = unesc src) :
    isa.Runs ok truncated s 1 (Decoding o₀ src src.length) := by
  refine .block ?_
  simp only [Isa.Block, step, ok, true_and]
  refine ⟨l, ?_, Nat.le_refl _, hl, by rw [List.drop_length, unesc_nil, List.append_nil, hu]⟩
  constructor <;> simp +decide [State.set, h.n, h.j, h.input, h.tab, h.size]
  · exact h.out
  · exact h.fresh

theorem high_test {q : Nat} (hq : q < 65536) :
    decide (BitVec.ofNat 32 q - BitVec.ofNat 32 0xD800 < BitVec.ofNat 32 0x400) = decide (0xD800 ≤ q ∧ q < 0xDC00) := by
  have : (BitVec.ofNat 32 q - BitVec.ofNat 32 0xD800).toNat = (2 ^ 32 - 0xD800 + q) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, toNat_ofNat (by omega), toNat_ofNat (by omega)]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, BitVec.lt_def, this, toNat_ofNat (show 0x400 < 2 ^ 32 by decide)]
  omega

theorem drop4 {l : List Byte} {i : Nat} (h : i + 4 ≤ l.length) : l.drop i =
    l.getD i 0 :: l.getD (i + 1) 0 :: l.getD (i + 2) 0 :: l.getD (i + 3) 0 :: l.drop (i + 4) := by
  rw [drop_getD (show i < _ by omega), drop_getD (show i + 1 < _ by omega), drop_getD (show i + 1 + 1 < _ by omega),
    drop_getD (show i + 1 + 1 + 1 < _ by omega)]

set_option maxRecDepth 20000 in
theorem run_unicodeEscape (hn : src.length < 2 ^ 31) (hi : i ≤ src.length) (h : At o₀ src i l s) (hl : l.length + 2 ≤ i)
    (hu : l ++ unesc (0x5C :: 0x75 :: src.drop i) = unesc src) :
    isa.Runs ok unicodeEscape s 91 (fun u => ∃ i', i ≤ i' ∧ Decoding o₀ src i' u) := by
  have left : ∀ {j} {t : State} {q : Reg}, At o₀ src j l t → j ≤ src.length → q ≠ I ∧ q ≠ N ∧ q ≠ J →
      Isa.Block (M := isa) ok [.mov q N, .sub q I] t (fun u => At o₀ src j l u ∧ u.r q = .ofNat 32 (src.length - j) ∧
        ∀ x, x ≠ q → u.r x = t.r x) := by
    intro j t q ht hj hq
    refine ⟨trivial, trivial, (ht.set hq _).set hq _, ?_, fun x hx => by simp only [step, set_get, hx, ite_false]⟩
    simp only [step, set_get, ite_true, Ne.symm hq.1, ite_false, ht.n, ht.i]
    exact ofNat_sub hj
  refine .seq (n := 2) (m := 89) (.block (Block.mono (left (q := T) h hi (by decide)) ?_))
  rintro s₁ ⟨h₁, ht, _⟩
  have t1 : isa.test (.lti T 4) s₁ = decide (src.length - i < 4) := by
    simp only [test, ht]; exact ofNat_lt (by omega) (by decide)
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 88) <;> rw [t1] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · rw [unesc_short (by rw [List.length_drop]; exact hc), List.append_nil] at hu
    exact (run_truncated h₁ (by omega) hu).mono (by decide) fun u hu => ⟨_, hi, hu⟩
  have h4 : i + 4 ≤ src.length := by omega
  rw [drop4 h4] at hu
  have hq := quad_lt (src.getD i 0) (src.getD (i + 1) 0) (src.getD (i + 2) 0) (src.getD (i + 3) 0)
  -- the first four digits
  refine .seq (n := 28) (m := 60) (.block (Block.append (Block.mono (block_hexQuad (.inl rfl) hn h₁ h4) ?_)))
  rintro s₂ ⟨h₂, ha, _⟩
  refine ⟨trivial, trivial, trivial, ?_⟩
  have h₃ := ((h₂.set (q := B) (by decide) (.ofNat 32 0xD800)).set (q := T) (by decide) (s₂.r A)).set (q := T) (by decide)
    (s₂.r A - .ofNat 32 0xD800)
  have ha' : (((s₂.set B (.ofNat 32 0xD800)).set T (s₂.r A)).set T (s₂.r A - .ofNat 32 0xD800)).r A = s₂.r A := by
    simp +decide only [set_get, ite_false]
  have ht' : (((s₂.set B (.ofNat 32 0xD800)).set T (s₂.r A)).set T (s₂.r A - .ofNat 32 0xD800)).r T =
      s₂.r A - .ofNat 32 0xD800 := by simp +decide only [set_get, ite_true]
  have hstep : step (.sub T B) (step (.mov T A) (step (.li B 0xD800) s₂)) =
      ((s₂.set B (.ofNat 32 0xD800)).set T (s₂.r A)).set T (s₂.r A - .ofNat 32 0xD800) := by
    simp +decide only [step, set_get, ite_true, ite_false]
  show isa.Runs ok _ (step (.sub T B) (step (.mov T A) (step (.li B 0xD800) s₂))) 60 _
  rw [hstep]
  generalize ((s₂.set B (.ofNat 32 0xD800)).set T (s₂.r A)).set T (s₂.r A - .ofNat 32 0xD800) = s₃ at h₃ ha' ht'
  rw [ha] at ha' ht'
  generalize hqd : quad (src.getD i 0) (src.getD (i + 1) 0) (src.getD (i + 2) 0) (src.getD (i + 3) 0) = q at *
  have t2 : isa.test (.lti T 0x400) s₃ = decide (0xD800 ≤ q ∧ q < 0xDC00) := by
    simp only [test, ht']; exact high_test hq
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 59) <;> rw [t2] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · -- a high surrogate: the low one must follow
    have ht₃ : s₃.r T = .ofNat 32 (q - 0xD800) := by rw [ht']; exact ofNat_sub hc.1
    refine .seq (n := 2) (m := 57) (.block (Block.mono (left (q := C) h₃ h4 (by decide)) ?_))
    rintro s₄ ⟨h₄, hc₄, hf₄⟩
    have t3 : isa.test (.lti C 6) s₄ = decide (src.length - (i + 4) < 6) := by
      simp only [test, hc₄]; exact ofNat_lt (by omega) (by decide)
    refine .ite (fun hc' => ?_) (fun hc' => ?_) (n := 56) <;> rw [t3] at hc' <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc'
    · rw [unesc_short_pair (by rw [hqd]; exact hc) (by rw [List.length_drop]; exact hc'), List.append_nil] at hu
      exact (run_truncated h₄ (by omega) hu).mono (by decide) fun u hu => ⟨_, by omega, hu⟩
    have h10 : i + 4 + 2 + 4 ≤ src.length := by omega
    refine Isa.Runs.mono (Isa.Runs.seq (n := 31) (m := 23) ?_) (by decide) (fun _ h => h)
    refine .block ⟨trivial, Block.append (Block.mono (block_hexQuad (.inr rfl) hn (h₄.skip 2) h10) ?_)⟩
    rintro s₅ ⟨h₅, hb₅, hf₅⟩
    have hq' := quad_lt (src.getD (i + 4 + 2) 0) (src.getD (i + 4 + 2 + 1) 0) (src.getD (i + 4 + 2 + 2) 0) (src.getD (i + 4 + 2 + 3) 0)
    rw [drop_getD (show i + 4 < _ by omega), drop_getD (show i + 4 + 1 < _ by omega), drop4 (i := i + 4 + 1 + 1) (by omega),
      unesc_pair _ _ _ _ _ _ _ _ _ _ _ (by rw [hqd]; exact hc), hqd] at hu
    simp only [Nat.add_assoc, Nat.reduceAdd] at hu hq' hb₅ h₅ hf₅
    generalize quad (src.getD (i + 6) 0) (src.getD (i + 7) 0) (src.getD (i + 8) 0) (src.getD (i + 9) 0) = q' at *
    have ht₅ : s₅.r T = .ofNat 32 (q - 0xD800) := by
      rw [hf₅ T (by decide) (by decide) (by decide)]
      simp +decide only [step, set_get, ite_false]
      rw [hf₄ T (by decide), ht₃]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
    obtain ⟨v, hv'⟩ : ∃ v, v = (q - 0xD800) * 1024 + (q' + 0x2400) := ⟨_, rfl⟩
    have hv : v < 2 ^ 32 := by omega
    replace hu : l ++ (utf8 v ++ unesc (src.drop (i + 10))) = unesc src := by subst hv'; exact hu
    have h₆ := ((((h₅.set (q := A) (by decide) (s₅.r T)).set (q := A) (by decide) (s₅.r T <<< 10)).set (q := A) (by decide)
      (s₅.r T <<< 10 + s₅.r B)).set (q := B) (by decide) (.ofNat 32 0x2400)).set (q := A) (by decide)
      (s₅.r T <<< 10 + s₅.r B + .ofNat 32 0x2400)
    have hstep : step (.add A B) (step (.li B 0x2400) (step (.add A B) (step (.shl A 10) (step (.mov A T) s₅)))) =
        ((((s₅.set A (s₅.r T)).set A (s₅.r T <<< 10)).set A (s₅.r T <<< 10 + s₅.r B)).set B (.ofNat 32 0x2400)).set A
          (s₅.r T <<< 10 + s₅.r B + .ofNat 32 0x2400) := by
      simp +decide only [step, set_get, ite_true, ite_false]
    show isa.Runs ok _ (step (.add A B) (step (.li B 0x2400) (step (.add A B) (step (.shl A 10) (step (.mov A T) s₅))))) 23 _
    rw [hstep]
    have hA : s₅.r T <<< 10 + s₅.r B + BitVec.ofNat 32 0x2400 = .ofNat 32 v := by
      rw [ht₅, hb₅, hv']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    obtain ⟨len, _⟩ := utf8_length v
    refine (run_putUtf8 hv hn h₆ (by rw [set_get, ite_eq_left rfl, hA]) (by omega)).mono (Nat.le_refl _) fun u hu' => ?_
    refine ⟨i + 10, by omega, _, hu', by omega, by rw [List.length_append]; omega, ?_⟩
    rw [List.append_assoc]; exact hu
  · -- any other code point
    obtain ⟨_, len⟩ := utf8_length q
    have := len hq
    refine (run_putUtf8 (by omega) hn h₃ ha' (by omega)).mono (by decide) fun u hu' => ?_
    refine ⟨i + 4, by omega, _, hu', h4, by rw [List.length_append]; omega, ?_⟩
    rw [unesc_unicode _ _ _ _ _ (by rw [hqd]; exact hc), hqd] at hu
    rw [List.append_assoc]; exact hu

theorem block_fetch (hn : src.length < 2 ^ 31) (h : At o₀ src i l s) (hi : i < src.length) :
    Isa.Block (M := isa) ok [.ldsrc C I, .addi I 1] s (fun u => At o₀ src (i + 1) l u ∧
      u.r C = .ofNat 32 (src.getD i 0).toNat) := by
  have a1 := toNat_ofNat (show i < 2 ^ 32 by omega)
  refine ⟨by simp only [ok, h.i, h.input, a1]; exact hi, trivial, (h.set (q := C) (by decide) _).skip 1, ?_⟩
  simp +decide only [step, set_get, ite_false, ite_true, h.i, h.input, a1, byte_ofNat]

theorem block_put (hn : src.length < 2 ^ 31) (h : At o₀ src i l s) {b : Byte} (hb : s.r C = .ofNat 32 b.toNat)
    (hl : l.length < src.length) : Isa.Block (M := isa) ok [.stb J 0 C, .addi J 1] s (At o₀ src i (l ++ [b])) := by
  have a1 := toNat_ofNat (show l.length < 2 ^ 32 by omega)
  simp +decide only [Isa.Block, step, State.set, ok, true_and, h.j, a1, h.size, hb, Nat.add_zero]
  refine ⟨hl, ?_⟩
  constructor <;> simp +decide [h.i, h.n, h.input, h.tab, BitVec.ofNat_add]
  · refine h.out.push ?_
    have := b.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; omega
  · exact fresh_push h.fresh _

theorem byte_test {q : Reg} {b : Byte} {m : Nat} (hm : m < 256) (h : s.r q = .ofNat 32 b.toNat) :
    isa.test (.eqi q m) s = decide (b = .ofNat 8 m) := by
  have := b.isLt
  simp only [test, h]
  rw [ofNat_beq (by omega) (by omega), Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro e; exact (byte_eq e).symm
  · intro e; rw [e, toNat_byte hm]

theorem run_step (hn : src.length < 2 ^ 31) (h : Decoding o₀ src i s) (hi : i < src.length) :
    isa.Runs ok unescapeStep s 98 (fun u => ∃ i', i < i' ∧ Decoding o₀ src i' u) := by
  obtain ⟨l, h, _, hl, hu⟩ := h
  rw [drop_getD hi] at hu
  refine .seq (n := 2) (m := 96) (.block (Block.mono (block_fetch hn h hi) ?_))
  rintro s₁ ⟨h₁, hc₁⟩
  generalize src.getD i 0 = b at *
  refine .ite (fun hc => ?_) (fun hc => ?_) (n := 95) <;> rw [byte_test (by decide) hc₁] at hc <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · subst hc
    have t1 : isa.test (.lt I N) s₁ = decide (i + 1 < src.length) := by
      simp only [test, h₁.i, h₁.n]; exact ofNat_lt (by omega) (by omega)
    refine .ite (fun hc => ?_) (fun hc => ?_) (n := 94) <;> rw [t1] at hc <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · rw [drop_getD hc] at hu
      refine .seq (n := 2) (m := 92) (.block (Block.mono (block_fetch hn h₁ hc) ?_))
      rintro s₂ ⟨h₂, hc₂⟩
      generalize src.getD (i + 1) 0 = e at *
      refine .ite (fun hc' => ?_) (fun hc' => ?_) (n := 91) <;> rw [byte_test (by decide) hc₂] at hc' <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc'
      · subst hc'
        exact (run_unicodeEscape hn (by omega) h₂ (by omega) hu).mono (Nat.le_refl _)
          fun u ⟨i', a, b⟩ => ⟨i', by omega, b⟩
      · refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src (i + 1 + 1) (l ++ [escapeByte e])) ?_) (by decide : 3 ≤ 91) ?_
        · have a1 : (s₂.r C).toNat = e.toNat := by rw [hc₂, toNat_ofNat (by have := e.isLt; omega)]
          have hlen := unescapeTable_length
          refine ⟨by simp only [ok, a1, h₂.tab, hlen]; have := e.isLt; omega, ?_⟩
          refine block_put hn (h₂.set (q := C) (by decide) _) (b := escapeByte e) ?_ (by omega)
          simp only [set_get, ite_true, a1, h₂.tab, table_escape, byte_ofNat]
        · intro u hu'
          refine ⟨i + 1 + 1, by omega, _, hu', by omega, by rw [List.length_append]; simp; omega, ?_⟩
          rw [List.append_assoc]
          exact (congrArg (l ++ ·) (unesc_simple hc' _)).symm.trans hu
    · refine Isa.Runs.mono (Isa.Runs.block (Q := _) ?_) (Nat.zero_le _) (fun _ h => h)
      refine ⟨i + 1, by omega, l, h₁, by omega, by omega, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)] at hu ⊢
      rw [unesc_nil, ← hu, unesc.eq_def]; rfl
  · refine Isa.Runs.mono (Isa.Runs.block (Q := At o₀ src (i + 1) (l ++ [b])) (block_put hn h₁ hc₁ (by omega))) (by decide : 2 ≤ 95) ?_
    intro u hu'
    refine ⟨i + 1, by omega, _, hu', by omega, by rw [List.length_append]; simp; omega, ?_⟩
    rw [List.append_assoc]
    exact (congrArg (l ++ ·) (unesc_plain hc _)).symm.trans hu

/-- What the decoder expects of its caller. The output may be as long as the input. -/
structure UnescapePre (o₀ : Nat → Byte) (src : List Byte) (s : State) : Prop where
  input : s.src = src
  tab : s.tab = unescapeTable
  size : s.size = src.length
  n : s.r N = .ofNat 32 src.length
  out : s.out = o₀

/-- On any input at all the decoder stays in bounds and writes `unesc src`. -/
theorem unescape_runs (hn : src.length < 2 ^ 31) (h : UnescapePre o₀ src s) :
    isa.Runs ok unescape s (99 * src.length + 3) (fun u => u.r J = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt u.out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → u.out i = o₀ i) := by
  refine Isa.Runs.mono (n := 2 + ((98 + 1) * src.length + 1)) ?_ (by omega) (fun _ h => h)
  have start : Decoding o₀ src 0 (step (.li J 0) (step (.li I 0) s)) := by
    refine ⟨[], ?_, Nat.zero_le _, Nat.zero_le _, rfl⟩
    constructor <;> simp +decide [step, State.set, h.input, h.tab, h.size, h.n, BytesAt, h.out]
  refine .seq (.block ⟨trivial, trivial, ?_⟩)
  refine (Isa.Runs.loop (m := 98) (fun k u => ∃ i, Decoding o₀ src i u ∧ src.length - i ≤ k) ?_ ⟨0, start, Nat.le_refl _⟩).mono
    (Nat.le_refl _) ?_
  · rintro k u ⟨i, hd, hk⟩ ht
    have hi : i < src.length := by
      obtain ⟨l, a, b, _⟩ := hd
      simp only [test, a.i, a.n] at ht
      rw [ofNat_lt (by omega) (by omega)] at ht; simpa using ht
    refine (run_step hn hd hi).mono (Nat.le_refl _) fun v ⟨i', a, b⟩ => ⟨src.length - i', by omega, i', b, Nat.le_refl _⟩
  · rintro u ⟨k, ⟨i, ⟨l, a, b, c, d⟩, _⟩, ht⟩
    have hi : i = src.length := by
      simp only [test, a.i, a.n] at ht
      rw [ofNat_lt (by omega) (by omega)] at ht; simp at ht; omega
    subst hi
    rw [List.drop_length, unesc_nil, List.append_nil] at d
    subst d
    exact ⟨a.j, c, a.out, a.fresh⟩

end Core
end VJson
