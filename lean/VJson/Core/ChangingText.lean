import VJson.Core.Changing

/-! The string decoder when the input changes while it runs: it stays in bounds,
    writes no more than the input is long, and nothing after what it reports. -/

namespace VJson

/-- What the decoder still promises, for the portable program's memory. -/
def DecodedInRange (n : Nat) (m₀ m : Nat → Byte) (r : BitVec 32) : Prop := r.toNat ≤ n ∧ ∀ i, r.toNat ≤ i → m i = m₀ i

namespace Core
open Instr Cond
open Strict (append_always quiet_always)

variable {o₀ : Nat → Byte} {n i m : Nat} {s : State}

/-- `i` bytes read and `m` written, in an input of `n` bytes. -/
def AtC (o₀ : Nat → Byte) (n i m : Nat) (s : State) : Prop := ∃ l, l.length = m ∧ At o₀ s.src i l s ∧ s.src.length = n

theorem atC_blind : Blind (AtC o₀ n i m) := fun _ b hb ⟨l, h, h', hn⟩ =>
  ⟨l, h, ⟨h'.i, by show _ = BitVec.ofNat 32 b.length; rw [hb]; exact h'.n, h'.j, rfl, h'.tab, by show _ = b.length; rw [hb]; exact h'.size, h'.out, h'.fresh⟩, hb.trans hn⟩

theorem At.atC {src l : List Byte} (h : At o₀ src i l s) : AtC o₀ src.length i l.length s := by
  have := h.input; subst this; exact ⟨l, rfl, h, rfl⟩

theorem AtC.set (h : AtC o₀ n i m s) {q : Reg} (hq : q ≠ I ∧ q ≠ N ∧ q ≠ J) (v : BitVec 32) : AtC o₀ n i m (s.set q v) := by
  obtain ⟨l, h1, h2, h3⟩ := h; exact ⟨l, h1, h2.set hq v, h3⟩

theorem fetch_always (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (hi : i < n) :
    Always (.block [.ldsrc C I, .addi I 1]) s 2 (fun u => AtC o₀ n (i + 1) m u ∧ ∃ b : Byte, u.r C = .ofNat 32 b.toNat) :=
  Always.once (fun b hb => by
    obtain ⟨l, rfl, h, h2⟩ := atC_blind s b hb h
    replace h2 : (s.withSrc b).src.length = n := h2
    refine .block (Block.mono (block_fetch (by omega) h (by omega)) fun u ⟨h1, h3⟩ => ⟨?_, _, h3⟩)
    have := h1.atC; rwa [h2] at this) rfl (AndBlind' atC_blind fun _ _ _ h => h)
where
  AndBlind' {P Q : State → Prop} (hp : Blind P) (hq : Blind Q) : Blind (fun u => P u ∧ Q u) := fun s l hl h => ⟨hp s l hl h.1, hq s l hl h.2⟩

theorem hexDigit_always {d : Reg} (hd : d = A ∨ d = B) (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (hi : i < n) {v k : Nat} (hv : s.r d = .ofNat 32 v) (hk : v < k) :
    Always (.block (hexDigit d)) s 6 (fun u => AtC o₀ n (i + 1) m u ∧ ∃ v', v' < 16 * k ∧ u.r d = .ofNat 32 v') := by
  refine Always.once (fun b hb => ?_) rfl (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩)
  obtain ⟨l, rfl, h, h2⟩ := atC_blind s b hb h
  replace h2 : (s.withSrc b).src.length = n := h2
  refine .block (Block.mono (block_hexDigit hd (v := v) (by omega) h (by omega) hv) fun u ⟨h1, h3, _⟩ => ⟨?_, _, ?_, h3⟩)
  · have := h1.atC; rwa [h2] at this
  · have := hexVal_lt ((s.withSrc b).src.getD i 0); omega

theorem hexQuad_always {d : Reg} (hd : d = A ∨ d = B) (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (hi : i + 4 ≤ n) :
    Always (.block (hexQuad d)) s 25 (fun u => AtC o₀ n (i + 4) m u ∧ ∃ v', v' < 65536 ∧ u.r d = .ofNat 32 v') := by
  have hq : d ≠ I ∧ d ≠ N ∧ d ≠ J := by rcases hd with rfl | rfl <;> decide
  refine append_always [.li d 0] _ (n := 1) (m := 24) (Isa.Always.mono (quiet_always [.li d 0] (Q := fun u => AtC o₀ n i m u ∧ u.r d = .ofNat 32 0) ⟨trivial, h.set hq _, set_same _ _ _⟩ rfl
    (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _)) (Nat.le_refl _) fun u ⟨u1, u2⟩ => ?_)
  refine append_always (hexDigit d ++ hexDigit d ++ hexDigit d) (hexDigit d) (n := 18) (m := 6) (append_always (hexDigit d ++ hexDigit d) (hexDigit d) (n := 12) (m := 6) (append_always (hexDigit d) (hexDigit d) (n := 6) (m := 6)
    ((hexDigit_always hd hn u1 (by omega) u2 (k := 1) (by decide)).mono (Nat.le_refl _) fun u ⟨u1, v1, h1, u2⟩ => ?_)))
  refine (hexDigit_always hd hn u1 (by omega) u2 h1).mono (Nat.le_refl _) fun u ⟨u1, v1, h1, u2⟩ => ?_
  refine (hexDigit_always hd hn u1 (by omega) u2 h1).mono (Nat.le_refl _) fun u ⟨u1, v1, h1, u2⟩ => ?_
  exact hexDigit_always hd hn u1 (by omega) u2 h1

/-- Some bytes further on, with no more written than read. -/
def Onward (o₀ : Nat → Byte) (n i : Nat) (u : State) : Prop := ∃ j m, i ≤ j ∧ j ≤ n ∧ m ≤ j ∧ AtC o₀ n j m u
theorem onward_blind : Blind (Onward o₀ n i) := fun s b hb ⟨j, m, h1, h2, h3, h⟩ => ⟨j, m, h1, h2, h3, atC_blind s b hb h⟩

theorem put_always {v : Nat} (hv : v < 2 ^ 32) (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (ha : s.r A = .ofNat 32 v) (hr : m + (utf8 v).length ≤ i) (hi : i ≤ n) :
    Always putUtf8 s 23 (Onward o₀ n i) := by
  obtain ⟨l, rfl, h, rfl⟩ := h
  refine Always.quiet ((run_putUtf8 hv hn h ha (by omega)).mono (Nat.le_refl _) fun u hu => ?_) (by decide) onward_blind
  exact ⟨i, _, Nat.le_refl _, hi, by rw [List.length_append]; omega, hu.atC⟩

theorem truncated_always (h : AtC o₀ n i m s) (hm : m ≤ n) (hi : i ≤ n) : Always truncated s 1 (Onward o₀ n i) := by
  obtain ⟨l, rfl, h, rfl⟩ := h
  refine quiet_always [.mov I N] (Q := Onward o₀ s.src.length i) ⟨trivial, s.src.length, l.length, hi, Nat.le_refl _, hm, l, rfl, ?_, rfl⟩ rfl onward_blind (Nat.le_refl _)
  constructor <;> simp +decide [step, State.set, h.n, h.j, h.tab, h.size]
  · exact h.out
  · exact h.fresh

/-- `q := N - I` -/
theorem left_always {q : Reg} (hq : q ≠ I ∧ q ≠ N ∧ q ≠ J) (h : AtC o₀ n i m s) (hi : i ≤ n) :
    Always (.block [.mov q N, .sub q I]) s 2 (fun u => AtC o₀ n i m u ∧ u.r q = .ofNat 32 (n - i)) := by
  refine quiet_always [.mov q N, .sub q I] (Q := fun u => AtC o₀ n i m u ∧ u.r q = .ofNat 32 (n - i)) ⟨trivial, trivial, (h.set hq _).set hq _, ?_⟩ rfl (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _)
  obtain ⟨l, _, h, rfl⟩ := h
  simp only [step, set_get, ite_true, Ne.symm hq.1, ite_false, h.n, h.i]
  exact ofNat_sub hi

set_option maxRecDepth 20000 in
theorem unicodeEscape_always (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (hm : m + 2 ≤ i) (hi : i ≤ n) : Always unicodeEscape s 95 (Onward o₀ n i) := by
  have up : ∀ {j u}, i ≤ j → Onward o₀ n j u → Onward o₀ n i u := fun h ⟨j, m, h1, h2, h3, h4⟩ => ⟨j, m, by omega, h2, h3, h4⟩
  refine Isa.Always.mono (n := 2 + 87) ?_ (by decide) fun _ h => h
  refine .seq ((left_always (q := T) (by decide) h hi).mono (Nat.le_refl _) fun u ⟨u1, u2⟩ => ?_)
  refine .ite (fun _ => (truncated_always u1 (by omega) hi).mono (by decide) fun _ h => h) (fun hc => ?_) (n := 86)
  rw [show isa.test (.lti T 4) u = decide (n - i < 4) by simp only [test, u2]; exact ofNat_lt (by omega) (by decide), decide_eq_false_iff_not] at hc
  -- the first four digits
  refine .seq (n := 28) (m := 58) ((append_always (hexQuad A) [li B 0xD800, mov T A, sub T B] (n := 25) (m := 3) ((hexQuad_always (.inl rfl) hn u1 (by omega)).mono (Nat.le_refl _) fun v ⟨v1, q, hq, v2⟩ => ?_)).mono (Nat.le_refl _)
    fun v (hv : AtC o₀ n (i + 4) m v ∧ ∃ q < 65536, v.r A = .ofNat 32 q ∧ v.r T = .ofNat 32 q - .ofNat 32 0xD800) => ?_)
  · refine quiet_always [li B 0xD800, mov T A, sub T B] (Q := fun v => AtC o₀ n (i + 4) m v ∧ ∃ q < 65536, v.r A = .ofNat 32 q ∧ v.r T = .ofNat 32 q - .ofNat 32 0xD800) ⟨trivial, trivial, trivial, ((v1.set (by decide) _).set (by decide) _).set (by decide) _, q, hq, ?_, ?_⟩ rfl
      (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _) <;> simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, v2]
  obtain ⟨v1, q, hq, v2, v3⟩ := hv
  refine .ite (fun hc => ?_) (fun _ => ?_) (n := 57)
  · rw [show isa.test (.lti T 0x400) v = _ by simp only [test, v3]; exact high_test hq, decide_eq_true_eq] at hc
    have v4 : v.r T = .ofNat 32 (q - 0xD800) := by rw [v3]; exact ofNat_sub hc.1
    refine .seq (n := 2) (m := 55) ((Always.same [C] [] false (left_always (q := C) (by decide) v1 (by omega)) (by decide)).mono (Nat.le_refl _) fun w ⟨⟨w1, w2⟩, k⟩ => ?_)
    refine .ite (fun _ => (truncated_always w1 (by omega) (by omega)).mono (by decide) fun _ h => up (by omega) h) (fun hc' => ?_) (n := 54)
    rw [show isa.test (.lti C 6) w = decide (n - (i + 4) < 6) by simp only [test, w2]; exact ofNat_lt (by omega) (by decide), decide_eq_false_iff_not] at hc'
    have w4 : w.r T = .ofNat 32 (q - 0xD800) := (k.r T rfl).trans v4
    refine .seq (n := 31) (m := 23) (Isa.Always.mono (P := fun x => AtC o₀ n (i + 10) m x ∧ ∃ v < 2 ^ 32, x.r A = .ofNat 32 v) (append_always [.addi I 2] _ (n := 1) (m := 30) (Isa.Always.mono (quiet_always [.addi I 2]
      (Q := fun x => AtC o₀ n (i + 6) m x ∧ x.r T = .ofNat 32 (q - 0xD800)) ⟨trivial, ?_, ?_⟩ rfl (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _)) (Nat.le_refl _) fun x ⟨x1, x2⟩ => ?_)) (Nat.le_refl _)
      fun x ⟨x1, v, hv, x2⟩ => ?_)
    · obtain ⟨l, h1, h2, h3⟩ := w1; exact ⟨l, h1, h2.skip 2, h3⟩
    · simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte]; exact w4
    · refine append_always (hexQuad B) [mov A T, shl A 10, add A B, li B 0x2400, add A B] (n := 25) (m := 5)
        ((Always.same [B, I, C] [] false (hexQuad_always (.inr rfl) hn x1 (by omega)) (by decide)).mono (Nat.le_refl _) fun y ⟨⟨y1, q', hq', y2⟩, ky⟩ => ?_)
      have y3 : y.r T = .ofNat 32 (q - 0xD800) := (ky.r T rfl).trans x2
      refine quiet_always [mov A T, shl A 10, add A B, li B 0x2400, add A B] (Q := fun x => AtC o₀ n (i + 10) m x ∧ ∃ v < 2 ^ 32, x.r A = .ofNat 32 v) ⟨trivial, trivial, trivial, trivial, trivial,
        ((((y1.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _, (q - 0xD800) * 1024 + q' + 0x2400, by omega, ?_⟩ rfl
        (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _)
      simp +decide only [step, State.set, Fin.isValue, Fin.reduceEq, reduceIte, y2, y3]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · exact (put_always hv hn x1 x2 (by have := (utf8_length v).1; omega) (by omega)).mono (Nat.le_refl _) fun _ h => up (by omega) h
  · exact (put_always (by omega) hn v1 v2 (by have := (utf8_length q).2 hq; omega) (by omega)).mono (by omega) fun _ h => up (by omega) h

theorem unescapeStep_always (hn : n < 2 ^ 31) (h : AtC o₀ n i m s) (hm : m ≤ i) (hi : i < n) : Always unescapeStep s 103 (Onward o₀ n (i + 1)) := by
  have put : ∀ {j m : Nat} {u : State} {b : Byte}, AtC o₀ n j m u → u.r C = .ofNat 32 b.toNat → m < j → i + 1 ≤ j → j ≤ n → Always (.block [stb J 0 C, addi J 1]) u 2 (Onward o₀ n (i + 1)) := by
    rintro j m u b ⟨l, rfl, h', hl⟩ hb h1 h2 h3
    refine quiet_always [stb J 0 C, addi J 1] (Q := Onward o₀ n (i + 1)) (Block.mono (block_put (by omega) h' hb (by omega)) fun v hv => ?_) rfl onward_blind (Nat.le_refl _)
    exact ⟨j, _, h2, h3, by simp; omega, hl ▸ hv.atC⟩
  refine .seq (n := 2) (m := 101) ((fetch_always hn h hi).mono (Nat.le_refl _) fun u ⟨u1, b, u2⟩ => ?_)
  refine .ite (fun _ => .ite (fun hc => ?_) (fun _ => .nil ⟨i + 1, m, Nat.le_refl _, by omega, by omega, u1⟩) (n := 99)) (fun _ => (put u1 u2 (by omega) (Nat.le_refl _) (by omega)).mono (by omega) fun _ h => h) (n := 100)
  have hlt : i + 1 < n := by
    obtain ⟨l, _, h', h''⟩ := u1
    simp only [test, h'.i, h'.n] at hc; rw [ofNat_lt (by omega) (by omega)] at hc; simp only [decide_eq_true_eq] at hc; omega
  refine .seq (n := 2) (m := 97) ((fetch_always hn u1 hlt).mono (Nat.le_refl _) fun v ⟨v1, e, v2⟩ => ?_)
  refine .ite (fun _ => (unicodeEscape_always hn v1 (by omega) (by omega)).mono (by omega) fun _ ⟨j, m, h1, h2, h3, h4⟩ => ⟨j, m, by omega, h2, h3, h4⟩) (fun _ => ?_) (n := 96)
  refine Isa.Always.mono (append_always [.ldtab C C] [stb J 0 C, addi J 1] (n := 1) (m := 2) (Isa.Always.mono (quiet_always [.ldtab C C] (Q := fun u => AtC o₀ n (i + 1 + 1) m u ∧ ∃ b : Byte, u.r C = .ofNat 32 b.toNat)
    ⟨?_, v1.set (by decide) _, v.tab.getD (v.r C).toNat 0, ?_⟩ rfl (fun s b hb ⟨h, h'⟩ => ⟨atC_blind s b hb h, h'⟩) (Nat.le_refl _)) (Nat.le_refl _) fun w ⟨w1, b, w2⟩ => put w1 w2 (by omega) (by omega) (by omega))) (by decide) fun _ h => h
  · obtain ⟨l, _, h, _⟩ := v1
    have := e.isLt
    show (v.r C).toNat < v.tab.length
    rw [v2, toNat_ofNat (by omega), h.tab, unescapeTable_length]; omega
  · simp only [step, set_get, ite_true]; exact byte_ofNat _

/-- **The string decoder, whatever happens to the input.** -/
theorem unescape_always (hn : n < 2 ^ 31) (hs : s.src.length = n) (h : UnescapePre o₀ s.src s) :
    Always unescape s (104 * n + 3) (fun u => DecodedInRange n o₀ u.out (u.r J)) := by
  refine Isa.Always.mono (n := 2 + ((103 + 1) * n + 1)) ?_ (by omega) fun _ h => h
  refine .seq (Isa.Always.mono (quiet_always [li I 0, li J 0] (Q := AtC o₀ n 0 0) ⟨trivial, trivial, [], rfl, ?_, hs⟩ rfl atC_blind (Nat.le_refl _)) (Nat.le_refl _) fun u hu => ?_)
  · constructor <;> simp +decide [step, State.set, h.tab, h.size, h.n, BytesAt, h.out]
  have ht : ∀ {i m : Nat} {u : State}, AtC o₀ n i m u → i ≤ n → isa.test (.lt I N) u = decide (i < n) := by
    rintro i m u ⟨l, _, h, rfl⟩ hi; simp only [test, h.i, h.n]; exact ofNat_lt (by omega) (by omega)
  refine Isa.Always.mono (Isa.Always.loop (M := isa) (fun k u => ∃ i m, i ≤ n ∧ m ≤ i ∧ AtC o₀ n i m u ∧ n - i ≤ k) ?_ ?_ ⟨0, 0, Nat.zero_le _, Nat.le_refl _, hu, Nat.le_refl _⟩) (Nat.le_refl _) ?_
  · rintro k u ⟨i, m, h1, _, h2, h3⟩ hc; rw [ht h2 h1, decide_eq_true_eq] at hc; omega
  · rintro k u ⟨i, m, h1, h2, h3, h4⟩ hc
    rw [ht h3 h1, decide_eq_true_eq] at hc
    refine (unescapeStep_always hn h3 h2 hc).mono (Nat.le_refl _) fun v ⟨j, m', a1, a2, a3, a4⟩ => ⟨n - j, by omega, j, m', a2, a3, a4, Nat.le_refl _⟩
  · rintro u ⟨k, ⟨i, m, h1, h2, ⟨l, rfl, h3, h5⟩, _⟩, _⟩
    have e : (u.r J).toNat = l.length := by rw [h3.j]; exact toNat_ofNat (by omega)
    exact ⟨by rw [e]; omega, fun x hx => h3.fresh x (by rw [e] at hx; exact hx)⟩

end Core
end VJson
