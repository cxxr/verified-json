import VJson.Lexical

/-! What the string decoder computes, as a function on every byte string, and
    why that is the right answer for the inside of a valid JSON string. -/

namespace VJson

def escapeByte (b : Byte) : Byte := (simpleEscape b).getD 0
def hexNat (b : Byte) : Nat := (hexVal b).getD 0
def quad (a b c d : Byte) : Nat := 4096 * hexNat a + 256 * hexNat b + 16 * hexNat c + hexNat d

/-- Total on purpose. Truncated escapes end the output, and invalid ones
    produce unspecified bytes. The parser accepts neither. -/
def unesc : List Byte → List Byte
  | [] => []
  | b :: r =>
    if b = 0x5C then
      match r with
      | [] => []
      | e :: r =>
        if e = 0x75 then
          match r with
          | a :: b :: c :: d :: r =>
            let v := quad a b c d
            if 0xD800 ≤ v ∧ v < 0xDC00 then
              match r with
              | _ :: _ :: a :: b :: c :: d :: r => utf8 ((v - 0xD800) * 1024 + quad a b c d + 0x2400) ++ unesc r
              | _ => []
            else utf8 v ++ unesc r
          | _ => []
        else escapeByte e :: unesc r
    else b :: unesc r
termination_by s => s.length

theorem hexVal_lt : ∀ b, hexNat b < 16 := by decide

theorem quad_lt (a b c d : Byte) : quad a b c d < 65536 := by
  have := hexVal_lt a; have := hexVal_lt b; have := hexVal_lt c; have := hexVal_lt d
  unfold quad; omega

theorem hex4_quad {a b c d : Byte} {n : Nat} (h : hex4 a b c d = some n) : quad a b c d = n := by
  obtain ⟨ha, hb, hc, hd, rfl⟩ := hex4_eq.mp h
  have key : ∀ b, IsHex b → hexNat b = hv b := by decide
  simp only [quad, key a ha, key b hb, key c hc, key d hd]

theorem unesc_plain {b : Byte} (h : b ≠ 0x5C) (r : List Byte) : unesc (b :: r) = b :: unesc r := by
  rw [unesc.eq_def]; simp only [h, ite_false]

theorem unesc_append {w : List Byte} (h : ∀ b ∈ w, b ≠ 0x5C) (r : List Byte) : unesc (w ++ r) = w ++ unesc r := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append, unesc_plain (h b (by simp)), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

theorem not_backslash {n : Nat} (hn : n < 256) (h : n ≠ 92) : BitVec.ofNat 8 n ≠ 0x5C := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_byte hn] at this; exact h this

theorem utf8_no_backslash {c : Nat} (hs : IsScalar c) (h : c ≠ 0x5C) : ∀ b ∈ utf8 c, b ≠ 0x5C := by
  unfold IsScalar at hs
  unfold utf8
  repeat' split
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · exact not_backslash (by omega) h
  · exact ⟨not_backslash (by omega) (by omega), not_backslash (by omega) (by omega)⟩
  · exact ⟨not_backslash (by omega) (by omega), not_backslash (by omega) (by omega),
      not_backslash (by omega) (by omega)⟩
  · exact ⟨not_backslash (by omega) (by omega), not_backslash (by omega) (by omega),
      not_backslash (by omega) (by omega), not_backslash (by omega) (by omega)⟩

theorem unesc_simple {e : Byte} (h : e ≠ 0x75) (r : List Byte) :
    unesc (0x5C :: e :: r) = escapeByte e :: unesc r := by
  rw [unesc.eq_def]; simp only [h, ite_true, ite_false]

theorem unesc_unicode (a b c d : Byte) (r : List Byte) (h : ¬ (0xD800 ≤ quad a b c d ∧ quad a b c d < 0xDC00)) :
    unesc (0x5C :: 0x75 :: a :: b :: c :: d :: r) = utf8 (quad a b c d) ++ unesc r := by
  rw [unesc.eq_def]; simp only [h, ite_true, ite_false]

theorem unesc_pair (a b c d x y a' b' c' d' : Byte) (r : List Byte)
    (h : 0xD800 ≤ quad a b c d ∧ quad a b c d < 0xDC00) :
    unesc (0x5C :: 0x75 :: a :: b :: c :: d :: x :: y :: a' :: b' :: c' :: d' :: r) =
      utf8 ((quad a b c d - 0xD800) * 1024 + quad a' b' c' d' + 0x2400) ++ unesc r := by
  rw [unesc.eq_def]; simp only [h, and_self, ite_true]

/-- On the inside of a valid string the decoder produces the text the spec says it stands for. -/
theorem unesc_chars {s d : List Byte} (h : Chars s d) : unesc s = d := by
  induction h with
  | nil => rw [unesc.eq_def]
  | plain h1 _ _ h4 _ ih => rw [unesc_append (utf8_no_backslash h1 h4), ih]
  | @escape e v s d h _ ih =>
    have hu : e ≠ 0x75 := by rintro rfl; cases h
    have hv : escapeByte e = v := by simp [escapeByte, h]
    exact (unesc_simple hu s).trans (by rw [hv, ih])
  | @unicode h₁ h₂ h₃ h₄ c s d h hs _ ih =>
    have hq := hex4_quad h
    refine (unesc_unicode h₁ h₂ h₃ h₄ s ?_).trans (by rw [hq, ih])
    unfold IsScalar at hs; omega
  | @pair h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ hi lo s d h h1 h2 h' h3 h4 _ ih =>
    have hq := hex4_quad h
    have hq' := hex4_quad h'
    refine (unesc_pair h₁ h₂ h₃ h₄ _ _ l₁ l₂ l₃ l₄ s (by omega)).trans ?_
    rw [hq, hq', ih]
    have : (hi - 0xD800) * 1024 + lo + 0x2400 = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) := by omega
    rw [this]

end VJson
