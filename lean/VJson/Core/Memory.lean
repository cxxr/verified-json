import VJson.Core.Isa

/-! Reading back what was written. -/

namespace VJson

theorem rd32_eq {m m' : Nat → Byte} {a b : Nat} (h : ∀ i < 4, m (a + i) = m' (b + i)) : rd32 m a = rd32 m' b := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [rd32, h0, h1, h2, h3]

theorem rd32_wr32 (m : Nat → Byte) (a : Nat) (v : BitVec 32) : rd32 (wr32 m a v) a = v := by
  have e : rd32 (wr32 m a v) a =
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 := by
    simp [rd32, wr32]
  rw [e]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat' split
  all_goals (rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega)

theorem wr32_other {m : Nat → Byte} {a x : Nat} (v : BitVec 32) (h : x < a ∨ a + 4 ≤ x) : wr32 m a v x = m x := by
  simp only [wr32]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rd32_wr32_ne {m : Nat → Byte} {a b : Nat} (v : BitVec 32) (h : b + 4 ≤ a ∨ a + 4 ≤ b) :
    rd32 (wr32 m a v) b = rd32 m b :=
  rd32_eq fun i hi => wr32_other v (by omega)

end VJson
