import VJson.Core.Code
import VJson.Invariant

/-! The lookup tables hold exactly the transition function. -/

namespace VJson

theorem getD_ofFn {n : Nat} (f : Fin n → Byte) {i : Nat} (h : i < n) : (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h]; rfl

theorem parseTable_length : parseTable.length = 3136 := by unfold parseTable; exact List.length_ofFn

theorem parseTable_get {i : Nat} (h : i < 3136) : parseTable.getD i 0 =
    .ofNat 8 (if i < 256 then cls (.ofNat 8 i) else transition (i / 64) (i % 64)) := by
  unfold parseTable; exact getD_ofFn _ h

theorem cls_lt : ∀ b, cls b < 63 := by decide

theorem table_class (b : Byte) : parseTable.getD b.toNat 0 = .ofNat 8 (cls b) := by
  have := b.isLt
  rw [parseTable_get (by omega), ite_eq_left (by omega)]
  simp

/-- States never tell a byte from the representative of its class. -/
theorem delta_rep (s : St) (hs : s.live = true) : ∀ b, delta s (reps.getD (cls b) 0) = delta s b := by
  cases s <;> first | (cases hs; done) | decide

theorem enc_live {s : St} (hs : s.live = true) :
    4 ≤ s.enc ∧ s.enc < 49 ∧ allStates.getD (s.enc - 4) .reject = s := by
  cases s <;> first | (cases hs; done) | decide

theorem St.enc_le (s : St) : 4 ≤ s.enc ∧ s.enc ≤ 51 := by cases s <;> decide

theorem enc_dead {s : St} (hs : s.live = false) : 49 ≤ s.enc := by
  cases s <;> first | (cases hs; done) | decide

theorem table_row {s : St} (hs : s.live = true) {k : Nat} (hk : k < 64) :
    parseTable.getD (64 * s.enc + k) 0 = .ofNat 8 (transition s.enc k) := by
  obtain ⟨h1, h2, _⟩ := enc_live hs
  rw [parseTable_get (by omega), ite_eq_right (by omega), show (64 * s.enc + k) / 64 = s.enc by omega,
    show (64 * s.enc + k) % 64 = k by omega]

theorem table_delta {s : St} (hs : s.live = true) (b : Byte) :
    parseTable.getD (64 * s.enc + cls b) 0 = .ofNat 8 (code s (delta s b)) := by
  have h := cls_lt b
  rw [table_row hs (by omega)]
  unfold transition
  rw [ite_eq_right (by unfold endClass; omega), (enc_live hs).2.2, delta_rep s hs]

theorem table_end {s : St} (hs : s.live = true) :
    parseTable.getD (64 * s.enc + endClass) 0 = .ofNat 8 (deltaEnd s).enc := by
  rw [table_row hs (by decide)]
  unfold transition
  rw [ite_eq_left rfl, (enc_live hs).2.2]

end VJson
