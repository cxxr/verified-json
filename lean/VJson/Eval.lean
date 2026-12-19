import VJson.Machine

/-! An interpreter for structured programs, proven to agree with `Exec`. The
    model tests run it against real processors, so what they test is the
    semantics the theorems use. -/

namespace VJson.Isa

variable (M : Isa) (ok : M.Instr → M.State → Bool)

def evalBlock : List M.Instr → M.State → Option (M.State × Nat)
  | [], s => some (s, 0)
  | i :: is, s => if ok i s then (evalBlock is (M.step i s)).map fun (u, c) => (u, c + 1) else none

/-- Run `p` from `s`. `none` if a permission is missing or `fuel` nested loop turns were not enough. -/
def eval : Nat → Prog M.Instr M.Cond → M.State → Option (M.State × Nat)
  | _, .block is, s => evalBlock M ok is s
  | f, .seq p q, s => do
      let (u, a) ← eval f p s
      let (v, b) ← eval f q u
      pure (v, a + b)
  | f, .ite c p q, s => do
      let (u, n) ← if M.test c s then eval f p s else eval f q s
      pure (u, n + 1)
  | 0, .while _ _, _ => none
  | f + 1, .while c b, s =>
      if M.test c s then do
        let (u, m) ← eval f b s
        let (v, n) ← eval f (.while c b) u
        pure (v, m + n + 1)
      else some (s, 1)
termination_by f p => (f, sizeOf p)

variable {M ok}

theorem evalBlock_sound {is : List M.Instr} {s u : M.State} {c : Nat} (h : evalBlock M ok is s = some (u, c)) :
    M.Exec (fun i s => ok i s = true) (.block is) s u c := by
  induction is generalizing s c with
  | nil => simp only [evalBlock, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cons i is ih =>
    simp only [evalBlock] at h
    split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨v, d⟩, e, hv⟩ := h
      simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      exact .cons (by assumption) (ih e)
    · cases h

/-- Whatever the interpreter computes is an execution. -/
theorem eval_sound {f : Nat} {p : Prog M.Instr M.Cond} {s u : M.State} {c : Nat} (h : eval M ok f p s = some (u, c)) :
    M.Exec (fun i s => ok i s = true) p s u c := by
  induction f, p, s using eval.induct M generalizing u c with
  | case1 f is s => rw [eval] at h; exact evalBlock_sound h
  | case2 f p q s ihp ihq =>
    rw [eval] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨v, a, e, w, b, e', rfl, rfl⟩ := h
    exact .seq (ihp e) (ihq _ e')
  | case3 f t p q s ht ih =>
    rw [eval, ite_eq_left ht] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨v, a, e, rfl, rfl⟩ := h
    exact .iteT ht (ih e)
  | case4 f t p q s ht ih =>
    rw [eval, ite_eq_right ht] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨v, a, e, rfl, rfl⟩ := h
    exact .iteF (by simpa using ht) (ih e)
  | case5 => rw [eval] at h; cases h
  | case6 f t b s ht ihb ihw =>
    rw [eval, ite_eq_left ht] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨v, a, e, w, d, e', rfl, rfl⟩ := h
    exact .whileT ht (ihb e) (ihw _ e')
  | case7 f t b s ht =>
    rw [eval, ite_eq_right ht] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .whileF (by simpa using ht)

/-- More fuel never changes an answer. -/
theorem eval_mono {f : Nat} {p : Prog M.Instr M.Cond} {s : M.State} {r : M.State × Nat} (h : eval M ok f p s = some r) :
    ∀ g ≥ f, eval M ok g p s = some r := by
  induction f, p, s using eval.induct M generalizing r with
  | case1 f is s => intro g _; rw [eval] at h ⊢; exact h
  | case2 f p q s ihp ihq =>
    intro g hg
    rw [eval] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, e, w, e', h⟩ := h
    exact ⟨v, ihp e g hg, w, ihq _ e' g hg, h⟩
  | case3 f t p q s ht ih =>
    intro g hg
    rw [eval, ite_eq_left ht] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, e, h⟩ := h
    exact ⟨v, ih e g hg, h⟩
  | case4 f t p q s ht ih =>
    intro g hg
    rw [eval, ite_eq_right ht] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, e, h⟩ := h
    exact ⟨v, ih e g hg, h⟩
  | case5 => rw [eval] at h; cases h
  | case6 f t b s ht ihb ihw =>
    intro g hg
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [eval, ite_eq_left ht] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, e, w, e', h⟩ := h
    exact ⟨v, ihb e g (by omega), w, ihw _ e' g (by omega), h⟩
  | case7 f t b s ht =>
    intro g hg
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [eval, ite_eq_right ht] at h ⊢
    exact h

/-- Every execution is what the interpreter computes, given enough fuel. -/
theorem eval_complete {p : Prog M.Instr M.Cond} {s u : M.State} {c : Nat}
    (h : M.Exec (fun i s => ok i s = true) p s u c) : ∃ f, eval M ok f p s = some (u, c) := by
  induction h with
  | nil => exact ⟨0, by rw [eval]; rfl⟩
  | @cons i is s _ _ hi _ ih =>
    obtain ⟨f, e⟩ := ih
    refine ⟨f, ?_⟩
    rw [eval] at e ⊢
    simp only [evalBlock, hi, ite_true, e, Option.map_some]
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨f, e⟩ := ih₁; obtain ⟨g, e'⟩ := ih₂
    refine ⟨max f g, ?_⟩
    rw [eval]
    simp only [eval_mono e _ (Nat.le_max_left f g), eval_mono e' _ (Nat.le_max_right f g), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | iteT hc _ ih =>
    obtain ⟨f, e⟩ := ih
    refine ⟨f, ?_⟩
    rw [eval, ite_eq_left hc]
    simp only [e, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | iteF hc _ ih =>
    obtain ⟨f, e⟩ := ih
    refine ⟨f, ?_⟩
    rw [eval, ite_eq_right (by simpa using hc)]
    simp only [e, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | whileF hc => exact ⟨1, by rw [eval, ite_eq_right (by simpa using hc)]⟩
  | whileT hc _ _ ih₁ ih₂ =>
    obtain ⟨f, e⟩ := ih₁; obtain ⟨g, e'⟩ := ih₂
    refine ⟨max f g + 1, ?_⟩
    rw [eval, ite_eq_left hc]
    simp only [eval_mono e _ (Nat.le_max_left f g), eval_mono e' _ (Nat.le_max_right f g), Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end VJson.Isa
