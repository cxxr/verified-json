import VJson.Disturb

/-! Translation keeps programs safe while the environment interferes. -/

namespace VJson.Lowering
open Isa
variable {M N : Isa} {T : Lowering M N}

/-- What has to be shown about each instruction and condition. `R` says nothing
    about the part of the state that can change, so the environment on either
    side cannot break it. -/
structure SoundD (T : Lowering M N) (okM : M.Instr → M.State → Prop) (okN : N.Instr → N.State → Prop) (DM : M.State → M.State → Prop) (DN : N.State → N.State → Prop)
    (R : M.State → N.State → Prop) (f : M.Instr → Bool) (κ : Nat) : Prop where
  instr : ∀ i s t, f i = true → (∀ s', DM s s' → okM i s') → R s t → ∀ {Q K m}, (∀ s' t', DM s s' → R (M.step i s') t' → Safe N okN DN Q m K t') →
    Safe N okN DN Q (κ + m) (.block (T.instr i) :: K) t
  /-- the test after its preparation, which leaves one step to spare for the branch -/
  cond : ∀ c s t, R s t → ∀ {Q K m}, (∀ t', R s t' → N.test (T.cond c).2 t' = M.test c s → Safe N okN DN Q m K t') →
    ∃ k, k + 1 ≤ κ ∧ Safe N okN DN Q (k + m) (.block (T.cond c).1 :: K) t

variable {okM : M.Instr → M.State → Prop} {okN : N.Instr → N.State → Prop} {DM : M.State → M.State → Prop} {DN : N.State → N.State → Prop}
  {R : M.State → N.State → Prop} {f : M.Instr → Bool} {κ : Nat}

private theorem step_cost {κ k n : Nat} (h : k + 1 ≤ κ) : k + (κ * n + 1) ≤ κ * (n + 1) := by rw [Nat.mul_add]; omega

theorem SoundD.safe (S : SoundD T okM okN DM DN R f κ) {Q : M.State → Prop} {Q' : N.State → Prop} (hq : ∀ s t, Q s → R s t → Q' t) {n : Nat} {k : List (Prog M.Instr M.Cond)} {s : M.State}
    (h : Safe M okM DM Q n k s) (hk : k.all (fun p => p.all f (fun _ => true)) = true) : ∀ {t : N.State}, R s t → Safe N okN DN Q' (κ * n) (k.map T.prog) t := by
  induction h with
  | done h => intro t ht; exact .done (hq _ _ h ht)
  | nil _ ih => intro t ht; exact .nil (ih (by simpa [Prog.all] using hk) ht)
  | instr a _ ih =>
    intro t ht
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ih
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    simp only [List.map_cons, prog, List.flatMap_cons]
    exact .blocks (S.instr _ _ _ hk.1.1 a ht fun s' t' hs ht' => ih s' hs ⟨hk.1.2, hk.2⟩ ht')
  | seq _ ih => intro t ht; exact .seq (ih (by simpa [Prog.all, Bool.and_assoc] using hk) ht)
  | @ite n c p q k s _ ih =>
    intro t ht
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk
    obtain ⟨j, hj, H⟩ := S.cond c s t ht (Q := Q') (K := .ite (T.cond c).2 (T.prog p) (T.prog q) :: k.map T.prog) (m := κ * n + 1) (fun t' h1 h2 => .ite (by
      have := ih (by simp only [List.all_cons, Bool.and_eq_true]; exact ⟨by split; exact hk.1.1.2; exact hk.1.2, hk.2⟩) h1
      rw [h2]; cases h : M.test c s <;> simpa [h] using this))
    refine (?_ : Safe N okN DN Q' (j + (κ * n + 1)) _ t).mono (step_cost hj) fun _ h => h
    simp only [List.map_cons, prog]
    split
    · rename_i e; rw [e] at H; cases H with | nil H => exact H
    · exact .seq H
  | @whileT n c b k s hc _ ih =>
    intro t ht
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk
    have ih := fun {t} (h : R s t) => ih (by simp only [List.all_cons, Prog.all, Bool.and_eq_true]; exact ⟨hk.1.2, hk.1, hk.2⟩) h
    simp only [List.map_cons, prog] at ih ⊢
    split at ih
    · rename_i e
      obtain ⟨j, hj, H⟩ := S.cond c s t ht (Q := Q') (K := .while (T.cond c).2 (T.prog b) :: k.map T.prog) (m := κ * n + 1) (fun t' h1 h2 => .whileT (h2.trans hc) (ih h1))
      rw [e] at H; cases H with | nil H => exact H.mono (step_cost hj) fun _ h => h
    · obtain ⟨j, hj, H⟩ := S.cond c s t ht (Q := Q') (K := .while (T.cond c).2 (.seq (T.prog b) (.block (T.cond c).1)) :: k.map T.prog) (m := κ * n + 1)
        (fun t' h1 h2 => .whileT (h2.trans hc) (.seq (Safe.split (k₁ := [T.prog b]) (ih h1))))
      exact (Safe.seq H).mono (step_cost hj) fun _ h => h
  | @whileF n c b k s hc _ ih =>
    intro t ht
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [List.map_cons, prog]
    split
    · rename_i e
      obtain ⟨j, hj, H⟩ := S.cond c s t ht (Q := Q') (K := .while (T.cond c).2 (T.prog b) :: k.map T.prog) (m := κ * n + 1) (fun t' h1 h2 => .whileF (h2.trans hc) (ih hk.2 h1))
      rw [e] at H; cases H with | nil H => exact H.mono (step_cost hj) fun _ h => h
    · obtain ⟨j, hj, H⟩ := S.cond c s t ht (Q := Q') (K := .while (T.cond c).2 (.seq (T.prog b) (.block (T.cond c).1)) :: k.map T.prog) (m := κ * n + 1)
        (fun t' h1 h2 => .whileF (h2.trans hc) (ih hk.2 h1))
      exact (Safe.seq H).mono (step_cost hj) fun _ h => h

end VJson.Lowering
