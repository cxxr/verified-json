import VJson.Machine

/-! Translating a program one instruction at a time (untrusted, proven). If
    every instruction and condition is translated correctly, so is every
    program, with the same guarantees about permissions and steps. -/

namespace VJson

structure Lowering (M N : Isa) where
  instr : M.Instr → List N.Instr
  /-- code to run before the test, and the test -/
  cond : M.Cond → List N.Instr × N.Cond

namespace Lowering
variable {M N : Isa} (T : Lowering M N)

def prog : Prog M.Instr M.Cond → Prog N.Instr N.Cond
  | .block is => .block (is.flatMap T.instr)
  | .seq p q => .seq (prog p) (prog q)
  | .ite c p q => match (T.cond c).1 with
    | [] => .ite (T.cond c).2 (prog p) (prog q)
    | pre => .seq (.block pre) (.ite (T.cond c).2 (prog p) (prog q))
  | .while c b => match (T.cond c).1 with
    | [] => .while (T.cond c).2 (prog b)
    | pre => .seq (.block pre) (.while (T.cond c).2 (.seq (prog b) (.block pre)))

/-- Every instruction and condition of a program passes a check. -/
def _root_.VJson.Prog.all {I C : Type} (f : I → Bool) (g : C → Bool) : Prog I C → Bool
  | .block is => is.all f
  | .seq p q => p.all f g && q.all f g
  | .ite c p q => g c && p.all f g && q.all f g
  | .while c b => g c && b.all f g

variable {T}

theorem exec_append {ok : N.Instr → N.State → Prop} {is js : List N.Instr} {s u v : N.State} {a b : Nat}
    (h : N.Exec ok (.block is) s u a) (h' : N.Exec ok (.block js) u v b) :
    N.Exec ok (.block (is ++ js)) s v (a + b) := by
  generalize he : Prog.block is = p at h
  induction h generalizing is with
  | nil => cases he; simpa using h'
  | @cons i is' _ _ _ hi _ ih =>
    cases he
    have := Isa.Exec.cons hi (ih h' rfl)
    simpa [Nat.add_right_comm] using this
  | _ => cases he

/-- What has to be shown about each instruction and condition that passes the check. -/
structure Sound (T : Lowering M N) (okM : M.Instr → M.State → Prop) (okN : N.Instr → N.State → Prop)
    (R : M.State → N.State → Prop) (f : M.Instr → Bool) (g : M.Cond → Bool) (κ : Nat) : Prop where
  instr : ∀ i s t, f i = true → okM i s → R s t → Isa.Block okN (T.instr i) t (R (M.step i s))
  cond : ∀ c s t, g c = true → R s t →
    Isa.Block okN (T.cond c).1 t (fun t' => R s t' ∧ N.test (T.cond c).2 t' = M.test c s)
  size : ∀ i, (T.instr i).length ≤ κ
  size_cond : ∀ c, (T.cond c).1.length + 1 ≤ κ

variable {okM : M.Instr → M.State → Prop} {okN : N.Instr → N.State → Prop} {R : M.State → N.State → Prop}
  {f : M.Instr → Bool} {g : M.Cond → Bool} {κ : Nat}

private theorem bound {κ a b x y k : Nat} (ha : a ≤ κ * x) (hb : b ≤ κ * y) (hk : k ≤ κ) :
    a + b + k ≤ κ * (x + y + 1) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

theorem Sound.exec (S : Sound T okM okN R f g κ) {p : Prog M.Instr M.Cond} {s u : M.State} {n : Nat}
    (h : M.Exec okM p s u n) (hp : p.all f g = true) {t : N.State} (ht : R s t) :
    ∃ v m, N.Exec okN (T.prog p) t v m ∧ m ≤ κ * n ∧ R u v := by
  induction h generalizing t with
  | nil => exact ⟨t, 0, .nil, Nat.zero_le _, ht⟩
  | @cons i is _ _ c hi _ ih =>
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv⟩ := Isa.Runs.block (S.instr i _ t hp.1 hi ht)
    obtain ⟨w, b, e', hb, hw⟩ := ih (by simpa [Prog.all] using hp.2) hv
    have := S.size i
    refine ⟨w, a + b, by simpa [prog] using exec_append e e', ?_, hw⟩
    have := bound (κ := κ) (x := 0) (a := 0) (Nat.zero_le _) hb (Nat.le_trans ha this)
    simp only [Nat.zero_add] at this; omega
  | seq _ _ ih₁ ih₂ =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv⟩ := ih₁ hp.1 ht
    obtain ⟨w, b, e', hb, hw⟩ := ih₂ hp.2 hv
    exact ⟨w, a + b, .seq e e', by rw [Nat.mul_add]; omega, hw⟩
  | @iteT c p q _ _ n hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1.1 ht)
    obtain ⟨w, b, e', hb, hw⟩ := ih hp.1.2 hv
    have hs := S.size_cond c
    have hb' := bound (κ := κ) (x := 0) (a := 0) (Nat.zero_le _) hb hs
    simp only [Nat.zero_add] at hb'
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨w, b + 1, .iteT (htest.trans hc) e', by omega, hw⟩
    · exact ⟨w, a + (b + 1), .seq e (.iteT (htest.trans hc) e'), by omega, hw⟩
  | @iteF c p q _ _ n hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1.1 ht)
    obtain ⟨w, b, e', hb, hw⟩ := ih hp.2 hv
    have hs := S.size_cond c
    have hb' := bound (κ := κ) (x := 0) (a := 0) (Nat.zero_le _) hb hs
    simp only [Nat.zero_add] at hb'
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨w, b + 1, .iteF (htest.trans hc) e', by omega, hw⟩
    · exact ⟨w, a + (b + 1), .seq e (.iteF (htest.trans hc) e'), by omega, hw⟩
  | @whileF c b _ hc =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1 ht)
    have hs := S.size_cond c
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨_, 1, .whileF (htest.trans hc), by omega, hv⟩
    · exact ⟨_, a + 1, .seq e (.whileF (htest.trans hc)), by omega, hv⟩
  | @whileT c b _ _ _ m n hc _ _ ih₁ ih₂ =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1 ht)
    obtain ⟨w, k, e₁, hk, hw⟩ := ih₁ hp.2 hv
    obtain ⟨x, l, e₂, hl, hx⟩ := ih₂ (by simp only [Prog.all, hp.1, hp.2, Bool.and_self]) hw
    have hs := S.size_cond c
    have hb := bound hk hl hs
    simp only [prog] at e₂ ⊢
    split at e₂
    · rename_i h; rw [h] at e; cases e
      exact ⟨x, k + l + 1, .whileT (htest.trans hc) e₁ e₂, by omega, hx⟩
    · rename_i h
      cases hpre : (T.cond c).1 with
      | nil => exact absurd hpre h
      | cons i pre =>
        rw [hpre] at e e₂ ha hb
        cases e₂ with
        | @seq _ _ _ y _ a' l' e₃ e₄ =>
          exact ⟨x, a + (k + a' + l' + 1), .seq e (.whileT (htest.trans hc) (.seq e₁ e₃) e₄), by omega, hx⟩

theorem Sound.runs (S : Sound T okM okN R f g κ) {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat}
    {Q : M.State → Prop} (h : M.Runs okM p s n Q) (hp : p.all f g = true) {t : N.State} (ht : R s t) :
    N.Runs okN (T.prog p) t (κ * n) (fun v => ∃ u, Q u ∧ R u v) := by
  obtain ⟨u, c, e, hc, hu⟩ := h
  obtain ⟨v, m, e', hm, hv⟩ := S.exec e hp ht
  exact ⟨v, m, e', Nat.le_trans hm (Nat.mul_le_mul_left _ hc), u, hu, hv⟩

end Lowering
end VJson
