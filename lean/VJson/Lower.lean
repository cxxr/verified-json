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

/-- Every instruction brings one unit and spends `w` of those saved up so far in its block, `c` to begin with. A
    block that never runs out costs no more than one unit for each instruction in it. -/
def covered {I : Type} (w : I → Nat) : Nat → List I → Bool
  | _, [] => true
  | c, i :: is => decide (w i ≤ c + 1) && covered w (c + 1 - w i) is

def _root_.VJson.Prog.covered {I C : Type} (w : I → Nat) : Nat → Prog I C → Bool
  | c, .block is => Lowering.covered w c is
  | _, .seq p q => p.covered w 0 && q.covered w 0
  | _, .ite _ p q => p.covered w 0 && q.covered w 0
  | _, .while _ b => b.covered w 0

/-- What has to be shown about each instruction and condition that passes the check. One instruction may become up to
    `κ * w` instructions. -/
structure Sound (T : Lowering M N) (okM : M.Instr → M.State → Prop) (okN : N.Instr → N.State → Prop)
    (R : M.State → N.State → Prop) (f : M.Instr → Bool) (g : M.Cond → Bool) (κ : Nat) (w : M.Instr → Nat) : Prop where
  instr : ∀ i s t, f i = true → okM i s → R s t → Isa.Block okN (T.instr i) t (R (M.step i s))
  cond : ∀ c s t, g c = true → R s t →
    Isa.Block okN (T.cond c).1 t (fun t' => R s t' ∧ N.test (T.cond c).2 t' = M.test c s)
  size : ∀ i, (T.instr i).length ≤ κ * w i
  size_cond : ∀ c, (T.cond c).1.length + 1 ≤ κ

variable {okM : M.Instr → M.State → Prop} {okN : N.Instr → N.State → Prop} {R : M.State → N.State → Prop}
  {f : M.Instr → Bool} {g : M.Cond → Bool} {κ : Nat} {w : M.Instr → Nat}

private theorem bound {κ a b x y k : Nat} (ha : a ≤ κ * x) (hb : b ≤ κ * y) (hk : k ≤ κ) :
    a + b + k ≤ κ * (x + y + 1) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

/-- Only straight-line code can use what is left over. -/
private theorem more {κ m n r : Nat} (h : m ≤ κ * (n + 0)) : m ≤ κ * (n + r) := Nat.le_trans h (Nat.mul_le_mul_left _ (by omega))

theorem Sound.exec (S : Sound T okM okN R f g κ w) {p : Prog M.Instr M.Cond} {s u : M.State} {n : Nat}
    (h : M.Exec okM p s u n) (hp : p.all f g = true) {r : Nat} (cov : p.covered w r = true) {t : N.State} (ht : R s t) :
    ∃ v m, N.Exec okN (T.prog p) t v m ∧ m ≤ κ * (n + r) ∧ R u v := by
  induction h generalizing t r with
  | nil => exact ⟨t, 0, .nil, Nat.zero_le _, ht⟩
  | @cons i is _ _ n hi _ ih =>
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp
    simp only [Prog.covered, Lowering.covered, Bool.and_eq_true, decide_eq_true_eq] at cov
    obtain ⟨v, a, e, ha, hv⟩ := Isa.Runs.block (S.instr i _ t hp.1 hi ht)
    obtain ⟨x, b, e', hb, hx⟩ := ih (r := r + 1 - w i) (by simpa [Prog.all] using hp.2) cov.2 hv
    refine ⟨x, a + b, by simpa [prog] using exec_append e e', ?_, hx⟩
    have := Nat.add_le_add (Nat.le_trans ha (S.size i)) hb
    rw [← Nat.mul_add, show w i + (n + (r + 1 - w i)) = n + 1 + r by omega] at this; exact this
  | seq _ _ ih₁ ih₂ =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    simp only [Prog.covered, Bool.and_eq_true] at cov
    obtain ⟨v, a, e, ha, hv⟩ := ih₁ hp.1 cov.1 ht
    obtain ⟨x, b, e', hb, hx⟩ := ih₂ hp.2 cov.2 hv
    exact ⟨x, a + b, .seq e e', more (by rw [Nat.add_zero, Nat.mul_add]; exact Nat.add_le_add ha hb), hx⟩
  | @iteT c p q _ _ n hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    simp only [Prog.covered, Bool.and_eq_true] at cov
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1.1 ht)
    obtain ⟨x, b, e', hb, hx⟩ := ih hp.1.2 cov.1 hv
    have hs := S.size_cond c
    have hb' := bound (κ := κ) (x := 0) (a := 0) (Nat.zero_le _) hb hs
    simp only [Nat.zero_add, Nat.add_zero] at hb'
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨x, b + 1, .iteT (htest.trans hc) e', more (by simp only [Nat.add_zero]; omega), hx⟩
    · exact ⟨x, a + (b + 1), .seq e (.iteT (htest.trans hc) e'), more (by simp only [Nat.add_zero]; omega), hx⟩
  | @iteF c p q _ _ n hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    simp only [Prog.covered, Bool.and_eq_true] at cov
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1.1 ht)
    obtain ⟨x, b, e', hb, hx⟩ := ih hp.2 cov.2 hv
    have hs := S.size_cond c
    have hb' := bound (κ := κ) (x := 0) (a := 0) (Nat.zero_le _) hb hs
    simp only [Nat.zero_add, Nat.add_zero] at hb'
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨x, b + 1, .iteF (htest.trans hc) e', more (by simp only [Nat.add_zero]; omega), hx⟩
    · exact ⟨x, a + (b + 1), .seq e (.iteF (htest.trans hc) e'), more (by simp only [Nat.add_zero]; omega), hx⟩
  | @whileF c b _ hc =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    simp only [Prog.covered, Bool.and_eq_true] at cov
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1 ht)
    have hs := S.size_cond c
    simp only [prog]
    split
    · rename_i h; rw [h] at e; cases e
      exact ⟨_, 1, .whileF (htest.trans hc), more (by omega), hv⟩
    · exact ⟨_, a + 1, .seq e (.whileF (htest.trans hc)), more (by omega), hv⟩
  | @whileT c b _ _ _ m n hc _ _ ih₁ ih₂ =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    simp only [Prog.covered, Bool.and_eq_true] at cov
    obtain ⟨v, a, e, ha, hv, htest⟩ := Isa.Runs.block (S.cond c _ t hp.1 ht)
    obtain ⟨y, k, e₁, hk, hy⟩ := ih₁ hp.2 cov hv
    obtain ⟨x, l, e₂, hl, hx⟩ := ih₂ (by simp only [Prog.all, hp.1, hp.2, Bool.and_self]) (r := 0) cov hy
    have hs := S.size_cond c
    have hb := bound hk hl hs
    simp only [Nat.add_zero] at hb
    simp only [prog] at e₂ ⊢
    split at e₂
    · rename_i h; rw [h] at e; cases e
      exact ⟨x, k + l + 1, .whileT (htest.trans hc) e₁ e₂, more (by simp only [Nat.add_zero]; omega), hx⟩
    · rename_i h
      cases hpre : (T.cond c).1 with
      | nil => exact absurd hpre h
      | cons i pre =>
        rw [hpre] at e e₂ ha hb
        cases e₂ with
        | @seq _ _ _ y _ a' l' e₃ e₄ =>
          exact ⟨x, a + (k + a' + l' + 1), .seq e (.whileT (htest.trans hc) (.seq e₁ e₃) e₄), more (by simp only [Nat.add_zero]; omega), hx⟩

theorem Sound.runs (S : Sound T okM okN R f g κ w) {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat}
    {Q : M.State → Prop} (h : M.Runs okM p s n Q) (hp : p.all f g = true) (cov : p.covered w 0 = true) {t : N.State} (ht : R s t) :
    N.Runs okN (T.prog p) t (κ * n) (fun v => ∃ u, Q u ∧ R u v) := by
  obtain ⟨u, c, e, hc, hu⟩ := h
  obtain ⟨v, m, e', hm, hv⟩ := S.exec e hp cov ht
  exact ⟨v, m, e', Nat.le_trans hm (Nat.mul_le_mul_left _ hc), u, hu, hv⟩

end Lowering
end VJson
