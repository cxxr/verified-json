import VJson.Core.Rules
import VJson.Lower

/-!
  Programs whose input changes while they run (untrusted, proven).

  `Always` says that a program finishes in bounds whatever the environment does
  before each instruction. `Always.disturbed` turns that into a statement about
  every environment. The rest carries over what is already proven about
  undisturbed programs, when they read the input at most once.
-/

namespace VJson

namespace Isa

section
variable (M : Isa) (ok : M.Instr → M.State → Prop) (D : M.State → M.State → Prop) (Q : M.State → Prop)

/-- The programs `ks`, one after another, finish within `n` steps and end in `Q`, whatever happens in between. `D s s'`: the environment can turn `s` into `s'`. -/
inductive Safe : Nat → List (Prog M.Instr M.Cond) → M.State → Prop
  | done {n s} : Q s → Safe n [] s
  | nil {n k s} : Safe n k s → Safe n (.block [] :: k) s
  | instr {n i is k s} : (∀ s', D s s' → ok i s') → (∀ s', D s s' → Safe n (.block is :: k) (M.step i s')) → Safe (n + 1) (.block (i :: is) :: k) s
  | seq {n p q k s} : Safe n (p :: q :: k) s → Safe n (.seq p q :: k) s
  | ite {n c p q k s} : Safe n ((if M.test c s then p else q) :: k) s → Safe (n + 1) (.ite c p q :: k) s
  | whileT {n c b k s} : M.test c s = true → Safe n (b :: .while c b :: k) s → Safe (n + 1) (.while c b :: k) s
  | whileF {n c b k s} : M.test c s = false → Safe n k s → Safe (n + 1) (.while c b :: k) s
end

variable {M : Isa} {ok : M.Instr → M.State → Prop} {D : M.State → M.State → Prop} {Q R : M.State → Prop}

theorem Safe.append {n m : Nat} {k k' : List (Prog M.Instr M.Cond)} {s : M.State} (h : Safe M ok D Q n k s) (h' : ∀ u, Q u → Safe M ok D R m k' u) :
    Safe M ok D R (n + m) (k ++ k') s := by
  induction h with
  | @done n s hq =>
    have key : ∀ {m k s} (j : Nat), Safe M ok D R m k s → Safe M ok D R (m + j) k s := by
      intro m k s j h
      induction h with
      | done h => exact .done h
      | nil _ ih => exact .nil ih
      | instr a _ ih => rw [Nat.add_right_comm]; exact .instr a ih
      | seq _ ih => exact .seq ih
      | ite _ ih => rw [Nat.add_right_comm]; exact .ite ih
      | whileT a _ ih => rw [Nat.add_right_comm]; exact .whileT a ih
      | whileF a _ ih => rw [Nat.add_right_comm]; exact .whileF a ih
    rw [Nat.add_comm]; exact key n (h' _ hq)
  | nil _ ih => exact .nil ih
  | instr a _ ih => rw [Nat.add_right_comm]; exact .instr a ih
  | seq _ ih => exact .seq ih
  | ite _ ih => rw [Nat.add_right_comm]; exact .ite ih
  | whileT a _ ih => rw [Nat.add_right_comm]; exact .whileT a ih
  | whileF a _ ih => rw [Nat.add_right_comm]; exact .whileF a ih

theorem Safe.mono {n m : Nat} {k : List (Prog M.Instr M.Cond)} {s : M.State} (h : Safe M ok D Q n k s) (hn : n ≤ m) (hq : ∀ u, Q u → R u) :
    Safe M ok D R m k s := by
  have := h.append (k' := []) (m := m - n) fun u hu => .done (hq u hu)
  rwa [List.append_nil, show n + (m - n) = m by omega] at this

/-- One program, whatever happens. -/
def Always (M : Isa) (ok : M.Instr → M.State → Prop) (D : M.State → M.State → Prop) (p : Prog M.Instr M.Cond) (s : M.State) (n : Nat) (Q : M.State → Prop) : Prop :=
  Safe M ok D Q n [p] s

section
variable {p q : Prog M.Instr M.Cond} {s : M.State} {n m : Nat} {P : M.State → Prop} {c : M.Cond}

theorem Always.mono (h : M.Always ok D p s n P) (hn : n ≤ m) (hq : ∀ u, P u → Q u) : M.Always ok D p s m Q := Safe.mono h hn hq

theorem Always.seq (h : M.Always ok D p s n (fun u => M.Always ok D q u m Q)) : M.Always ok D (.seq p q) s (n + m) Q :=
  Safe.seq (Safe.append (k := [p]) h fun _ h => h)

theorem Always.assoc {r : Prog M.Instr M.Cond} (h : M.Always ok D (.seq (.seq p q) r) s n Q) : M.Always ok D (.seq p (.seq q r)) s n Q := by
  cases h with | seq h => cases h with | seq h =>
  have key : ∀ {n k s}, Safe M ok D Q n k s → ∀ k', k = k' ++ [q, r] → Safe M ok D Q n (k' ++ [.seq q r]) s := by
    intro n k s h
    induction h with
    | done h => intro k' e; cases k' <;> cases e
    | nil h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.nil h)
      | cons _ k' => cases e; exact .nil (ih _ rfl)
    | instr a h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.instr a h)
      | cons _ k' => cases e; exact .instr a fun s' hs => ih s' hs (_ :: k') rfl
    | seq h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.seq h)
      | cons _ k' => cases e; exact .seq (ih (_ :: _ :: k') rfl)
    | ite h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.ite h)
      | cons _ k' => cases e; exact .ite (ih (_ :: k') rfl)
    | whileT a h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.whileT a h)
      | cons _ k' => cases e; exact .whileT a (ih (_ :: _ :: k') rfl)
    | whileF a h ih => intro k' e; cases k' with
      | nil => cases e; exact .seq (.whileF a h)
      | cons _ k' => cases e; exact .whileF a (ih k' rfl)
  exact Safe.seq (key h [p] rfl)

theorem Always.ite (hp : M.test c s = true → M.Always ok D p s n Q) (hq : M.test c s = false → M.Always ok D q s n Q) :
    M.Always ok D (.ite c p q) s (n + 1) Q := by
  refine Safe.ite ?_
  cases h : M.test c s
  · exact hq h
  · exact hp h

theorem Always.whileF (h : M.test c s = false) (hq : Q s) : M.Always ok D (.while c p) s 1 Q := Safe.whileF h (Safe.done hq)

theorem Always.whileT (h : M.test c s = true) (hb : M.Always ok D p s n (fun u => M.Always ok D (.while c p) u m Q)) :
    M.Always ok D (.while c p) s (n + m + 1) Q := Safe.whileT h (Safe.append (k := [p]) hb fun _ h => h)

theorem Always.nil (h : Q s) : M.Always ok D (.block []) s n Q := Safe.nil (Safe.done h)

theorem Always.cons {i : M.Instr} {is : List M.Instr} (h : ∀ s', D s s' → ok i s' ∧ M.Always ok D (.block is) (M.step i s') n Q) :
    M.Always ok D (.block (i :: is)) s (n + 1) Q := Safe.instr (fun s' hs => (h s' hs).1) fun s' hs => (h s' hs).2

/-- A loop whose body costs at most `m` and lowers a counter. -/
theorem Always.loop (Inv : Nat → M.State → Prop) (pos : ∀ k s, Inv k s → M.test c s = true → 0 < k)
    (body : ∀ k s, Inv k s → M.test c s = true → M.Always ok D p s m (fun u => ∃ k' < k, Inv k' u)) {k : Nat} (h : Inv k s) :
    M.Always ok D (.while c p) s ((m + 1) * k + 1) (fun u => ∃ k', Inv k' u ∧ M.test c u = false) := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    cases ht : M.test c s
    · exact (Always.whileF ht ⟨k, h, ht⟩).mono (by omega) fun _ h => h
    · have hk := pos k s h ht
      refine (Always.whileT ht ((body k s h ht).mono (Nat.le_refl _) fun u ⟨k', h', hi⟩ => ?_) (m := (m + 1) * (k - 1) + 1)).mono ?_ fun _ h => h
      · exact (ih k' h' hi).mono (Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))) fun _ h => h
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.mul_add]; omega

/-- The programs of a stack finish one after another in a given environment. -/
def RunsAll (M : Isa) (ok : M.Instr → M.State → Prop) (Q : M.State → Prop) : List (Prog M.Instr M.Cond) → Nat × M.State → (Nat → M.State → M.State) → Nat → Prop
  | [], s, _, _ => Q s.2
  | p :: k, s, env, n => ∃ a b, a + b ≤ n ∧ (M.disturbed env).Runs (okDisturbed M ok env) p s a (fun u => RunsAll M ok Q k u env b)

theorem Always.append {is js : List M.Instr} (h : M.Always ok D (.block is) s n (fun u => M.Always ok D (.block js) u m Q)) : M.Always ok D (.block (is ++ js)) s (n + m) Q := by
  induction is generalizing s n with
  | nil => cases h with | nil h => cases h with | done h => exact h.mono (by omega) fun _ h => h
  | cons i is ih => cases h with | instr a h => rw [Nat.add_right_comm]; exact Safe.instr a fun s' hs => ih (h s' hs)

/-- If every instruction and all interference keep to a relation, so does the program. -/
theorem Safe.relates {f : M.Instr → Bool} (T : M.State → M.State → Prop) (refl : ∀ s, T s s) (trans : ∀ {s t u}, T s t → T t u → T s u)
    (hd : ∀ s s', D s s' → T s s') (hg : ∀ i s, f i = true → T s (M.step i s)) {k : List (Prog M.Instr M.Cond)} (h : Safe M ok D Q n k s)
    (hk : k.all (fun p => p.all f (fun _ => true)) = true) : Safe M ok D (fun u => Q u ∧ T s u) n k s := by
  induction h with
  | done h => exact .done ⟨h, refl _⟩
  | nil _ ih => exact .nil (ih (by simpa [Prog.all] using hk))
  | instr a _ ih =>
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ih
    exact .instr a fun s' hs => (ih s' hs ⟨hk.1.2, hk.2⟩).mono (Nat.le_refl _) fun u ⟨hq, ht⟩ => ⟨hq, trans (trans (hd _ _ hs) (hg _ _ hk.1.1)) ht⟩
  | seq _ ih => exact .seq (ih (by simpa [Prog.all, Bool.and_assoc] using hk))
  | @ite n c p q k s _ ih =>
    refine .ite (ih ?_)
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ⊢
    exact ⟨by split; exact hk.1.1.2; exact hk.1.2, hk.2⟩
  | whileT ht _ ih =>
    refine .whileT ht (ih ?_)
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ⊢
    exact ⟨hk.1.2, hk.1, hk.2⟩
  | whileF ht _ ih => exact .whileF ht (ih (by simp only [List.all_cons, Bool.and_eq_true] at hk; exact hk.2))

theorem Safe.blocks {is js : List M.Instr} {k : List (Prog M.Instr M.Cond)} (h : Safe M ok D Q n (.block is :: .block js :: k) s) : Safe M ok D Q n (.block (is ++ js) :: k) s := by
  induction is generalizing s n with
  | nil => cases h with | nil h => exact h
  | cons i is ih => cases h with | instr a h => exact .instr a fun s' hs => ih (h s' hs)

/-- Programs in sequence may be run from the stack. -/
theorem Safe.split {k₁ k₂ : List (Prog M.Instr M.Cond)} (h : Safe M ok D Q n (k₁ ++ .seq p q :: k₂) s) : Safe M ok D Q n (k₁ ++ p :: q :: k₂) s := by
  generalize he : k₁ ++ .seq p q :: k₂ = k at h
  induction h generalizing k₁ with
  | done h => cases k₁ <;> cases he
  | nil h ih => cases k₁ with
    | nil => cases he
    | cons _ k₁ => cases he; exact .nil (ih rfl)
  | instr a h ih => cases k₁ with
    | nil => cases he
    | cons _ k₁ => cases he; exact .instr a fun s' hs => ih s' hs (k₁ := _ :: k₁) rfl
  | seq h ih => cases k₁ with
    | nil => cases he; exact h
    | cons _ k₁ => cases he; exact .seq (ih (k₁ := _ :: _ :: k₁) rfl)
  | ite h ih => cases k₁ with
    | nil => cases he
    | cons _ k₁ => cases he; exact .ite (ih (k₁ := _ :: k₁) rfl)
  | whileT a h ih => cases k₁ with
    | nil => cases he
    | cons _ k₁ => cases he; exact .whileT a (ih (k₁ := _ :: _ :: k₁) rfl)
  | whileF a h ih => cases k₁ with
    | nil => cases he
    | cons _ k₁ => cases he; exact .whileF a (ih rfl)

/-- Every instruction that runs passes the check, and what such instructions and the environment leave alone is unchanged. -/
theorem Safe.checked {α : Type} {f : M.Instr → Bool} (g : M.State → α) (hd : ∀ s s', D s s' → g s' = g s) (hg : ∀ i s, f i = true → g (M.step i s) = g s)
    {k : List (Prog M.Instr M.Cond)} (h : Safe M ok D Q n k s) (hk : k.all (fun p => p.all f (fun _ => true)) = true) :
    Safe M (fun i s => ok i s ∧ f i = true) D (fun u => Q u ∧ g u = g s) n k s := by
  induction h with
  | done h => exact .done ⟨h, rfl⟩
  | nil _ ih => exact .nil (ih (by simpa [Prog.all] using hk))
  | instr a _ ih =>
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ih
    refine .instr (fun s' hs => ⟨a s' hs, hk.1.1⟩) fun s' hs => (ih s' hs ⟨hk.1.2, hk.2⟩).mono (Nat.le_refl _) fun u ⟨hq, ht⟩ => ⟨hq, ht.trans ((hg _ _ hk.1.1).trans (hd _ _ hs))⟩
  | seq _ ih => exact .seq (ih (by simpa [Prog.all, Bool.and_assoc] using hk))
  | @ite n c p q k s _ ih =>
    refine .ite (ih ?_)
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ⊢
    exact ⟨by split; exact hk.1.1.2; exact hk.1.2, hk.2⟩
  | whileT ht _ ih =>
    refine .whileT ht (ih ?_)
    simp only [List.all_cons, Prog.all, Bool.and_eq_true] at hk ⊢
    exact ⟨hk.1.2, hk.1, hk.2⟩
  | whileF ht _ ih => exact .whileF ht (ih (by simp only [List.all_cons, Bool.and_eq_true] at hk; exact hk.2))

/-- **From "whatever happens" to every environment.** -/
theorem Always.disturbed (h : M.Always ok D p s n Q) {env : Nat → M.State → M.State} (he : ∀ k s, D s (env k s)) (t : Nat) :
    (M.disturbed env).Runs (okDisturbed M ok env) p (t, s) n (fun u => Q u.2) := by
  have key : ∀ {n k s}, Safe M ok D Q n k s → ∀ t, RunsAll M ok Q k (t, s) env n := by
    intro n k s h
    induction h with
    | done h => intro t; exact h
    | @nil n k s _ ih => intro t; exact ⟨0, n, by omega, Runs.block (ih t)⟩
    | @instr n i is k s h _ ih =>
      intro t
      have h1 := h _ (he t s)
      obtain ⟨a, b, hab, u, c, e, hc, hu⟩ := ih _ (he t s) (t + 1)
      exact ⟨a + 1, b, by omega, u, c + 1, .cons h1 e, by omega, hu⟩
    | seq _ ih =>
      intro t
      obtain ⟨a, b, h1, u, c, e, hc, a', b', h2, v, d, f, hd, hv⟩ := ih t
      exact ⟨a + a', b', by omega, v, c + d, .seq e f, by omega, hv⟩
    | @ite n c p q k s _ ih =>
      intro t
      obtain ⟨a, b, h1, u, d, e, hd, hu⟩ := ih t
      refine ⟨a + 1, b, by omega, u, d + 1, ?_, by omega, hu⟩
      cases h : M.test c s
      · simp only [h] at e; exact .iteF (M := M.disturbed env) h e
      · simp only [h] at e; exact .iteT (M := M.disturbed env) h e
    | whileT ht _ ih =>
      intro t
      obtain ⟨a, b, h1, u, c, e, hc, a', b', h2, v, d, f, hd, hv⟩ := ih t
      exact ⟨a + a' + 1, b', by omega, v, c + d + 1, .whileT (M := M.disturbed env) ht e f, by omega, hv⟩
    | @whileF n c b k s ht _ ih => intro t; exact ⟨1, n, by omega, _, 1, .whileF (M := M.disturbed env) ht, Nat.le_refl _, ih t⟩
  obtain ⟨a, b, h1, u, c, e, hc, hu⟩ := key h t
  exact ⟨u, c, e, by omega, hu⟩
end

/-! ## What a program that does not look at the input does -/

/-- `sw c s` is `s` with the changeable part replaced by `c`. -/
structure Swaps (M : Isa) (C : Type) where
  sw : C → M.State → M.State
  sw_sw : ∀ a b s, sw a (sw b s) = sw a s
  /-- a state has some changeable part of its own -/
  own : ∀ s, ∃ a, s = sw a s
  test : ∀ a c s, M.test c (sw a s) = M.test c s

variable {C : Type} (W : Swaps M C)

/-- The environment replaces the changeable part. -/
def Swaps.any : M.State → M.State → Prop := fun s s' => ∃ a, s' = W.sw a s

/-- The instruction neither uses nor sets the changeable part. -/
def Swaps.Quiet (ok : M.Instr → M.State → Prop) (i : M.Instr) : Prop := ∀ a s, (ok i (W.sw a s) ↔ ok i s) ∧ M.step i (W.sw a s) = W.sw a (M.step i s)

variable {W} {f : M.Instr → Bool}

theorem quiet_shift (hf : ∀ i, f i = true → W.Quiet ok i) {p : Prog M.Instr M.Cond} {s u : M.State} {c : Nat} (h : M.Exec ok p s u c) (hp : p.all f (fun _ => true) = true) (a : C) :
    M.Exec ok p (W.sw a s) (W.sw a u) c := by
  induction h with
  | nil => exact .nil
  | cons hi _ ih =>
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp ih
    obtain ⟨h1, h2⟩ := hf _ hp.1 a _
    exact .cons (h1.mpr hi) (h2 ▸ ih hp.2)
  | seq _ _ ih₁ ih₂ => simp only [Prog.all, Bool.and_eq_true] at hp; exact .seq (ih₁ hp.1) (ih₂ hp.2)
  | iteT hc _ ih => simp only [Prog.all, Bool.and_eq_true] at hp; exact .iteT ((W.test a _ _).trans hc) (ih hp.1.2)
  | iteF hc _ ih => simp only [Prog.all, Bool.and_eq_true] at hp; exact .iteF ((W.test a _ _).trans hc) (ih hp.2)
  | whileF hc => exact .whileF ((W.test a _ _).trans hc)
  | whileT hc _ _ ih₁ ih₂ =>
    have hb := hp
    simp only [Prog.all, Bool.and_eq_true] at hb
    exact .whileT ((W.test a _ _).trans hc) (ih₁ hb.2) (ih₂ hp)

/-- Interference makes no difference to such a program, except to what changed. -/
theorem quiet_safe (hf : ∀ i, f i = true → W.Quiet ok i) {p : Prog M.Instr M.Cond} {s u : M.State} {c : Nat} (h : M.Exec ok p s u c) (hp : p.all f (fun _ => true) = true) :
    ∀ {k : List (Prog M.Instr M.Cond)} {m : Nat}, (∀ a, Safe M ok W.any Q m k (W.sw a u)) → ∀ a, Safe M ok W.any Q (c + m) (p :: k) (W.sw a s) := by
  induction h with
  | nil => intro k m hk a; rw [Nat.zero_add]; exact .nil (hk a)
  | cons hi _ ih =>
    intro k m hk a
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp ih
    rw [Nat.add_right_comm]
    refine .instr ?_ ?_ <;> rintro s' ⟨b, hb⟩ <;> rw [W.sw_sw] at hb <;> subst hb <;> obtain ⟨h1, h2⟩ := hf _ hp.1 b _
    · exact h1.mpr hi
    · exact h2 ▸ ih hp.2 hk b
  | seq _ _ ih₁ ih₂ =>
    intro k m hk a
    simp only [Prog.all, Bool.and_eq_true] at hp
    rw [Nat.add_assoc]; exact .seq (ih₁ hp.1 (ih₂ hp.2 hk) a)
  | iteT hc _ ih =>
    intro k m hk a
    simp only [Prog.all, Bool.and_eq_true] at hp
    rw [Nat.add_right_comm]; refine .ite ?_
    rw [W.test, hc]; exact ih hp.1.2 hk a
  | iteF hc _ ih =>
    intro k m hk a
    simp only [Prog.all, Bool.and_eq_true] at hp
    rw [Nat.add_right_comm]; refine .ite ?_
    rw [W.test, hc]; exact ih hp.2 hk a
  | whileF hc => intro k m hk a; rw [Nat.add_comm]; exact .whileF ((W.test a _ _).trans hc) (hk a)
  | whileT hc _ _ ih₁ ih₂ =>
    intro k m hk a
    have hb := hp
    simp only [Prog.all, Bool.and_eq_true] at hb
    rw [Nat.add_right_comm]
    refine .whileT ((W.test a _ _).trans hc) ?_
    rw [Nat.add_assoc]; exact ih₁ hb.2 (ih₂ hp hk) a

/-- On no path more than one instruction fails the check, and none in a loop. -/
def _root_.VJson.Prog.once {I C : Type} (f : I → Bool) : Prog I C → Bool
  | .block is => decide ((is.filter fun i => !f i).length ≤ 1)
  | .seq p q => (p.all f (fun _ => true) && q.once f) || (p.once f && q.all f (fun _ => true))
  | .ite _ p q => p.once f && q.once f
  | .while _ b => b.all f (fun _ => true)

/-- A program that looks at the changeable part only once cannot tell that it
    changes: it does what it would have done with what it saw. -/
theorem once_safe (hf : ∀ i, f i = true → W.Quiet ok i) {p : Prog M.Instr M.Cond} (hp : p.once f = true) :
    ∀ {s : M.State} {k : List (Prog M.Instr M.Cond)} {n : Nat},
      (∀ a, ∃ u c, M.Exec ok p (W.sw a s) u c ∧ c ≤ n ∧ ∀ b, Safe M ok W.any Q (n - c) k (W.sw b u)) → ∀ a, Safe M ok W.any Q n (p :: k) (W.sw a s) := by
  induction p with
  | block is =>
    induction is with
    | nil =>
      intro s k n h a
      obtain ⟨u, c, e, _, hk⟩ := h a
      cases e
      have := hk a; rw [W.sw_sw] at this; exact .nil this
    | cons i is ih =>
      intro s k n h a
      have hn : 0 < n := by obtain ⟨u, c, e, hc, _⟩ := h a; cases e; omega
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine .instr ?_ ?_ <;> rintro s' ⟨b, hb⟩ <;> rw [W.sw_sw] at hb <;> subst hb
      · obtain ⟨u, c, e, _⟩ := h b; cases e; assumption
      cases hi : f i with
      | true =>
        have hq := hf i hi
        rw [(hq b s).2]
        refine ih ?_ (fun d => ?_) b
        · simpa [Prog.once, hi] using hp
        · obtain ⟨u, c, e, hc, hk⟩ := h d
          cases e with
          | @cons _ _ _ _ c hok e =>
            exact ⟨u, c, (hq d s).2 ▸ e, by omega, fun b => by have := hk b; rwa [show n + 1 - (c + 1) = n - c by omega] at this⟩
      | false =>
        obtain ⟨u, c, e, hc, hk⟩ := h b
        cases e with
        | @cons _ _ _ _ c hok e =>
          have hq : is.all f = true := by
            simp only [Prog.once, List.filter_cons, hi, Bool.not_false, ite_true, List.length_cons, decide_eq_true_eq] at hp
            have : (is.filter fun i => !f i) = [] := List.length_eq_zero_iff.mp (by omega)
            rw [List.all_eq_true]; intro x hx
            have := List.filter_eq_nil_iff.mp this x hx; simpa using this
          -- nothing after this looks at the input again
          have go := quiet_safe (k := k) (m := n - c) (Q := Q) hf e hq (fun a => by have := hk a; rwa [show n + 1 - (c + 1) = n - c by omega] at this)
          obtain ⟨d, hd⟩ := W.own (M.step i (W.sw b s))
          have := go d; rw [← hd, show c + (n - c) = n by omega] at this; exact this
  | seq p q ihp ihq =>
    intro s k n h a
    simp only [Prog.once, Bool.or_eq_true, Bool.and_eq_true] at hp
    refine .seq ?_
    rcases hp with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨d, hd⟩ := W.own s
      obtain ⟨u, c, e, hc, hk⟩ := h d
      cases e with
      | @seq _ _ _ u₀ _ c₀ c₁ e₀ e₁ =>
        have shift : ∀ a, M.Exec ok p (W.sw a s) (W.sw a u₀) c₀ := fun a => by have := quiet_shift hf e₀ hp a; rwa [W.sw_sw] at this
        have := quiet_safe (k := q :: k) (m := n - c₀) (Q := Q) hf e₀ hp (ihq hq fun a => ?_) a
        · rwa [W.sw_sw, show c₀ + (n - c₀) = n by omega] at this
        · obtain ⟨u', c', e', hc', hk'⟩ := h a
          cases e' with
          | @seq _ _ _ v _ x y ex ey =>
            obtain ⟨rfl, rfl⟩ := ex.det (shift a)
            exact ⟨_, y, ey, by omega, fun b => by rw [Nat.sub_sub]; exact hk' b⟩
    · refine ihp hp (fun a => ?_) a
      obtain ⟨u, c, e, hc, hk⟩ := h a
      cases e with
      | @seq _ _ _ v _ x y ex ey =>
        refine ⟨v, x, ex, by omega, fun b => ?_⟩
        have := quiet_safe (k := k) (m := n - (x + y)) (Q := Q) hf ey hq hk b
        rwa [show y + (n - (x + y)) = n - x by omega] at this
  | ite t p q ihp ihq =>
    intro s k n h a
    simp only [Prog.once, Bool.and_eq_true] at hp
    have hn : 0 < n := by obtain ⟨u, c, e, hc, _⟩ := h a; cases e <;> omega
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine .ite ?_
    rw [W.test]
    cases ht : M.test t s with
    | true =>
      refine ihp hp.1 (fun a => ?_) a
      obtain ⟨u, c, e, hc, hk⟩ := h a
      cases e with
      | iteF hf _ => rw [W.test, ht] at hf; cases hf
      | @iteT _ _ _ _ _ c _ e => exact ⟨u, c, e, by omega, fun b => by have := hk b; rwa [show n + 1 - (c + 1) = n - c by omega] at this⟩
    | false =>
      refine ihq hp.2 (fun a => ?_) a
      obtain ⟨u, c, e, hc, hk⟩ := h a
      cases e with
      | iteT hf _ => rw [W.test, ht] at hf; cases hf
      | @iteF _ _ _ _ _ c _ e => exact ⟨u, c, e, by omega, fun b => by have := hk b; rwa [show n + 1 - (c + 1) = n - c by omega] at this⟩
  | «while» t b _ =>
    intro s k n h a
    obtain ⟨u, c, e, hc, hk⟩ := h a
    have := quiet_safe (k := k) (m := n - c) (Q := Q) hf e (by simpa [Prog.all, Prog.once] using hp) hk a
    rwa [W.sw_sw, show c + (n - c) = n by omega] at this

/-- The same, for one program. Whatever holds after undisturbed runs holds after this one, up to what changed. -/
theorem Always.once {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat} {Q : C → M.State → Prop} (hf : ∀ i, f i = true → W.Quiet ok i) (hp : p.once f = true)
    (h : ∀ a, M.Runs ok p (W.sw a s) n (Q a)) (a : C) : M.Always ok W.any p (W.sw a s) n (fun v => ∃ a u b, Q a u ∧ v = W.sw b u) := by
  refine once_safe hf hp (fun a => ?_) a
  obtain ⟨u, c, e, hc, hq⟩ := h a
  exact ⟨u, c, e, hc, fun b => .done ⟨a, u, b, hq, rfl⟩⟩

theorem Always.quiet {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat} {Q : M.State → Prop} (hf : ∀ i, f i = true → W.Quiet ok i) (hp : p.all f (fun _ => true) = true)
    (h : M.Runs ok p s n Q) (a : C) : M.Always ok W.any p (W.sw a s) n (fun v => ∃ u b, Q u ∧ v = W.sw b u) := by
  obtain ⟨u, c, e, hc, hq⟩ := h
  have := quiet_safe (k := []) (m := n - c) (Q := fun v => ∃ u b, Q u ∧ v = W.sw b u) hf e hp (fun b => .done ⟨u, b, hq, rfl⟩) a
  rwa [show c + (n - c) = n by omega] at this

/-- Straight-line code that has every permission without the changeable part,
    and that treats the rest alike whatever that part is. -/
theorem quiet_block {ok' : M.Instr → M.State → Prop} (hq : ∀ i t, ok' i t → ∀ a, ok i (W.sw a t) ∧ ∃ b, M.step i (W.sw a t) = W.sw b (M.step i t)) {is : List M.Instr}
    {k : List (Prog M.Instr M.Cond)} {m : Nat} {P : M.State → Prop} : ∀ {t : M.State}, Block ok' is t P → (∀ u a, P u → Safe M ok W.any Q m k (W.sw a u)) →
      ∀ a, Safe M ok W.any Q (is.length + m) (.block is :: k) (W.sw a t) := by
  induction is with
  | nil => intro t h hk a; rw [List.length_nil, Nat.zero_add]; exact .nil (hk _ a h)
  | cons i is ih =>
    intro t h hk a
    rw [List.length_cons, Nat.add_right_comm]
    refine .instr ?_ ?_ <;> rintro s' ⟨b, hb⟩ <;> rw [W.sw_sw] at hb <;> subst hb
    · exact (hq _ _ h.1 b).1
    · obtain ⟨d, e⟩ := (hq _ _ h.1 b).2
      rw [e]; exact ih h.2 hk d

end Isa
end VJson
