/-
  Structured programs over any instruction set (TRUSTED: the semantics of
  `Exec`).

  A program is straight-line blocks composed with `seq`, `ite` and `while`.
  Each instruction set supplies a state, instructions, branch conditions and
  their meaning.

  `M.Exec ok p s u c` says that `p` started in `s` ends in `u` after `c`
  steps, and that the permission `ok` held before every single instruction.
  There is no rule for an instruction whose permission fails, so a program
  that would touch forbidden memory has no execution at all, even if the
  access would leave memory unchanged.
-/

namespace VJson

structure Isa where
  State : Type
  Instr : Type
  Cond : Type
  step : Instr → State → State
  test : Cond → State → Bool

inductive Prog (I C : Type) where
  | block : List I → Prog I C
  | seq : Prog I C → Prog I C → Prog I C
  | ite : C → Prog I C → Prog I C → Prog I C
  | while : C → Prog I C → Prog I C

namespace Isa
variable (M : Isa) (ok : M.Instr → M.State → Prop)

inductive Exec : Prog M.Instr M.Cond → M.State → M.State → Nat → Prop
  | nil {s} : Exec (.block []) s s 0
  | cons {i is s u c} : ok i s → Exec (.block is) (M.step i s) u c →
      Exec (.block (i :: is)) s u (c + 1)
  | seq {p q s u v a b} : Exec p s u a → Exec q u v b → Exec (.seq p q) s v (a + b)
  | iteT {c p q s u n} : M.test c s = true → Exec p s u n → Exec (.ite c p q) s u (n + 1)
  | iteF {c p q s u n} : M.test c s = false → Exec q s u n → Exec (.ite c p q) s u (n + 1)
  | whileF {c b s} : M.test c s = false → Exec (.while c b) s s 1
  | whileT {c b s u v m n} : M.test c s = true → Exec b s u m → Exec (.while c b) u v n →
      Exec (.while c b) s v (m + n + 1)

/-- `p` finishes from `s` within `n` steps, never lacks a permission, and
    leaves a state satisfying `Q`. Programs are deterministic, so this is the
    only execution there is: see `Runs.every`. -/
def Runs (p : Prog M.Instr M.Cond) (s : M.State) (n : Nat) (Q : M.State → Prop) : Prop :=
  ∃ u c, M.Exec ok p s u c ∧ c ≤ n ∧ Q u

/-- The same machine while something else interferes: `env k` may change the
    state just before instruction number `k`. A state here is that count and
    the machine's own state. No branch condition reads memory, so it does not
    matter that nothing happens between a test and the next instruction. -/
def disturbed (env : Nat → M.State → M.State) : Isa where
  State := Nat × M.State
  Instr := M.Instr
  Cond := M.Cond
  step i s := (s.1 + 1, M.step i (env s.1 s.2))
  test c s := M.test c s.2

/-- The permission is checked after the interference, on what the instruction really sees. -/
def okDisturbed (env : Nat → M.State → M.State) (i : M.Instr) (s : Nat × M.State) : Prop := ok i (env s.1 s.2)

/-! ## Proof rules (untrusted, proven) -/

variable {M ok}

theorem Exec.det {p : Prog M.Instr M.Cond} {s u v : M.State} {a b : Nat}
    (h : M.Exec ok p s u a) (h' : M.Exec ok p s v b) : u = v ∧ a = b := by
  induction h generalizing v b with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons _ _ ih => cases h' with | cons _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
  | seq _ _ i j =>
    cases h' with
    | seq e f => obtain ⟨rfl, rfl⟩ := i e; obtain ⟨rfl, rfl⟩ := j f; exact ⟨rfl, rfl⟩
  | iteT hc _ ih =>
    cases h' with
    | iteT _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
    | iteF hc' _ => rw [hc] at hc'; cases hc'
  | iteF hc _ ih =>
    cases h' with
    | iteF _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
    | iteT hc' _ => rw [hc] at hc'; cases hc'
  | whileF hc =>
    cases h' with
    | whileF _ => exact ⟨rfl, rfl⟩
    | whileT hc' _ _ => rw [hc] at hc'; cases hc'
  | whileT hc _ _ i j =>
    cases h' with
    | whileF hc' => rw [hc] at hc'; cases hc'
    | whileT _ e f => obtain ⟨rfl, rfl⟩ := i e; obtain ⟨rfl, rfl⟩ := j f; exact ⟨rfl, rfl⟩

/-- There is no second execution that behaves differently. -/
theorem Runs.every {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat} {Q : M.State → Prop} (h : M.Runs ok p s n Q)
    {u : M.State} {c : Nat} (e : M.Exec ok p s u c) : c ≤ n ∧ Q u := by
  obtain ⟨v, d, e', hd, hq⟩ := h
  obtain ⟨rfl, rfl⟩ := e.det e'
  exact ⟨hd, hq⟩

/-- Every instruction and condition of a program passes a check. -/
def _root_.VJson.Prog.all {I C : Type} (f : I → Bool) (g : C → Bool) : Prog I C → Bool
  | .block is => is.all f
  | .seq p q => p.all f g && q.all f g
  | .ite c p q => g c && p.all f g && q.all f g
  | .while c b => g c && b.all f g

/-- If every instruction in the program passes a check, then every instruction
    that runs does, and what such instructions leave alone is unchanged. -/
theorem Exec.checked {α : Type} {f : M.Instr → Bool} (g : M.State → α) (hg : ∀ i s, f i = true → g (M.step i s) = g s)
    {p : Prog M.Instr M.Cond} {s u : M.State} {n : Nat} (h : M.Exec ok p s u n) (hp : p.all f (fun _ => true) = true) :
    M.Exec (fun i s => ok i s ∧ f i = true) p s u n ∧ g u = g s := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | cons hi _ ih =>
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp ih
    obtain ⟨a, b⟩ := ih hp.2
    exact ⟨.cons ⟨hi, hp.1⟩ a, b.trans (hg _ _ hp.1)⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨a, b⟩ := ih₁ hp.1; obtain ⟨c, d⟩ := ih₂ hp.2
    exact ⟨.seq a c, d.trans b⟩
  | iteT hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨a, b⟩ := ih hp.1.2; exact ⟨.iteT hc a, b⟩
  | iteF hc _ ih =>
    simp only [Prog.all, Bool.and_eq_true] at hp
    obtain ⟨a, b⟩ := ih hp.2; exact ⟨.iteF hc a, b⟩
  | whileF hc => exact ⟨.whileF hc, rfl⟩
  | whileT hc _ _ ih₁ ih₂ =>
    have hb := hp
    simp only [Prog.all, Bool.and_eq_true] at hb
    obtain ⟨a, b⟩ := ih₁ hb.2; obtain ⟨c, d⟩ := ih₂ hp
    exact ⟨.whileT hc a c, d.trans b⟩

theorem Runs.checked {α : Type} {f : M.Instr → Bool} (g : M.State → α) (hg : ∀ i s, f i = true → g (M.step i s) = g s)
    {p : Prog M.Instr M.Cond} {s : M.State} {n : Nat} {Q : M.State → Prop} (h : M.Runs ok p s n Q)
    (hp : p.all f (fun _ => true) = true) : M.Runs (fun i s => ok i s ∧ f i = true) p s n (fun u => Q u ∧ g u = g s) := by
  obtain ⟨u, c, e, hc, hq⟩ := h
  obtain ⟨a, b⟩ := e.checked g hg hp
  exact ⟨u, c, a, hc, hq, b⟩

/-- Whatever no instruction changes, no program changes. -/
theorem Exec.preserves {α : Type} (g : M.State → α) (hg : ∀ i s, g (M.step i s) = g s)
    {p : Prog M.Instr M.Cond} {s u : M.State} {n : Nat} (h : M.Exec ok p s u n) : g u = g s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih.trans (hg _ _)
  | seq _ _ a b => exact b.trans a
  | iteT _ _ a => exact a
  | iteF _ _ a => exact a
  | whileF _ => rfl
  | whileT _ _ _ a b => exact b.trans a

/-- Straight-line code as a computation: every permission holds and `Q` holds at the end. -/
def Block (ok : M.Instr → M.State → Prop) : List M.Instr → M.State → (M.State → Prop) → Prop
  | [], s, Q => Q s
  | i :: is, s, Q => ok i s ∧ Block ok is (M.step i s) Q

variable {p q : Prog M.Instr M.Cond} {s : M.State} {n m : Nat} {P Q : M.State → Prop} {c : M.Cond}

theorem Runs.mono (h : M.Runs ok p s n P) (hn : n ≤ m) (hq : ∀ u, P u → Q u) :
    M.Runs ok p s m Q := by
  obtain ⟨u, c, e, hc, hu⟩ := h; exact ⟨u, c, e, by omega, hq _ hu⟩

theorem Runs.block {is : List M.Instr} (h : Block ok is s Q) :
    M.Runs ok (.block is) s is.length Q := by
  induction is generalizing s with
  | nil => exact ⟨s, 0, .nil, Nat.le_refl _, h⟩
  | cons i is ih =>
    obtain ⟨u, c, e, hc, hu⟩ := ih h.2
    exact ⟨u, c + 1, .cons h.1 e, by simpa using hc, hu⟩

theorem Runs.seq (h : M.Runs ok p s n (fun u => M.Runs ok q u m Q)) :
    M.Runs ok (.seq p q) s (n + m) Q := by
  obtain ⟨u, c, e, hc, v, d, f, hd, hv⟩ := h
  exact ⟨v, _, .seq e f, by omega, hv⟩

theorem Runs.ite (hp : M.test c s = true → M.Runs ok p s n Q)
    (hq : M.test c s = false → M.Runs ok q s n Q) : M.Runs ok (.ite c p q) s (n + 1) Q := by
  cases h : M.test c s
  · obtain ⟨u, d, e, hd, hu⟩ := hq h; exact ⟨u, _, .iteF h e, by omega, hu⟩
  · obtain ⟨u, d, e, hd, hu⟩ := hp h; exact ⟨u, _, .iteT h e, by omega, hu⟩

theorem Runs.iteT (h : M.test c s = true) (hp : M.Runs ok p s n Q) : M.Runs ok (.ite c p q) s (n + 1) Q := by
  obtain ⟨u, d, e, hd, hu⟩ := hp; exact ⟨u, _, .iteT h e, by omega, hu⟩

theorem Runs.iteF (h : M.test c s = false) (hq : M.Runs ok q s n Q) : M.Runs ok (.ite c p q) s (n + 1) Q := by
  obtain ⟨u, d, e, hd, hu⟩ := hq; exact ⟨u, _, .iteF h e, by omega, hu⟩

/-- The state after straight-line code. -/
def runBlock : List M.Instr → M.State → M.State
  | [], s => s
  | i :: is, s => runBlock is (M.step i s)

def okBlock : List M.Instr → M.State → Prop
  | [], _ => True
  | i :: is, s => ok i s ∧ okBlock is (M.step i s)

theorem block_of_run {is : List M.Instr} (h : okBlock (ok := ok) is s) (hq : Q (runBlock is s)) : Block ok is s Q := by
  induction is generalizing s with
  | nil => exact hq
  | cons i is ih => exact ⟨h.1, ih h.2 hq⟩

theorem Runs.assoc {r : Prog M.Instr M.Cond} (h : M.Runs ok (.seq (.seq p q) r) s (n + m) Q) :
    M.Runs ok (.seq p (.seq q r)) s (n + m) Q := by
  obtain ⟨u, c, e, hc, hu⟩ := h
  cases e with | seq a b => cases a with | seq a d => exact ⟨u, _, .seq a (.seq d b), by omega, hu⟩

/-- A loop whose body costs at most `m` and lowers a counter runs in linear time. -/
theorem Runs.loop (Inv : Nat → M.State → Prop)
    (body : ∀ k s, Inv k s → M.test c s = true → M.Runs ok p s m (fun u => ∃ k' < k, Inv k' u))
    {k : Nat} (h : Inv k s) :
    M.Runs ok (.while c p) s ((m + 1) * k + 1) (fun u => ∃ k', Inv k' u ∧ M.test c u = false) := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    cases ht : M.test c s
    · exact ⟨s, 1, .whileF ht, by omega, k, h, ht⟩
    · obtain ⟨u, a, e, ha, k', hk, hi⟩ := body k s h ht
      obtain ⟨v, b, f, hb, hv⟩ := ih k' hk hi
      refine ⟨v, _, .whileT ht e f, ?_, hv⟩
      have : (m + 1) * (k' + 1) ≤ (m + 1) * k := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this
      omega

end Isa
end VJson
