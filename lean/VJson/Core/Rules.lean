import VJson.Core.Isa

/-! More proof rules (untrusted, proven): loops one turn at a time, and what a
    program leaves alone because no instruction in it names it. -/

namespace VJson

namespace Isa
variable {M : Isa} {ok : M.Instr → M.State → Prop} {p : Prog M.Instr M.Cond} {s : M.State} {n m : Nat} {Q : M.State → Prop} {c : M.Cond}

theorem Runs.whileF (h : M.test c s = false) (hq : Q s) : M.Runs ok (.while c p) s 1 Q := ⟨s, 1, .whileF h, Nat.le_refl _, hq⟩

theorem Runs.whileT (h : M.test c s = true) (hb : M.Runs ok p s n (fun u => M.Runs ok (.while c p) u m Q)) :
    M.Runs ok (.while c p) s (n + m + 1) Q := by
  obtain ⟨u, a, e, ha, v, b, f, hb, hv⟩ := hb
  exact ⟨v, _, .whileT h e f, by omega, hv⟩

theorem Block.mono {is : List M.Instr} {P : M.State → Prop} (h : Block ok is s P) (hq : ∀ u, P u → Q u) : Block ok is s Q := by
  induction is generalizing s with
  | nil => exact hq _ h
  | cons i is ih => exact ⟨h.1, ih h.2⟩

theorem Block.append {is js : List M.Instr} (h : Block ok is s (fun u => Block ok js u Q)) : Block ok (is ++ js) s Q := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ⟨h.1, ih h.2⟩

/-- If every instruction keeps to a relation, so does the program. -/
theorem Exec.relates {f : M.Instr → Bool} (R : M.State → M.State → Prop) (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (hg : ∀ i s, f i = true → R s (M.step i s)) {u : M.State} (h : M.Exec ok p s u n) (hp : p.all f (fun _ => true) = true) : R s u := by
  induction h with
  | nil => exact refl _
  | cons _ _ ih =>
    simp only [Prog.all, List.all_cons, Bool.and_eq_true] at hp ih
    exact trans (hg _ _ hp.1) (ih hp.2)
  | seq _ _ a b => simp only [Prog.all, Bool.and_eq_true] at hp; exact trans (a hp.1) (b hp.2)
  | iteT _ _ a => simp only [Prog.all, Bool.and_eq_true] at hp; exact a hp.1.2
  | iteF _ _ a => simp only [Prog.all, Bool.and_eq_true] at hp; exact a hp.2
  | whileF _ => exact refl _
  | whileT _ _ _ a b =>
    have hb := hp
    simp only [Prog.all, Bool.and_eq_true] at hb
    exact trans (a hb.2) (b hp)

end Isa

namespace Core

/-- The instruction writes no register but those in `R`, no variable but those in `V`, and no memory unless `o`. -/
def only (R : List Reg) (V : List Var) (o : Bool) : Instr → Bool
  | .li d _ | .mov d _ | .addi d _ | .subi d _ | .add d _ | .sub d _ | .shl d _ | .shr d _ | .low d _
  | .ldsrc d _ | .ldtab d _ | .ldw d _ _ | .ldv d _ | .plain d _ => R.contains d
  | .stv i _ => V.contains i
  | .tick => true
  | .stw .. | .stb .. => o

structure Same (R : List Reg) (V : List Var) (o : Bool) (s u : State) : Prop where
  r : ∀ q, R.contains q = false → u.r q = s.r q
  v : ∀ i, V.contains i = false → u.v i = s.v i
  out : o = false → u.out = s.out
  src : u.src = s.src
  tab : u.tab = s.tab
  size : u.size = s.size

theorem same_step {R V o} (i : Instr) (s : State) (h : only R V o i = true) : Same R V o s (step i s) := by
  have reg : ∀ d x, R.contains d = true → Same R V o s (s.set d x) := fun d x h =>
    ⟨fun q hq => by
      have : q ≠ d := by rintro rfl; rw [h] at hq; cases hq
      simp only [State.set, this, ite_false], fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  cases i with
  | tick => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  | stw k f v => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h' => (by simp only [only] at h; rw [h] at h'; cases h'), rfl, rfl, rfl⟩
  | stb j off v => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h' => (by simp only [only] at h; rw [h] at h'; cases h'), rfl, rfl, rfl⟩
  | stv i a =>
    refine ⟨fun _ _ => rfl, fun j hj => ?_, fun _ => rfl, rfl, rfl, rfl⟩
    have : j ≠ i := by rintro rfl; simp only [only] at h; rw [h] at hj; cases hj
    simp only [step, State.setV, this, ite_false]
  | _ => exact reg _ _ h

theorem Same.refl {R V o} (s : State) : Same R V o s s := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem Same.trans {R V o} {s u w : State} (h : Same R V o s u) (h' : Same R V o u w) : Same R V o s w :=
  ⟨fun q hq => (h'.r q hq).trans (h.r q hq), fun i hi => (h'.v i hi).trans (h.v i hi), fun e => (h'.out e).trans (h.out e),
    h'.src.trans h.src, h'.tab.trans h.tab, h'.size.trans h.size⟩

theorem exec_same {R V o} {p : P} {s u : State} {n : Nat} (h : isa.Exec ok p s u n) (hp : p.all (only R V o) (fun _ => true) = true) :
    Same R V o s u := by
  exact h.relates (Same R V o) .refl (fun h h' => h.trans h') (fun i s hi => same_step i s hi) hp

theorem runs_same (R : List Reg) (V : List Var) (o : Bool) {p : P} {s : State} {n : Nat} {Q : State → Prop}
    (h : isa.Runs ok p s n Q) (hp : p.all (only R V o) (fun _ => true) = true) : isa.Runs ok p s n (fun u => Q u ∧ Same R V o s u) := by
  obtain ⟨u, c, e, hc, hq⟩ := h
  exact ⟨u, c, e, hc, hq, exec_same e hp⟩

theorem block_run {is : List Instr} {s : State} {Q : State → Prop} {n : Nat} (hn : is.length ≤ n) (h : Isa.Block (M := isa) ok is s Q) :
    isa.Runs ok (.block is) s n Q := (Isa.Runs.block h).mono hn fun _ h => h

theorem nop {s : State} {Q : State → Prop} {n : Nat} (h : Q s) : isa.Runs ok (.block []) s n Q :=
  block_run (Nat.zero_le _) h

end Core
end VJson
