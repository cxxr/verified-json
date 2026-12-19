import VJson.Arm.Proof
import VJson.Arm32.Proof
import VJson.X86.Proof
import VJson.X86_32.Proof
import VJson.Wasm.Proof

/-! Checks on the proofs themselves: the specification says yes and no where it
    should, the theorems' assumptions can be met, the model rejects a bad
    access, and nothing rests on an unexpected axiom. -/

namespace VJson.Regression

/-! ## The specification on concrete inputs -/

/-- Run the automaton for at most `fuel` steps. -/
def run (cap : Nat) : Nat → Cfg → Cfg
  | 0, x => x
  | n + 1, x => if x.st.live then run cap n (x.adv cap) else x

theorem run_reach (cap n : Nat) (x : Cfg) : Reach cap x (run cap n x) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    simp only [run]; split
    · exact .step (by assumption) (ih _)
    · exact .refl

def result (s : String) : St × List Entry :=
  let src := s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat
  let y := run src.length (2 * src.length + 2) (.init src)
  (y.st, y.tape)

def bytes (s : String) : List Byte := s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat

theorem document_of_result {s : String} {t : List Entry} (h : result s = (.accept, t)) : Document (bytes s) t := by
  simp only [result, Prod.mk.injEq] at h
  rw [← h.2]; exact sound (run_reach _ _ _) h.1

theorem not_document_of_result {s : String} (h : (result s).1 = .reject) (t : List Entry) : ¬ Document (bytes s) t := by
  intro d
  have r := run_reach (bytes s).length (2 * (bytes s).length + 2) (.init (bytes s))
  have hs : (run (bytes s).length (2 * (bytes s).length + 2) (.init (bytes s))).st = .reject := h
  by_cases hk : t.length ≤ (bytes s).length
  · obtain ⟨y, a, b, _⟩ := (complete_run d).1 hk
    have := a.unique r (by rw [b]; rfl) (by rw [hs]; rfl)
    rw [this, hs] at b; cases b
  · obtain ⟨y, a, b⟩ := (complete_run (cap := (bytes s).length) d).2 (by omega)
    have := a.unique r (by rw [b]; rfl) (by rw [hs]; rfl)
    rw [this, hs] at b; cases b

example : Document (bytes "[1,{\"a\":null}]") [⟨0, 5⟩, ⟨1, 2⟩, ⟨3, 5⟩, ⟨4, 7⟩, ⟨8, 12⟩] := document_of_result (by decide +kernel)
example : Document (bytes " -1.5e+3 ") [⟨1, 8⟩] := document_of_result (by decide +kernel)
example : Document (bytes "\"\\ud83d\\ude00é\"") [⟨0, 16⟩] := document_of_result (by decide +kernel)
-- duplicate keys are left to the caller
example : Document (bytes "{\"a\":1,\"a\":2}") [⟨0, 5⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 10⟩, ⟨11, 12⟩] := document_of_result (by decide +kernel)

example : ∀ s ∈ ["", "[", "[1,]", "[1}", "01", "1.", "nul", "{\"a\"}", "\"\\ud800\"", "\"\\udc00\"", "\"\t\"", "[]]", "[[[[[[[[[[[[[[[[[", "\uFEFF1"],
    ∀ t, ¬ Document (bytes s) t := by
  have key : ∀ s ∈ ["", "[", "[1,]", "[1}", "01", "1.", "nul", "{\"a\"}", "\"\\ud800\"", "\"\\udc00\"", "\"\t\"", "[]]", "[[[[[[[[[[[[[[[[[", "\uFEFF1"],
    (result s).1 = .reject := by decide +kernel
  exact fun s hs => not_document_of_result (key s hs)

/-! ## The assumptions can be met -/

/-- For every input there is a call the AArch64 theorem applies to. -/
theorem call_exists (src tab : List Byte) (cap : Nat) (h₁ : src.length ≤ 2 ^ 31) (h₂ : 8 * cap ≤ 2 ^ 35) (h₃ : tab.length ≤ 2 ^ 16) :
    ∃ L t, Arm.Call L src tab t ∧ t.w 3 = .ofNat 32 cap ∧ L.out.size = 8 * cap := by
  let S : BitVec 64 := .ofNat 64 (2 ^ 40)
  let O : BitVec 64 := .ofNat 64 (2 ^ 41)
  let T : BitVec 64 := .ofNat 64 (2 ^ 42)
  let L : Layout 64 := { src := ⟨S, src.length⟩, out := ⟨O, 8 * cap⟩, tab := ⟨T, tab.length⟩ }
  let m : Mem 64 := fun a => if 2 ^ 42 ≤ a.toNat then tab.getD (a.toNat - 2 ^ 42) 0 else src.getD (a.toNat - 2 ^ 40) 0
  have eS : S.toNat = 2 ^ 40 := by decide
  have eO : O.toNat = 2 ^ 41 := by decide
  have eT : T.toNat = 2 ^ 42 := by decide
  refine ⟨L, { x := fun r => if r = 0 then O else if r = 1 then S else if r = 2 then .ofNat 64 src.length else .ofNat 64 cap
               mem := m, table := T }, ?_, ?_, rfl⟩
  · refine ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · constructor <;> simp only [Region.Disjoint, Region.Has, L, eS, eO, eT, BitVec.toNat_zero] <;> omega
    · simp +decide only [Arm.State.w, ite_false, ite_true]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · intro i b hi
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      have e := addr_toNat (r := L.src) (by simp only [L, eS]; omega) hlt
      simp only [L] at e
      simp only [m, L, e, eS, show ¬ 2 ^ 42 ≤ 2 ^ 40 + i by omega, ite_false, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hi]
      rfl
    · intro i b hi
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      have e := addr_toNat (r := L.tab) (by simp only [L, eT]; omega) hlt
      simp only [L] at e
      simp only [m, L, e, eT, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hi]
      rfl
  · simp +decide only [Arm.State.w, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-! ## The model rejects a bad access -/

/-- Reading one byte past the input first, and ignoring it, changes no result.
    It still leaves the program without any execution. -/
theorem probe_rejected {L : Layout 64} {src tab : List Byte} {t : Arm.State} (h : Arm.Call L src tab t)
    (outside : ¬ L.CanRead (L.src.base + .ofNat 64 src.length).toNat 1) (hn : src.length < 2 ^ 32) (n : Nat) (Q : Arm.State → Prop) :
    ¬ Arm.isa.Runs (Arm.ok L) (.seq (.block [.ldrb 9 1 2]) Arm.parse) t n Q := by
  rintro ⟨u, c, e, _⟩
  cases e with
  | seq a _ =>
    cases a with
    | cons hok _ =>
      have : t.index 2 0 = .ofNat 64 src.length := by
        simp only [Arm.State.index, h.arg_len, index_eq, Nat.pow_zero, Nat.one_mul, Core.toNat_ofNat hn]
      simp only [Arm.ok, h.arg_src, this] at hok
      exact outside hok

/-! ## Nothing is assumed beyond Lean's standard axioms -/

/-- info: 'VJson.Arm.parse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Arm.parse_correct
/-- info: 'VJson.Arm.unescape_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Arm.unescape_correct
/-- info: 'VJson.Arm32.parse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Arm32.parse_correct
/-- info: 'VJson.Arm32.unescape_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Arm32.unescape_correct
/-- info: 'VJson.X86.parse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X86.parse_correct
/-- info: 'VJson.X86.unescape_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X86.unescape_correct
/-- info: 'VJson.X86_32.parse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X86_32.parse_correct
/-- info: 'VJson.X86_32.unescape_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms X86_32.unescape_correct
/-- info: 'VJson.Wasm.parse_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wasm.parse_correct
/-- info: 'VJson.Wasm.unescape_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wasm.unescape_correct

end VJson.Regression
