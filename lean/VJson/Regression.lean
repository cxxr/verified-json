import VJson.Arm.Proof
import VJson.Arm32.Proof
import VJson.X86.Proof
import VJson.X86_32.Proof
import VJson.Wasm.Proof
import VJson.Outcome
import VJson.Utf8
import VJson.Eval
import Lean.Elab.Command
import Lean.Util.CollectAxioms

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

/-! ## The assumptions can be met

For every target, any placement of the buffers that does not overlap or wrap,
any contents of the other registers and any other memory give a call that the
theorems apply to. -/

section Calls
variable {w : Nat}

def inR (b : BitVec w) (n : Nat) (a : BitVec w) : Prop := b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n
instance (b : BitVec w) (n : Nat) (a : BitVec w) : Decidable (inR b n a) := inferInstanceAs (Decidable (_ ∧ _))

/-- `m₀` with `src` written at `S` and `tab` at `T`. -/
def place (S T : BitVec w) (src tab : List Byte) (m₀ : Mem w) : Mem w := fun a =>
  if inR S src.length a then src.getD (a.toNat - S.toNat) 0
  else if inR T tab.length a then tab.getD (a.toNat - T.toNat) 0 else m₀ a

theorem dis {b b' : BitVec w} {n n' : Nat} (h : Region.Disjoint ⟨b, n⟩ ⟨b', n'⟩) (a : BitVec w) (h1 : inR b n a) : ¬ inR b' n' a :=
  fun h2 => h a.toNat ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩

variable {S T : BitVec w} {src tab : List Byte} {m₀ : Mem w}

theorem place_src (f : S.toNat + src.length ≤ 2 ^ w) : (place S T src tab m₀).Holds S src := by
  intro i b hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have e := addr_toNat (r := ⟨S, src.length⟩) f hlt
  simp only at e
  have : inR S src.length (S + BitVec.ofNat w i) := by constructor <;> rw [e] <;> omega
  simp only [place, this, ite_true, e, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hi]; rfl

theorem place_tab (f : T.toNat + tab.length ≤ 2 ^ w) (d : Region.Disjoint ⟨T, tab.length⟩ ⟨S, src.length⟩) :
    (place S T src tab m₀).Holds T tab := by
  intro i b hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have e := addr_toNat (r := ⟨T, tab.length⟩) f hlt
  simp only at e
  have h : inR T tab.length (T + BitVec.ofNat w i) := by constructor <;> rw [e] <;> omega
  simp only [place, dis d _ h, h, ite_true, ite_false, e, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hi]; rfl

theorem place_load {A : BitVec w} (f : A.toNat + 4 ≤ 2 ^ w) (d1 : ∀ a, inR A 4 a → ¬ inR S src.length a)
    (d2 : ∀ a, inR A 4 a → ¬ inR T tab.length a) : (place S T src tab m₀).load32 A = m₀.load32 A := by
  refine load32_congr f fun x h1 h2 => ?_
  simp only [place, d1 x ⟨h1, h2⟩, d2 x ⟨h1, h2⟩, ite_false]

theorem empty_dis (r : Region w) (b : BitVec w) : Region.Disjoint r ⟨b, 0⟩ := fun a _ h => by
  have := h.1; have := h.2; simp only at *; omega
theorem empty_dis' (r : Region w) (b : BitVec w) : Region.Disjoint ⟨b, 0⟩ r := fun a h _ => by
  have := h.1; have := h.2; simp only at *; omega

/-- A layout without a stack, except that the output may not cover the return address. -/
theorem valid {O S T R : BitVec w} {n size k r : Nat} {readOut aligned : Bool} (fS : S.toNat + n ≤ 2 ^ w) (fO : O.toNat + size ≤ 2 ^ w)
    (fT : T.toNat + k ≤ 2 ^ w) (fR : R.toNat + r ≤ 2 ^ w) (dOS : Region.Disjoint ⟨O, size⟩ ⟨S, n⟩)
    (dOT : Region.Disjoint ⟨O, size⟩ ⟨T, k⟩) (dOR : Region.Disjoint ⟨O, size⟩ ⟨R, r⟩) (hal : aligned = true → 4 ∣ O.toNat) :
    Layout.Valid { src := ⟨S, n⟩, out := ⟨O, size⟩, tab := ⟨T, k⟩, ret := ⟨R, r⟩, readOut := readOut, aligned := aligned } where
  src_fits := fS
  out_fits := fO
  tab_fits := fT
  args_fits := by simp
  frame_fits := by simp
  out_src := dOS
  out_tab := dOT
  out_args := empty_dis _ _
  out_frame := empty_dis _ _
  frame_src := empty_dis' _ _
  frame_tab := empty_dis' _ _
  frame_args := empty_dis' _ _
  ret_fits := fR
  out_ret := dOR
  frame_ret := empty_dis' _ _
  starts_aligned := fun h => ⟨hal h, by simp, by simp⟩

section
variable (O S T : BitVec 64) (src tab : List Byte) (size : Nat) (readOut aligned : Bool)
  (fS : S.toNat + src.length ≤ 2 ^ 64) (fO : O.toNat + size ≤ 2 ^ 64) (fT : T.toNat + tab.length ≤ 2 ^ 64)
  (dOS : Region.Disjoint ⟨O, size⟩ ⟨S, src.length⟩) (dOT : Region.Disjoint ⟨O, size⟩ ⟨T, tab.length⟩)
  (dTS : Region.Disjoint ⟨T, tab.length⟩ ⟨S, src.length⟩) (hal : aligned = true → 4 ∣ O.toNat)
include fS fO fT dOS dOT dTS hal

theorem call_aarch64 (x : Arm.Reg → BitVec 64) (m₀ : Mem 64) (h0 : x 0 = O) (h1 : x 1 = S) (h2 : (x 2).setWidth 32 = .ofNat 32 src.length) :
    Arm.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨0, 0⟩, readOut := readOut, aligned := aligned }
      src tab ⟨x, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩

/-- The return address is on the stack, so the output has to avoid it. -/
theorem call_x86_64 (x : X86.Reg → BitVec 64) (v : Fin 16 → BitVec 64) (m₀ : Mem 64) (h0 : x 7 = O) (h1 : x 6 = S)
    (h2 : (x 2).setWidth 32 = .ofNat 32 src.length) (fsp : (x 4).toNat + 8 ≤ 2 ^ 64) (dsp : Region.Disjoint ⟨O, size⟩ ⟨x 4, 8⟩) :
    X86.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨x 4, 8⟩, readOut := readOut, aligned := aligned }
      src tab ⟨x, v, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT fsp dOS dOT dsp hal, rfl, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS, rfl, rfl⟩
end

section
variable (O S T : BitVec 32) (src tab : List Byte) (size : Nat) (readOut aligned : Bool)
  (fS : S.toNat + src.length ≤ 2 ^ 32) (fO : O.toNat + size ≤ 2 ^ 32) (fT : T.toNat + tab.length ≤ 2 ^ 32)
  (dOS : Region.Disjoint ⟨O, size⟩ ⟨S, src.length⟩) (dOT : Region.Disjoint ⟨O, size⟩ ⟨T, tab.length⟩)
  (dTS : Region.Disjoint ⟨T, tab.length⟩ ⟨S, src.length⟩) (hal : aligned = true → 4 ∣ O.toNat)
include fS fO fT dOS dOT dTS hal

theorem call_armv7 (x : Arm32.Reg → BitVec 32) (d : Fin 16 → BitVec 32 × BitVec 32) (m₀ : Mem 32) (h0 : x 0 = O) (h1 : x 1 = S)
    (h2 : x 2 = .ofNat 32 src.length) :
    Arm32.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨0, 0⟩, readOut := readOut, aligned := aligned }
      src tab ⟨x, d, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩

theorem call_wasm (l : Wasm.Local → BitVec 32) (m₀ : Mem 32) (h0 : l 0 = O) (h1 : l 1 = S) (h2 : l 2 = .ofNat 32 src.length) :
    Wasm.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨0, 0⟩, readOut := readOut, aligned := aligned }
      src tab ⟨l, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩

/-- Any stack pointer with 48 bytes below it, and buffers outside the frame, the return address and the arguments. -/
theorem call_i686 (args : Nat) (r : X86_32.Reg → BitVec 32) (here : BitVec 32) (m₀ : Mem 32) (SP : BitVec 32) (h4 : r 4 = SP) (room : 48 ≤ SP.toNat)
    (hargs : 3 ≤ args) (fsp : SP.toNat + (4 + 4 * args) ≤ 2 ^ 32) (hsp : aligned = true → 4 ∣ SP.toNat)
    (dO : ∀ a, SP.toNat - 48 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (O.toNat ≤ a ∧ a < O.toNat + size))
    (dS : ∀ a, SP.toNat - 48 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (S.toNat ≤ a ∧ a < S.toNat + src.length))
    (dT : ∀ a, SP.toNat - 48 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (T.toNat ≤ a ∧ a < T.toNat + tab.length))
    (a0 : m₀.load32 (SP + .ofNat 32 4) = O) (a1 : m₀.load32 (SP + .ofNat 32 8) = S) (a2 : m₀.load32 (SP + .ofNat 32 12) = .ofNat 32 src.length) :
    X86_32.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, args := ⟨SP + .ofNat 32 4, 4 * args⟩, ret := ⟨SP, 4⟩,
                  frame := ⟨SP - .ofNat 32 48, 48⟩, readOut := readOut, aligned := aligned } args src tab
      ⟨r, place S T src tab m₀, T, here⟩ := by
  have hlt := SP.isLt
  have eF : (SP - BitVec.ofNat 32 48).toNat = SP.toNat - 48 := by bv_omega
  have eA : (SP + BitVec.ofNat 32 4).toNat = SP.toNat + 4 := by bv_omega
  have load : ∀ k, k + 4 ≤ 4 + 4 * args → (place S T src tab m₀).load32 (SP + .ofNat 32 k) = m₀.load32 (SP + .ofNat 32 k) := by
    intro k hk
    have e := addr_toNat (r := ⟨SP, 4 + 4 * args⟩) fsp (i := k) (by simp only; omega)
    simp only at e
    refine place_load (by rw [e]; omega) (fun a h => ?_) (fun a h => ?_)
    · have := h.1; have := h.2; rw [e] at *; exact dS _ (by omega) (by omega)
    · have := h.1; have := h.2; rw [e] at *; exact dT _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩
  · constructor
    case starts_aligned => intro h; have h1 := hal h; have h2 := hsp h; refine ⟨h1, ?_, ?_⟩ <;> simp only [eA, eF] <;> omega
    all_goals first
      | assumption
      | (simp only [eA, eF]; omega)
      | (intro a h1 h2
         have := h1.1; have := h1.2; have := h2.1; have := h2.2
         simp only [eA, eF] at *
         first
           | omega
           | exact dO a (by omega) (by omega) ⟨by omega, by omega⟩
           | exact dS a (by omega) (by omega) ⟨by omega, by omega⟩
           | exact dT a (by omega) (by omega) ⟨by omega, by omega⟩)
  · simp only [h4]; exact room
  · simp only [h4]
  · simp only [h4]
  · simp only [h4]
  · simp only [h4]; rw [load 4 (by omega)]; exact a0
  · simp only [h4]; rw [load 8 (by omega)]; exact a1
  · simp only [h4]; rw [load 12 (by omega)]; exact a2
end

/-- And the i686 argument words can be laid out at any stack pointer. -/
theorem args_i686 (SP a b c d : BitVec 32) (f : SP.toNat + 20 ≤ 2 ^ 32) (m : Mem 32) :
    ∃ m₀ : Mem 32, m₀.load32 (SP + .ofNat 32 4) = a ∧ m₀.load32 (SP + .ofNat 32 8) = b ∧
      m₀.load32 (SP + .ofNat 32 12) = c ∧ m₀.load32 (SP + .ofNat 32 16) = d := by
  have e : ∀ k, k < 20 → (SP + BitVec.ofNat 32 k).toNat = SP.toNat + k := fun k hk => addr_toNat (r := ⟨SP, 20⟩) f hk
  have e4 := e 4 (by omega); have e8 := e 8 (by omega); have e12 := e 12 (by omega); have e16 := e 16 (by omega)
  refine ⟨(((m.store32 (SP + .ofNat 32 4) a).store32 (SP + .ofNat 32 8) b).store32 (SP + .ofNat 32 12) c).store32 (SP + .ofNat 32 16) d, ?_, ?_, ?_, ?_⟩
  · rw [load32_store32_ne (by omega) (by omega) (by omega), load32_store32_ne (by omega) (by omega) (by omega),
      load32_store32_ne (by omega) (by omega) (by omega), load32_store32 (by omega)]
  · rw [load32_store32_ne (by omega) (by omega) (by omega), load32_store32_ne (by omega) (by omega) (by omega), load32_store32 (by omega)]
  · rw [load32_store32_ne (by omega) (by omega) (by omega), load32_store32 (by omega)]
  · rw [load32_store32 (by omega)]
end Calls

/-! ## The model rejects bad programs

Each of these runs the real parser after some harmless-looking instructions.
All of them compute the right answer and restore what they changed or change
nothing the calling convention protects. None of them has an execution. -/

/-- If the first instruction is not permitted, nothing that follows can help. -/
theorem no_run {M : Isa} {ok : M.Instr → M.State → Prop} {i : M.Instr} {is : List M.Instr} {p : Prog M.Instr M.Cond} {s : M.State}
    (h : ¬ ok i s) (n : Nat) (Q : M.State → Prop) : ¬ M.Runs ok (.seq (.block (i :: is)) p) s n Q := by
  rintro ⟨u, c, e, _⟩
  cases e with | seq a _ => cases a with | cons hok _ => exact h hok

/-- Reading one byte past the input and ignoring it. -/
theorem probe_rejected {L : Layout 64} {src tab : List Byte} {t : Arm.State} (h : Arm.Call L src tab t)
    (outside : ¬ L.CanRead (L.src.base + .ofNat 64 src.length).toNat 1) (hn : src.length < 2 ^ 32) (n : Nat) (Q : Arm.State → Prop) :
    ¬ Arm.isa.Runs (Arm.safe L) (.seq (.block [.ldrb 9 1 2]) Arm.parse) t n Q := by
  refine no_run (M := Arm.isa) (fun ⟨hok, _⟩ => outside ?_) n Q
  have : t.index 2 0 = .ofNat 64 src.length := by
    simp only [Arm.State.index, h.arg_len, index_eq, Nat.pow_zero, Nat.one_mul, Core.toNat_ofNat hn]
  simpa only [Arm.ok, h.arg_src, this] using hok

/-- Reading the return address, which would let it leak. -/
theorem return_address_rejected {L : Layout 64} {src tab : List Byte} {t : X86.State} (h : X86.Call L src tab t)
    (apart : ¬ L.src.Has (t.r 4).toNat 1 ∧ ¬ L.tab.Has (t.r 4).toNat 1) (zero : t.r 0 = 0) (n : Nat) (Q : X86.State → Prop) :
    ¬ X86.isa.Runs (X86.safe L) (.seq (.block [.loadb 0 4 0]) X86.parse) t n Q := by
  refine no_run (M := X86.isa) (fun ⟨⟨_, hok⟩, _⟩ => ?_) n Q
  have hret : L.ret.Has (t.r 4).toNat 1 := by rw [h.return_slot]; constructor <;> simp only <;> omega
  have e : t.r 4 + t.r 0 = t.r 4 := by rw [zero]; exact BitVec.add_zero _
  rw [e] at hok
  rcases hok with hok | ⟨_, hok⟩ | hok | hok | hok
  · exact apart.1 hok
  · exact h.layout.out_ret _ hok hret
  · exact apart.2 hok
  · have := hok.1; have := hok.2; rw [h.no_args] at this; omega
  · exact h.layout.frame_ret _ hok hret

/-- Overwriting the caller's d8, which the calling convention protects. -/
theorem d8_rejected {L : Layout 32} {t : Arm32.State} (n : Nat) (Q : Arm32.State → Prop) :
    ¬ Arm32.isa.Runs (Arm32.safe L) (.seq (.block [.save 8 0 1]) Arm32.parse) t n Q :=
  no_run (M := Arm32.isa) (fun h => absurd h.2 (by decide)) n Q

/-- `mov r12, pc; mov pc, r1; mov pc, r12`: jumping into the input. -/
theorem pc_rejected {L : Layout 32} {t : Arm32.State} (n : Nat) (Q : Arm32.State → Prop) :
    ¬ Arm32.isa.Runs (Arm32.safe L) (.seq (.block [.mov 12 15, .mov 15 1, .mov 15 12]) Arm32.parse) t n Q :=
  no_run (M := Arm32.isa) (fun h => absurd h.2 (by decide)) n Q

/-- Pointing rsp at the input for a moment, where a signal would write. -/
theorem sp_rejected {L : Layout 64} {t : X86.State} (n : Nat) (Q : X86.State → Prop) :
    ¬ X86.isa.Runs (X86.safe L) (.seq (.block [.mov 4 6, .save 3 4, .restore 4 3]) X86.parse) t n Q :=
  no_run (M := X86.isa) (fun h => absurd h.2 (by decide)) n Q

/-- Reading back the string decoder's output buffer, when the layout says it may not be read. -/
theorem read_back_rejected {L : Layout 64} {src tab : List Byte} {t : Arm.State} (h : Arm.Call L src tab t) (hr : L.readOut = false)
    (apart : ¬ L.src.Has (L.out.base + .ofNat 64 0).toNat 4 ∧ ¬ L.tab.Has (L.out.base + .ofNat 64 0).toNat 4) (n : Nat) (Q : Arm.State → Prop) :
    ¬ Arm.isa.Runs (Arm.safe L) (.seq (.block [.ldr 9 0 0]) Arm.unescape) t n Q := by
  refine no_run (M := Arm.isa) (fun ⟨⟨_, hok⟩, _⟩ => ?_) n Q
  simp only [h.arg_out] at hok
  rcases hok with hok | ⟨hok, _⟩ | hok | hok | hok
  · exact apart.1 hok
  · rw [hr] at hok; cases hok
  · exact apart.2 hok
  · have := hok.1; have := hok.2; rw [h.no_stack.1] at this; omega
  · have := hok.1; have := hok.2; rw [h.no_stack.2] at this; omega

/-! ## The contract rejects wrong answers -/

/-- Only one offset is right. For `[1,]` it is 3. -/
example : ¬ StopsAt (bytes "[1,]") 2 := by
  have h : StopsAt (bytes "[1,]") 3 := by
    obtain ⟨off, e, hs, _⟩ := reject_exact (src := bytes "[1,]") (cap := 4) (run_reach 4 10 _) (by decide +kernel)
    have : (run 4 10 (.init (bytes "[1,]"))).pos = 4 := by decide +kernel
    rw [this] at e
    have : off = 3 := by omega
    exact this ▸ hs
  exact fun h' => absurd (h.unique h') (by decide)

/-! ## Nothing is assumed beyond Lean's standard axioms -/

/-- Every constant of every module here, not only the final theorems. -/
elab "#check_all_axioms" : command => do
  let header := (← Lean.getEnv).header
  let mut count : Nat := 0
  for module in header.moduleNames, data in header.moduleData do
    if (`VJson).isPrefixOf module then
      for name in data.constNames do
        count := count + 1
        for ax in ← Lean.collectAxioms name do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "{name} depends on {ax}"
  if count < 1000 then throwError "only {toString count} constants found"
  Lean.logInfo m!"{count} constants use only the standard axioms"

#check_all_axioms

end VJson.Regression

