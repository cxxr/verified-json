import VJson.Arm.Proof
import VJson.Arm32.Proof
import VJson.X86.Proof
import VJson.X86_32.Proof
import VJson.Wasm.Proof
import VJson.Java.Proof
import VJson.Outcome
import VJson.Strict
import VJson.Arm.Changing
import VJson.Arm32.Changing
import VJson.X86.Changing
import VJson.X86_32.Changing
import VJson.Wasm.Changing
import VJson.Utf8
import VJson.Eval

/-! Checks on the proofs themselves: the specification says yes and no where it
    should, the theorems' assumptions can be met and the model rejects a bad
    access. -/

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

theorem accepts_nested : Document (bytes "[1,{\"a\":null}]") [⟨0, 5⟩, ⟨1, 2⟩, ⟨3, 5⟩, ⟨4, 7⟩, ⟨8, 12⟩] := document_of_result (by decide +kernel)
theorem accepts_number : Document (bytes " -1.5e+3 ") [⟨1, 8⟩] := document_of_result (by decide +kernel)
theorem accepts_escapes : Document (bytes "\"\\ud83d\\ude00é\"") [⟨0, 16⟩] := document_of_result (by decide +kernel)
/-- The eight short escapes, as numbers from RFC 8259 section 7. The program's tables are computed from `simpleEscape`, so no proof would notice a slip in it. -/
theorem short_escapes : ∀ b : Byte, simpleEscape b =
    ([(0x22, 0x22), (0x5C, 0x5C), (0x2F, 0x2F), (0x62, 0x08), (0x66, 0x0C), (0x6E, 0x0A), (0x72, 0x0D), (0x74, 0x09)].lookup b.toNat).map (.ofNat 8) := by decide

-- `Document` says nothing about repeated keys
theorem accepts_repeated_keys : Document (bytes "{\"a\":1,\"a\":2}") [⟨0, 5⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 10⟩, ⟨11, 12⟩] := document_of_result (by decide +kernel)

theorem rejects_invalid : ∀ s ∈ ["", "[", "[1,]", "[1}", "01", "1.", "nul", "{\"a\"}", "\"\\ud800\"", "\"\\udc00\"", "\"\t\"", "[]]", "[[[[[[[[[[[[[[[[[", "\uFEFF1"],
    ∀ t, ¬ Document (bytes s) t := by
  have key : ∀ s ∈ ["", "[", "[1,]", "[1}", "01", "1.", "nul", "{\"a\"}", "\"\\ud800\"", "\"\\udc00\"", "\"\t\"", "[]]", "[[[[[[[[[[[[[[[[[", "\uFEFF1"],
    (result s).1 = .reject := by decide +kernel
  exact fun s hs => not_document_of_result (key s hs)

/-! ## Repeated keys -/

section Strict

/-! First the definitions, without the program or its proof. `alone` looks at
    every pair of keys of every object. -/

def isBox (src : List Byte) (e : Entry) : Bool := src[e.start]? == some (ch '[') || src[e.start]? == some (ch '{')

def after (src : List Byte) (t : List Entry) (i : Nat) : Nat :=
  match t[i]? with
  | some e => if isBox src e then e.stop else i + 1
  | none => i + 1

def keysFrom (src : List Byte) (t : List Entry) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, i, j => if i < j then i :: keysFrom src t f (after src t (i + 1)) j else []

theorem isBox_iff {src e} : isBox src e = true ↔ IsBox src e := by simp [isBox, IsBox, IsArray, IsObject]

theorem after_eq {src t i j} (h : After src t i j) : after src t i = j := by
  obtain ⟨e, h1, h2, h3⟩ := h
  simp only [after, h1]
  split
  · exact (h2 (isBox_iff.mp ‹_›)).symm
  · exact (h3 fun h => ‹¬ _› (isBox_iff.mpr h)).symm

theorem keysFrom_eq {src t i j ks} (h : Keys src t i j ks) : ∀ f, j - i ≤ f → keysFrom src t f i j = ks := by
  induction h with
  | nil => intro f _; cases f <;> simp [keysFrom]
  | @cons i m j ks a hm h ih =>
    intro f hf
    have := h.le
    cases f with
    | zero => omega
    | succ f => simp only [keysFrom, show i < j by omega, ite_true, after_eq a, ih f (by omega)]

def text (src : List Byte) (t : List Entry) (i : Nat) : List Byte := unesc (slice src ((ent t i).start + 1) ((ent t i).stop - 1))

def alone (src : List Byte) (t : List Entry) : Bool := (List.range t.length).all fun j =>
  src[(ent t j).start]? != some (ch '{') ||
    let ks := keysFrom src t (ent t j).stop (j + 1) (ent t j).stop
    ks.all fun x => ks.all fun y => text src t x != text src t y || x == y

theorem alone_sound {src : List Byte} {t : List Entry} (h : alone src t = true) : ∀ j i, ¬ Repeats src t j i := by
  rintro j i ⟨ks, i', a, b, ⟨o, h1, h2, h3⟩, m1, m2, hlt, ha, hb, d, c1, c2⟩
  have hj := (List.getElem?_eq_some_iff.mp h1).1
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [ent_some h1, keysFrom_eq h3 _ (Nat.sub_le _ _), Bool.or_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq, ne_eq] at this
  rcases this with this | this
  · exact this h2
  · rcases this i' m1 i m2 with this | this
    · exact this (by simp only [text, ent_some ha, ent_some hb, unesc_chars c1, unesc_chars c2])
    · omega

-- keys may recur in different objects, as values, and in another case
theorem strict_accepts : ∀ s ∈ ["{\"a\":{\"a\":1},\"b\":[{\"a\":1},{\"a\":2}]}", "{\"\":0,\"a\":\"a\",\"A\":1,\"aa\":2}", "{}", "[\"a\",\"a\"]"], ∃ t, StrictDocument (bytes s) t := by
  have key : ∀ s ∈ ["{\"a\":{\"a\":1},\"b\":[{\"a\":1},{\"a\":2}]}", "{\"\":0,\"a\":\"a\",\"A\":1,\"aa\":2}", "{}", "[\"a\",\"a\"]"],
    (result s).1 = .accept ∧ alone (bytes s) (result s).2 = true := by decide +kernel
  exact fun s hs => ⟨_, document_of_result (Prod.ext (key s hs).1 rfl), alone_sound (key s hs).2⟩

/-- The same text in another spelling is a repeat. -/
theorem repeats_escaped : Repeats (bytes "{\"a\":1,\"\\u0061\":2}") [⟨0, 5⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 15⟩, ⟨16, 17⟩] 0 3 := by
  have h1 : hex4 (ch '0') (ch '0') (ch '6') (ch '1') = some 0x61 := by decide
  refine ⟨[1, 3], 1, _, _, ⟨_, rfl, by simp only [IsObject]; decide +kernel, ?_⟩, by simp, by simp, by decide, rfl, rfl, [0x61], ?_, ?_⟩
  · refine .cons (m := 3) ⟨_, rfl, fun h => ?_, fun _ => rfl⟩ (by decide) (.cons (m := 5) ⟨_, rfl, fun h => ?_, fun _ => rfl⟩ (by decide) .nil)
    · exact absurd h (not_box (c := ch '1') (by decide +kernel) (by decide) (by decide))
    · exact absurd h (not_box (c := ch '2') (by decide +kernel) (by decide) (by decide))
  · have : slice (bytes "{\"a\":1,\"\\u0061\":2}") 2 3 = utf8 0x61 ++ [] := by decide +kernel
    show Chars (slice _ 2 3) _
    rw [this]; exact .plain (by unfold IsScalar; omega) (by decide) (by decide) (by decide) .nil
  · have : slice (bytes "{\"a\":1,\"\\u0061\":2}") 8 14 = ch '\\' :: ch 'u' :: ch '0' :: ch '0' :: ch '6' :: ch '1' :: [] := by decide +kernel
    show Chars (slice _ 8 14) _
    rw [this]; exact .unicode h1 (by unfold IsScalar; omega) .nil

/-! Then the program, run by the interpreter. By `result_of_answer` its answers
    mean what the contract says. -/

open Core

instance (i : Instr) (s : State) : Decidable (ok i s) := by cases i <;> unfold ok <;> infer_instance

def start (s : String) (cap : Nat) : State :=
  { r := fun q => if q = N then .ofNat 32 (bytes s).length else if q = CAP then .ofNat 32 cap else 7, v := fun _ => 7,
    src := bytes s, tab := strictTable, out := fun _ => 0xAB, size := 8 * cap }

/-- With vectors, unless `wide` says otherwise. -/
def strictAnswer (s : String) (cap : Nat) (wide : Bool := true) : Option Int :=
  (Isa.eval isa (fun i s => decide (ok i s)) (4 * s.length + 40) (parseStrict wide) (start s cap)).map fun (u, _) => (u.r K).toInt

theorem result_of_answer {s : String} {cap : Nat} {r : Int} {wide : Bool} (h : strictAnswer s cap wide = some r) (hn : (bytes s).length < 2 ^ 31 - 1) (hcap : cap < 2 ^ 31) :
    ∃ m v, v.toInt = r ∧ StrictResult (bytes s) cap m v := by
  simp only [strictAnswer, Option.map_eq_some_iff] at h
  obtain ⟨⟨u, c⟩, e, hr⟩ := h
  have run := parseStrict_runs (wide := wide) (o₀ := fun _ => 0xAB) (s := start s cap) hn hcap ⟨rfl, covers_strict, rfl, rfl, rfl, rfl⟩ rfl
  have e := Isa.eval_sound e
  simp only [decide_eq_true_eq] at e
  exact ⟨u.out, u.r K, hr, (run.every e).2⟩

#guard strictAnswer "{\"a\":{\"a\":1},\"b\":[{\"a\":1},{\"a\":2}]}" 40 == some 13
-- it says where the repeat starts
#guard strictAnswer "{\"a\":1,\"b\":2,\"\\u0061\":3}" 27 == some (-14)
#guard strictAnswer "[{\"x\":1},{\"\\ud83d\\ude00\":1,\"😀\":2}]" 41 == some (-28)
-- of two repeats in one object, the earlier one
#guard strictAnswer "{\"b\":1,\"a\":1,\"a\":1,\"b\":1}" 25 == some (-14)
-- three entries and two spare ones for the key
#guard strictAnswer "{\"a\":1}" 4 == some 0 && strictAnswer "{\"a\":1}" 5 == some 3
-- what is not JSON at all is reported before any repeat
#guard strictAnswer "{\"a\":1,\"a\":}" 12 == some (-12)

/-- A string of 40 characters, one of them unusual, in the middle of other text. -/
def odd (at_ : Nat) (c : String) : String := "[\"" ++ "".pushn 'x' at_ ++ c ++ "".pushn 'y' (39 - at_) ++ "\",1]"

-- wherever it is, looking at 16 bytes at a time finds what looking at each byte does
#guard ["\\n", "é", "😀", "\x7f", "\x1f", "\"", "\\"].all fun c => (List.range 40).all fun i =>
  let s := odd i c
  (strictAnswer s 60).isSome && strictAnswer s 60 == strictAnswer s 60 false
#guard strictAnswer (odd 33 "\\n") 60 == some 3 && strictAnswer (odd 33 "\x1f") 60 == some (-36)

end Strict

/-! ## Input that changes during the call -/

section Changing
open Core

/-- Just before every step from number `k` on, byte `i` of the input is `b`. -/
def poke (k i : Nat) (b : Byte) (n : Nat) (s : State) : State := if n < k then s else { s with src := s.src.set i b }

def allowed (i : Instr) (s : State) : Bool := decide (ok i s)

/-- What the strict parser answers then, or nothing if it left the input or the tape. -/
def pokedAnswer (s : String) (k i : Nat) (b : Byte) : Option Int :=
  (Isa.eval (isa.disturbed (poke k i b)) (fun x u => allowed x (poke k i b u.1 u.2)) (4 * s.length + 40) (parseStrict true) (0, start s (bytes s).length)).map fun (u, _) => (u.2.r K).toInt

/-- `poke` is something the theorems allow. -/
theorem poke_any (k i : Nat) (b : Byte) (n : Nat) (s : State) : input.any s (poke k i b n s) := by
  unfold poke; split
  · exact any_refl s
  · exact any_withSrc s (List.length_set ..)

-- the last key's first letter becomes a backslash, at any moment: once this read past the end
#guard (List.range 60).all fun k => (pokedAnswer "{\"b\":0,\"aud8\":0}" (12 * k) 8 (ch '\\')).isSome
-- a number becomes an object after it was accepted as a number
#guard (List.range 60).all fun k => (pokedAnswer "{\"b\":0,\"a\":0}" (12 * k) 5 (ch '{')).isSome

-- a string that is being skipped 16 bytes at a time ends early
#guard (List.range 40).all fun k => (pokedAnswer "[\"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\"]" (8 * k) 30 (ch '"')).isSome

end Changing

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

/-- A layout without a stack, except that no region may cover the return address. -/
theorem valid {O S T R : BitVec w} {n size k r : Nat} {readOut aligned : Bool} (fS : S.toNat + n ≤ 2 ^ w) (fO : O.toNat + size ≤ 2 ^ w)
    (fT : T.toNat + k ≤ 2 ^ w) (fR : R.toNat + r ≤ 2 ^ w) (dOS : Region.Disjoint ⟨O, size⟩ ⟨S, n⟩)
    (dOT : Region.Disjoint ⟨O, size⟩ ⟨T, k⟩) (dOR : Region.Disjoint ⟨O, size⟩ ⟨R, r⟩)
    (dSR : Region.Disjoint ⟨S, n⟩ ⟨R, r⟩) (dTR : Region.Disjoint ⟨T, k⟩ ⟨R, r⟩) (hal : aligned = true → 4 ∣ O.toNat) :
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
  src_ret := dSR
  tab_ret := dTR
  args_ret := empty_dis' _ _
  out_ret := dOR
  frame_ret := empty_dis' _ _
  starts_aligned := fun h => ⟨hal h, by simp, by simp⟩

section
variable (O S T : BitVec 64) (src tab : List Byte) (size : Nat) (readOut aligned : Bool)
  (fS : S.toNat + src.length ≤ 2 ^ 64) (fO : O.toNat + size ≤ 2 ^ 64) (fT : T.toNat + tab.length ≤ 2 ^ 64)
  (dOS : Region.Disjoint ⟨O, size⟩ ⟨S, src.length⟩) (dOT : Region.Disjoint ⟨O, size⟩ ⟨T, tab.length⟩)
  (dTS : Region.Disjoint ⟨T, tab.length⟩ ⟨S, src.length⟩) (hal : aligned = true → 4 ∣ O.toNat)
include fS fO fT dOS dOT dTS hal

theorem call_aarch64 (x : Arm.Reg → BitVec 64) (v : Fin 32 → Vec) (m₀ : Mem 64) (h0 : x 0 = O) (h1 : x 1 = S) (h2 : (x 2).setWidth 32 = .ofNat 32 src.length) :
    Arm.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨0, 0⟩, readOut := readOut, aligned := aligned }
      src tab ⟨x, v, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) (empty_dis _ _) (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩

/-- The return address is on the stack, so every buffer has to avoid it. -/
theorem call_x86_64 (x : X86.Reg → BitVec 64) (v : Fin 16 → Vec) (m₀ : Mem 64) (h0 : x 7 = O) (h1 : x 6 = S)
    (h2 : (x 2).setWidth 32 = .ofNat 32 src.length) (fsp : (x 4).toNat + 8 ≤ 2 ^ 64) (dsp : Region.Disjoint ⟨O, size⟩ ⟨x 4, 8⟩)
    (ds : Region.Disjoint ⟨S, src.length⟩ ⟨x 4, 8⟩) (dt : Region.Disjoint ⟨T, tab.length⟩ ⟨x 4, 8⟩) :
    X86.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨x 4, 8⟩, readOut := readOut, aligned := aligned }
      src tab ⟨x, v, place S T src tab m₀, T⟩ :=
  ⟨valid fS fO fT fsp dOS dOT dsp ds dt hal, rfl, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS, rfl, rfl⟩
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
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) (empty_dis _ _) (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS⟩

theorem call_wasm (pages : Nat) (hp : 1 ≤ pages ∧ pages ≤ 65536)
    (sh : Wasm.heap ≤ S.toNat) (oh : Wasm.heap ≤ O.toNat)
    (sm : S.toNat + src.length ≤ pages * 65536) (om : O.toNat + size ≤ pages * 65536)
    (te : T.toNat + tab.length ≤ Wasm.heap) (l : Wasm.Local → BitVec 32) (q : Wasm.VLocal → Vec) (m₀ : Mem 32) (h0 : l 0 = O) (h1 : l 1 = S) (h2 : l 2 = .ofNat 32 src.length) :
    Wasm.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, ret := ⟨0, 0⟩, readOut := readOut, aligned := aligned }
      src tab ⟨l, q, place S T src tab m₀, T, pages⟩ :=
  ⟨valid fS fO fT (by simp) dOS dOT (empty_dis _ _) (empty_dis _ _) (empty_dis _ _) hal, ⟨rfl, rfl⟩, h0, h1, h2, rfl, rfl, rfl, place_src fS, place_tab fT dTS, hp, sh, oh, sm, om, te⟩

/-- Any stack pointer with 80 bytes below it, and buffers outside the frame, the return address and the arguments. -/
theorem call_i686 (args : Nat) (r : X86_32.Reg → BitVec 32) (here : BitVec 32) (m₀ : Mem 32) (SP : BitVec 32) (h4 : r 4 = SP) (room : 80 ≤ SP.toNat)
    (hargs : 3 ≤ args) (fsp : SP.toNat + (4 + 4 * args) ≤ 2 ^ 32) (hsp : aligned = true → 4 ∣ SP.toNat)
    (dO : ∀ a, SP.toNat - 80 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (O.toNat ≤ a ∧ a < O.toNat + size))
    (dS : ∀ a, SP.toNat - 80 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (S.toNat ≤ a ∧ a < S.toNat + src.length))
    (dT : ∀ a, SP.toNat - 80 ≤ a → a < SP.toNat + (4 + 4 * args) → ¬ (T.toNat ≤ a ∧ a < T.toNat + tab.length))
    (a0 : m₀.load32 (SP + .ofNat 32 4) = O) (a1 : m₀.load32 (SP + .ofNat 32 8) = S) (a2 : m₀.load32 (SP + .ofNat 32 12) = .ofNat 32 src.length) :
    X86_32.Call { src := ⟨S, src.length⟩, out := ⟨O, size⟩, tab := ⟨T, tab.length⟩, args := ⟨SP + .ofNat 32 4, 4 * args⟩, ret := ⟨SP, 4⟩,
                  frame := ⟨SP - .ofNat 32 80, 80⟩, readOut := readOut, aligned := aligned } args src tab
      ⟨r, place S T src tab m₀, T, here⟩ := by
  have hlt := SP.isLt
  have eF : (SP - BitVec.ofNat 32 80).toNat = SP.toNat - 80 := by bv_omega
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

/-- Loading 16 bytes where fewer are left, even if only those are used. -/
theorem vector_past_end_rejected {L : Layout 64} {src tab : List Byte} {t : Arm.State} (h : Arm.Call L src tab t)
    (outside : ¬ L.Readable (L.src.base + .ofNat 64 src.length).toNat 16) (hn : src.length < 2 ^ 32) (n : Nat) (Q : Arm.State → Prop) :
    ¬ Arm.isa.Runs (Arm.safe L) (.seq (.block [.ldrq 24 1 2]) Arm.strict) t n Q := by
  refine no_run (M := Arm.isa) (fun ⟨hok, _⟩ => outside ?_) n Q
  have : t.index 2 0 = .ofNat 64 src.length := by
    simp only [Arm.State.index, h.arg_len, index_eq, Nat.pow_zero, Nat.one_mul, Core.toNat_ofNat hn]
  simpa only [Arm.ok, h.arg_src, this] using hok

/-- An index one past the end of the input, for which Java would throw an exception, and a negative one. -/
theorem java_index_rejected {src tab : List Byte} {t : Java.State} (h : Java.Call src tab t) (zero : t.l 0 = 0) (n : Nat) (Q : Java.State → Prop) :
    ¬ Java.isa.Runs Java.ok (.seq (.block [.src 4 1]) Java.strict) t n Q ∧ ¬ Java.isa.Runs Java.ok (.seq (.block [.subi 0 1, .start 4 0]) Java.strict) t n Q := by
  constructor
  · refine no_run (M := Java.isa) (fun hok => ?_) n Q
    have hlt := h.src_small
    simp only [Java.ok, Java.Inside, h.length, h.input] at hok
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat] at hok
    omega
  · rintro ⟨u, c, e, _⟩
    cases e with | seq a _ => cases a with | cons _ e => cases e with | cons hok _ =>
      simp only [Java.ok, Java.Inside, Java.isa, Java.step, Java.State.set, ite_true, zero] at hok
      exact absurd hok.1 (by decide)

/-- Reading the return address, which would let it leak. -/
theorem return_address_rejected {L : Layout 64} {src tab : List Byte} {t : X86.State} (h : X86.Call L src tab t)
    (zero : t.r 0 = 0) (n : Nat) (Q : X86.State → Prop) :
    ¬ X86.isa.Runs (X86.safe L) (.seq (.block [.loadb 0 4 0]) X86.parse) t n Q := by
  refine no_run (M := X86.isa) (fun ⟨⟨_, hok⟩, _⟩ => ?_) n Q
  have hret : L.ret.Has (t.r 4).toNat 1 := by rw [h.return_slot]; constructor <;> simp only <;> omega
  have e : t.r 4 + t.r 0 = t.r 4 := by rw [zero]; exact BitVec.add_zero _
  rw [e] at hok
  exact h.layout.read_avoids_ret hok (Nat.le_refl _) (by omega) hret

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

/-- Storing one byte just past the output. `rax` holds its size. -/
theorem store_past_rejected {L : Layout 64} {src tab : List Byte} {t : X86.State} (h : X86.Call L src tab t) (h0 : t.r 0 = .ofNat 64 L.out.size)
    (hs : L.out.base.toNat + L.out.size < 2 ^ 64) (n : Nat) (Q : X86.State → Prop) :
    ¬ X86.isa.Runs (X86.safe L) (.seq (.block [.storeb 7 0 0 0]) X86.strict) t n Q := by
  refine no_run (M := X86.isa) (fun ⟨⟨_, hok⟩, _⟩ => ?_) n Q
  have e : (t.r 7 + t.r 0 + BitVec.ofNat 64 0).toNat = L.out.base.toNat + L.out.size := by rw [h.arg_out, h0]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e] at hok
  rcases hok with hok | hok
  · have := hok.2; omega
  · have := hok.1; have := hok.2; have := h.no_frame; omega

/-- The same in WebAssembly, with the size in local 4. -/
theorem store_past_rejected_wasm {L : Layout 32} {src tab : List Byte} {t : Wasm.State} (h : Wasm.Call L src tab t) (h0 : t.l 4 = .ofNat 32 L.out.size)
    (hs : L.out.base.toNat + L.out.size < 2 ^ 32) (n : Nat) (Q : Wasm.State → Prop) :
    ¬ Wasm.isa.Runs (Wasm.ok L) (.seq (.block [.storeb 0 4 0 4]) Wasm.strict) t n Q := by
  refine no_run (M := Wasm.isa) (fun ⟨_, hok⟩ => ?_) n Q
  have e : (t.l 0 + t.l 4).toNat = L.out.base.toNat + L.out.size := by rw [h.arg_out, h0]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e] at hok
  rcases hok with hok | hok
  · have := hok.2; omega
  · have := hok.1; have := hok.2; have := h.no_stack.2; omega

/-- Reserved registers: writing the return address, reading it, writing a register that belongs to the caller, loading
    esp, naming sp and pc in an addition, and reading the caller's d8. -/
theorem registers_rejected {L : Layout 64} {L' : Layout 32} {t1 : Arm.State} {t2 : X86.State} {t3 : X86_32.State} {t4 : Arm32.State} (n : Nat) :
    (∀ i ∈ [Arm.Instr.movi 30 0, .mov 9 30, .str 18 0 0, .fetch 9 8], ∀ Q, ¬ Arm.isa.Runs (Arm.safe L) (.seq (.block [i]) Arm.strict) t1 n Q) ∧
    (∀ i ∈ [X86.Instr.movi 15 0, .mov 0 4, .store 7 0 0 13], ∀ Q, ¬ X86.isa.Runs (X86.safe L) (.seq (.block [i]) X86.strict) t2 n Q) ∧
    (∀ i ∈ [X86_32.Instr.mov 4 0, .mov 0 4], ∀ Q, ¬ X86_32.isa.Runs (X86_32.safe L') (.seq (.block [i]) X86_32.strict) t3 n Q) ∧
    ∀ i ∈ [Arm32.Instr.add 0 13 15, .fetch 4 8 false], ∀ Q, ¬ Arm32.isa.Runs (Arm32.safe L') (.seq (.block [i]) Arm32.strict) t4 n Q := by
  refine ⟨fun i hi Q => no_run (M := Arm.isa) (fun h => ?_) n Q, fun i hi Q => no_run (M := X86.isa) (fun h => ?_) n Q,
    fun i hi Q => no_run (M := X86_32.isa) (fun h => ?_) n Q, fun i hi Q => no_run (M := Arm32.isa) (fun h => ?_) n Q⟩ <;>
  · have h := h.2; revert h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide

/-- The bounds that IMPLEMENTATION.md prints as S(n), T(n) and for the parser that allows duplicates. -/
theorem printed_bounds (n : Nat) : strictSteps true n = (62 * (Nat.log2 n + 2) + 89) * n + 84 ∧ strictSteps false n = (62 * (Nat.log2 n + 2) + 67) * n + 62 ∧
    parseSteps true n = 70 * n + 82 ∧ parseSteps false n = 48 * n + 60 := by
  unfold strictSteps parseSteps Core.loopSteps Core.turnSteps; simp only [ite_true, Bool.false_eq_true, ite_false, Nat.add_mul]; omega

/-- In the theorems about changing input the environment really acts. -/
theorem input_changes : (∀ env k t, (Arm.onMem env k t).mem = env k t.mem) ∧ (∀ env k t, (Arm32.onMem env k t).mem = env k t.mem) ∧ (∀ env k t, (X86.onMem env k t).mem = env k t.mem) ∧
    (∀ env k t, (X86_32.onMem env k t).mem = env k t.mem) ∧ ∀ env k t, (Wasm.onMem env k t).mem = env k t.mem := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Exactly these registers may be read, written and compared. -/
theorem registers_exact :
    (∀ r : Arm.Reg, let ok := decide (r.val < 18)
      Arm.confined (.mov 9 r) = ok ∧ Arm.confined (.mov r 9) = ok ∧ Arm.confined (.str r 0 0) = ok ∧ Arm.confinedCond (.lt r 9) = ok ∧ Arm.confinedCond (.lt 9 r) = ok ∧ Arm.confinedCond (.eqi r 0) = ok) ∧
    (∀ r : X86.Reg, let ok := decide (r.val < 13) && r != 4
      X86.confined (.mov 0 r) = ok ∧ X86.confined (.mov r 0) = ok ∧ X86.confined (.store 7 0 0 r) = ok ∧ X86.confinedCond (.lt r 0) = ok ∧ X86.confinedCond (.lt 0 r) = ok ∧ X86.confinedCond (.eqi r 0) = ok) ∧
    (∀ r : Arm32.Reg, let ok := decide (r.val < 13)
      Arm32.confined (.mov 0 r) = ok ∧ Arm32.confined (.mov r 0) = ok ∧ Arm32.confined (.add 0 r 0) = ok ∧ Arm32.confined (.str r 0 0) = ok ∧ Arm32.confinedCond (.lt r 0) = ok ∧ Arm32.confinedCond (.lt 0 r) = ok ∧ Arm32.confinedCond (.eqi r 0) = ok) ∧
    ∀ r : X86_32.Reg, let ok := r != 4
      X86_32.confined (.mov 0 r) = ok ∧ X86_32.confined (.mov r 0) = ok ∧ X86_32.confined (.store 7 0 r) = ok ∧ X86_32.confinedCond (.lt r 0) = ok ∧ X86_32.confinedCond (.lt 0 r) = ok ∧ X86_32.confinedCond (.eqi r 0) = ok := by decide

/-- A store is rejected if any byte of it is outside the output, on the targets that `store_past_rejected` leaves out. -/
theorem stores_rejected {L : Layout 64} {L' : Layout 32} {s : Arm.State} {t : Arm32.State} {u : X86_32.State} :
    (Arm.ok L (.str 8 9 0) s → L.out.Has (s.x 9).toNat 4 ∨ L.frame.Has (s.x 9).toNat 4) ∧ (Arm.ok L (.strb 8 9 0) s → L.out.Has (s.x 9).toNat 1 ∨ L.frame.Has (s.x 9).toNat 1) ∧
    (Arm32.ok L' (.str 8 9 0) t → L'.out.Has (t.r 9).toNat 4 ∨ L'.frame.Has (t.r 9).toNat 4) ∧ (Arm32.ok L' (.strb 8 9 0) t → L'.out.Has (t.r 9).toNat 1 ∨ L'.frame.Has (t.r 9).toNat 1) ∧
    (X86_32.ok L' (.store 7 0 0) u → L'.out.Has (u.r 7).toNat 4 ∨ L'.frame.Has (u.r 7).toNat 4) ∧ (X86_32.ok L' (.storeb 7 0 0) u → L'.out.Has (u.r 7).toNat 1 ∨ L'.frame.Has (u.r 7).toNat 1) := by
  have e : ∀ {w} (a : BitVec w), a + BitVec.ofNat w 0 = a := BitVec.add_zero
  simp only [Arm.ok, Arm32.ok, X86_32.ok, e]
  exact ⟨fun x => x.2, fun x => x.2, fun x => x.2, fun x => x.2, fun x => x.1.2, fun x => x.1.2⟩

/-- A byte that is inside a region is not past its end. -/
theorem past_end_outside {r : Region w} : ¬ r.Has (r.base.toNat + r.size) 1 := fun h => by have := h.2; omega

/-- Moving esp above the return address and back, say to the address of the input. -/
theorem esp_away_rejected {L : Layout 32} {src tab : List Byte} {t : X86_32.State} {args : Nat} (h : X86_32.Call L args src tab t) (k : Nat) (h0 : 0 < k)
    (hk : (t.r 4).toNat + k < 2 ^ 32) (p : X86_32.P) (n : Nat) (Q : X86_32.State → Prop) :
    ¬ X86_32.isa.Runs (X86_32.safe L) (.seq (.block [.addi 4 k, .subi 4 k]) p) t n Q := by
  refine no_run (M := X86_32.isa) (fun ⟨hok, _⟩ => ?_) n Q
  have := (hok rfl).2
  have e := h.room; have hl := (t.r 4).isLt
  rw [h.frame] at this
  simp only at this
  bv_omega

/-- Reading a saved register after its place in the frame was given back, where a signal may have overwritten it. -/
theorem below_esp_rejected {L : Layout 32} (t : X86_32.State) (x b : X86_32.Reg) (off : Nat) (hf : L.frame.Has (t.r b + .ofNat 32 off).toNat 4)
    (hb : (t.r b + .ofNat 32 off).toNat < (t.r 4).toNat) : ¬ X86_32.ok L (.load x b off) t := fun ⟨_, h⟩ => by have := h hf; omega

/-- Saving the caller's registers, closing the frame and opening it again. `safe` accepts this and `framed` does not. -/
theorem reopened_frame_rejected : X86_32.framed (.seq (.block ((X86_32.enter 92).take 5 ++ [.addi 4 76, .subi 4 76] ++ (X86_32.enter 92).drop 5))
    (.seq (X86_32.lower.prog (Core.parseStrict false)) (.block X86_32.leave))) = false := by decide

/-! ## The contract rejects wrong answers -/

/-- Only one offset is right. For `[1,]` it is 3. -/
theorem stops_at_only_one : ¬ StopsAt (bytes "[1,]") 2 := by
  have h : StopsAt (bytes "[1,]") 3 := by
    obtain ⟨off, e, hs, _⟩ := reject_exact (src := bytes "[1,]") (cap := 4) (run_reach 4 10 _) (by decide +kernel)
    have : (run 4 10 (.init (bytes "[1,]"))).pos = 4 := by decide +kernel
    rw [this] at e
    have : off = 3 := by omega
    exact this ▸ hs
  exact fun h' => absurd (h.unique h') (by decide)

end VJson.Regression
