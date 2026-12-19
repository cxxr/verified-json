import VJson.Tape

/-!
  What it means for an object to repeat a key (TRUSTED statements).
-/

namespace VJson

/-- The members from index `i` up to `j` have their keys at the indices `ks`, in order. -/
inductive Keys (src : List Byte) (t : List Entry) : Nat → Nat → List Nat → Prop
  | nil {i} : Keys src t i i []
  | cons {i m j ks} : After src t (i + 1) m → i + 1 < m → Keys src t m j ks → Keys src t i j (i :: ks)

/-- Entry `j` is an object whose keys are the entries `ks`. -/
def ObjectKeys (src : List Byte) (t : List Entry) (j : Nat) (ks : List Nat) : Prop :=
  ∃ o, t[j]? = some o ∧ IsObject src o ∧ Keys src t (j + 1) o.stop ks

/-- Two string entries stand for the same text, however it is escaped. -/
def SameText (src : List Byte) (a b : Entry) : Prop :=
  ∃ d, Chars (slice src (a.start + 1) (a.stop - 1)) d ∧ Chars (slice src (b.start + 1) (b.stop - 1)) d

/-- Entry `i` is a key of the object `j` that repeats an earlier key of the same object. -/
def Repeats (src : List Byte) (t : List Entry) (j i : Nat) : Prop :=
  ∃ ks i' a b, ObjectKeys src t j ks ∧ i' ∈ ks ∧ i ∈ ks ∧ i' < i ∧ t[i']? = some a ∧ t[i]? = some b ∧ SameText src a b

/-- `j` is the first object that repeats a key, and `i` is the first repeated key in it. -/
def FirstRepeat (src : List Byte) (t : List Entry) (j i : Nat) : Prop :=
  Repeats src t j i ∧ (∀ i' < i, ¬ Repeats src t j i') ∧ ∀ j' < j, ∀ i', ¬ Repeats src t j' i'

/-- If entry `j` is an object, the tape has two spare entries for each of its keys. -/
def Spare (src : List Byte) (t : List Entry) (cap j : Nat) : Prop := ∀ ks, ObjectKeys src t j ks → t.length + 2 * ks.length ≤ cap

end VJson
