import VJson.Mem

/-!
  What a caller can rely on (TRUSTED statements). Each target proves that its
  routines meet these.
-/

namespace VJson

variable {w : Nat}

/-- Tape entry `j` starts `8 * j` bytes into the tape: a 32-bit start, then a 32-bit stop. -/
def TapeIn (m : Mem w) (a : BitVec w) (t : List Entry) : Prop := ∀ j e, t[j]? = some e →
  m.load32 (a + .ofNat w (8 * j)) = .ofNat 32 e.start ∧ m.load32 (a + .ofNat w (8 * j + 4)) = .ofNat 32 e.stop

/-- `r` is what the parser returned for `src` with room for `cap` entries at `a`. -/
def ParseOK (src : List Byte) (cap : Nat) (m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  -- positive: `src` is a document, `r` is the length of its tape, and the tape is in memory
  (0 < r.toInt ∧ ∃ t, Document src t ∧ t.length ≤ cap ∧ TapeIn m a t ∧ r = .ofNat 32 t.length) ∨
  -- zero: the tape is too short, both for this input and for any document it might be
  (r = 0 ∧ cap < src.length ∧ ∀ t, Document src t → cap < t.length) ∨
  -- negative: `src` is not a document, and `-(r + 1)` is an offset into it or its length
  (r.toInt < 0 ∧ -(r.toInt + 1) ≤ src.length ∧ ∀ t, ¬ Document src t)

/-- `r` is what the string decoder returned for `src`, writing at `a`. Nothing
    is promised about the text if `src` is not the inside of a valid string. -/
def UnescapeOK (src : List Byte) (m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  r.toNat ≤ src.length ∧ ∀ d, Chars src d → r.toNat = d.length ∧ m.Holds a d

/-- Longest input the parser takes. Offsets and results then fit in 31 bits. -/
def maxInput : Nat := 2 ^ 31 - 2

end VJson
