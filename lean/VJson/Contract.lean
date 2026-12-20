import VJson.Mem
import VJson.Unescape
import VJson.Keys

/-!
  What a caller can rely on (TRUSTED statements). Each target proves that its
  routines meet these. `Outcome.lean` and `Strict.lean` prove that `ParseOK` and
  `StrictOK` each leave exactly one possible answer for an input and a capacity.
-/

namespace VJson

variable {w : Nat}

/-- `s` is the beginning of some document. -/
def Viable (s : List Byte) : Prop := ∃ rest t, Document (s ++ rest) t

/-- The first `off` bytes could still have become a document, and nothing that
    starts with one byte more can. If `off` is the length, the input just ended
    too early. -/
def StopsAt (src : List Byte) (off : Nat) : Prop :=
  off ≤ src.length ∧ Viable (src.take off) ∧ (off < src.length → ¬ Viable (src.take (off + 1))) ∧ ∀ t, ¬ Document src t

/-- The first `i` bytes already start more than `cap` tape entries, whatever document they turn out to begin. -/
def NeedsMore (src : List Byte) (cap i : Nat) : Prop :=
  i ≤ src.length ∧ Viable (src.take i) ∧ ∀ rest t, Document (src.take i ++ rest) t → ∃ e, t[cap]? = some e ∧ e.start < i

/-- Tape entry `j` starts `8 * j` bytes into the tape: a 32-bit start, then a 32-bit stop. -/
def TapeIn (m : Mem w) (a : BitVec w) (t : List Entry) : Prop := ∀ j e, t[j]? = some e →
  m.load32 (a + .ofNat w (8 * j)) = .ofNat 32 e.start ∧ m.load32 (a + .ofNat w (8 * j + 4)) = .ofNat 32 e.stop

/-- Bytes `i` up to `j` from address `a` are as they were. -/
def Untouched (m₀ m : Mem w) (a : BitVec w) (i j : Nat) : Prop := ∀ n, i ≤ n → n < j → m (a + .ofNat w n) = m₀ (a + .ofNat w n)

/-- `r` is what the parser returned for `src` with room for `cap` entries at
    `a`, and memory went from `m₀` to `m`. -/
def ParseOK (src : List Byte) (cap : Nat) (m₀ m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  -- positive: `src` is a document, `r` is the length of its tape, the tape is
  -- in memory, and what follows it is as it was
  (0 < r.toInt ∧ ∃ t, Document src t ∧ t.length ≤ cap ∧ r = .ofNat 32 t.length ∧ TapeIn m a t ∧
    Untouched m₀ m a (8 * t.length) (8 * cap)) ∨
  -- zero: some beginning of `src` already needs a longer tape
  (r = 0 ∧ ∃ i, NeedsMore src cap i) ∨
  -- negative: `src` is not a document, and `-(r + 1)` is where it stops being
  -- one, before the tape ran out
  (∃ off : Nat, r.toInt = -((off : Int) + 1) ∧ StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i)

/-- `r` is what the strict parser returned: the same, except that an object may
    not repeat a key. To look for repeats it needs two spare tape entries for
    each key of an object, and it may write anywhere in the tape's memory. A tape
    as long as the input always has enough (`Document.spare`). -/
def StrictOK (src : List Byte) (cap : Nat) (m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  -- positive: `src` is a document, `r` is the length of its tape, the tape is
  -- in memory, and no object repeats a key
  (0 < r.toInt ∧ ∃ t, Document src t ∧ t.length ≤ cap ∧ r = .ofNat 32 t.length ∧ TapeIn m a t ∧
    ∀ j, Spare src t cap j ∧ ∀ i, ¬ Repeats src t j i) ∨
  -- zero: some beginning of `src` already needs a longer tape, or there is an
  -- object with too many keys for the spare entries, and no repeat before it
  (r = 0 ∧ ((∃ i, NeedsMore src cap i) ∨
    ∃ t j, Document src t ∧ ¬ Spare src t cap j ∧ ∀ j' < j, ∀ i, ¬ Repeats src t j' i)) ∨
  -- negative: `-(r + 1)` is where `src` stops being a document, or it is a
  -- document and that is where its first repeated key begins
  (∃ off : Nat, r.toInt = -((off : Int) + 1) ∧ ((StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i) ∨
    ∃ t j i e, Document src t ∧ FirstRepeat src t j i ∧ (∀ j' ≤ j, Spare src t cap j') ∧ t[i]? = some e ∧ off = e.start))

/-- `r` is what the string decoder returned for `src`, writing at `a`. It wrote
    `r` bytes and left the rest as it was. If `src` is the inside of a valid string,
    they are the text it stands for. For any other `src` they are `unesc src`,
    whose exact value is of no interest, except that it depends on nothing but
    `src`. -/
def UnescapeOK (src : List Byte) (m₀ m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  ∃ text, r.toNat = text.length ∧ text.length ≤ src.length ∧ m.Holds a text ∧ Untouched m₀ m a text.length src.length ∧
    (∀ d, Chars src d → text = d) ∧ text = unesc src

/-! ## When the input changes during the call

The answers above assume that the input stays the same until the routine
returns. If it does not, the answer means nothing, but this much still holds. -/

/-- `r` is what either parser returned for `n` bytes that may have changed under it. -/
def ParseInRange (n cap : Nat) (m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop :=
  -- no tape, and if there is an error offset, it is not past the end of the input
  (r = 0 ∨ ∃ off ≤ n, r.toInt = -((off : Int) + 1)) ∨
  -- or a tape that fits, on which every entry is a place in the input
  0 < r.toInt ∧ ∃ t, t.length ≤ cap ∧ t.length ≤ n ∧ r = .ofNat 32 t.length ∧ TapeIn m a t ∧ ∀ e ∈ t, e.start < n ∧ 1 ≤ e.stop ∧ e.stop ≤ n

theorem ParseInRange.error_offset {n cap : Nat} {m : Mem w} {a : BitVec w} {r : BitVec 32}
    (h : ParseInRange n cap m a r) (neg : r.toInt < 0) : ∃ off ≤ n, r.toInt = -((off : Int) + 1) := by
  rcases h with (rfl | he) | ⟨hp, _⟩
  · simp at neg
  · exact he
  · omega

/-- The same for the string decoder: no more bytes than the input has, and none written after them. -/
def UnescapeInRange (n : Nat) (m₀ m : Mem w) (a : BitVec w) (r : BitVec 32) : Prop := r.toNat ≤ n ∧ Untouched m₀ m a r.toNat n

/-- Longest input the routines take. Offsets and results then fit in 31 bits. -/
def maxInput : Nat := 2 ^ 31 - 2

end VJson
