/-
  Trusted specification of strict JSON (RFC 8259) and of the tape the parser
  produces. Everything else in the project is proven against this file, so it
  is written to be read, not to be fast.

  Stricter than the RFC requires: input must be well-formed UTF-8 with no byte
  order mark, and `\u` escapes must not leave half of a surrogate pair.
  The RFC leaves duplicate object keys to the reader. They are accepted here.
  `Keys.lean` says what a duplicate is, for the parser that rejects them.
-/

namespace VJson

abbrev Byte := BitVec 8

/-- `ch 'x'` is the ASCII code of `x` as a byte literal. -/
macro "ch " c:char : term => do
  let n := Lean.Syntax.mkNumLit (toString c.getChar.toNat)
  `(BitVec.ofNat 8 $n)

/-! ## White space and literals -/

def IsWs (b : Byte) : Prop := b = ch ' ' ∨ b = ch '\t' ∨ b = ch '\n' ∨ b = ch '\r'

def Ws (s : List Byte) : Prop := ∀ b ∈ s, IsWs b

/-- `null`, `true` or `false`. -/
def Literal (s : List Byte) : Prop :=
  s = [ch 'n', ch 'u', ch 'l', ch 'l'] ∨ s = [ch 't', ch 'r', ch 'u', ch 'e'] ∨
  s = [ch 'f', ch 'a', ch 'l', ch 's', ch 'e']

/-! ## Numbers -/

def IsDigit (b : Byte) : Prop := ch '0' ≤ b ∧ b ≤ ch '9'

/-- One or more digits. -/
def Digits (s : List Byte) : Prop := s ≠ [] ∧ ∀ b ∈ s, IsDigit b

/-- `0`, or digits that do not start with `0`. -/
def IntPart (s : List Byte) : Prop := Digits s ∧ (s.head? = some (ch '0') → s = [ch '0'])

def FracPart (s : List Byte) : Prop := s = [] ∨ ∃ ds, Digits ds ∧ s = ch '.' :: ds

def Sign (s : List Byte) : Prop := s = [] ∨ s = [ch '+'] ∨ s = [ch '-']

def ExpPart (s : List Byte) : Prop :=
  s = [] ∨ ∃ e sign ds, (e = ch 'e' ∨ e = ch 'E') ∧ Sign sign ∧ Digits ds ∧ s = e :: sign ++ ds

/-- `[ minus ] int [ frac ] [ exp ]` -/
def Number (s : List Byte) : Prop :=
  ∃ minus int frac exp, (minus = [] ∨ minus = [ch '-']) ∧
    IntPart int ∧ FracPart frac ∧ ExpPart exp ∧ s = minus ++ int ++ frac ++ exp

/-! ## Unicode -/

/-- A Unicode scalar value: any code point that is not a surrogate. -/
def IsScalar (c : Nat) : Prop := c < 0xD800 ∨ 0xE000 ≤ c ∧ c < 0x110000

/-- UTF-8 encoding of a scalar value (RFC 3629). -/
def utf8 (c : Nat) : List Byte :=
  if c < 0x80 then [.ofNat 8 c]
  else if c < 0x800 then [.ofNat 8 (0xC0 + c / 64), .ofNat 8 (0x80 + c % 64)]
  else if c < 0x10000 then
    [.ofNat 8 (0xE0 + c / 4096), .ofNat 8 (0x80 + c / 64 % 64), .ofNat 8 (0x80 + c % 64)]
  else
    [.ofNat 8 (0xF0 + c / 262144), .ofNat 8 (0x80 + c / 4096 % 64),
     .ofNat 8 (0x80 + c / 64 % 64), .ofNat 8 (0x80 + c % 64)]

/-! ## Strings -/

def hexVal (b : Byte) : Option Nat :=
  if ch '0' ≤ b ∧ b ≤ ch '9' then some (b.toNat - 0x30)
  else if ch 'A' ≤ b ∧ b ≤ ch 'F' then some (b.toNat - 0x41 + 10)
  else if ch 'a' ≤ b ∧ b ≤ ch 'f' then some (b.toNat - 0x61 + 10)
  else none

/-- The 16-bit value of four hex digits. -/
def hex4 (a b c d : Byte) : Option Nat := do
  pure (4096 * (← hexVal a) + 256 * (← hexVal b) + 16 * (← hexVal c) + (← hexVal d))

/-- The byte named by the character after a backslash, except for `\u`. -/
def simpleEscape (e : Byte) : Option Byte :=
  if e = ch '"' ∨ e = ch '\\' ∨ e = ch '/' then some e
  else if e = ch 'b' then some 0x08
  else if e = ch 'f' then some 0x0C
  else if e = ch 'n' then some 0x0A
  else if e = ch 'r' then some 0x0D
  else if e = ch 't' then some 0x09
  else none

/-- `Chars s d`: `s` may appear between the quotes of a JSON string, and `d` is
    the UTF-8 text it stands for. -/
inductive Chars : List Byte → List Byte → Prop
  | nil : Chars [] []
  | plain {c s d} : IsScalar c → 0x20 ≤ c → c ≠ 0x22 → c ≠ 0x5C → Chars s d →
      Chars (utf8 c ++ s) (utf8 c ++ d)
  | escape {e v s d} : simpleEscape e = some v → Chars s d → Chars (ch '\\' :: e :: s) (v :: d)
  /-- `\uXXXX` naming a scalar value -/
  | unicode {h₁ h₂ h₃ h₄ c s d} : hex4 h₁ h₂ h₃ h₄ = some c → IsScalar c → Chars s d →
      Chars (ch '\\' :: ch 'u' :: h₁ :: h₂ :: h₃ :: h₄ :: s) (utf8 c ++ d)
  /-- `\uD800`–`\uDBFF` directly followed by `\uDC00`–`\uDFFF` -/
  | pair {h₁ h₂ h₃ h₄ l₁ l₂ l₃ l₄ hi lo s d} :
      hex4 h₁ h₂ h₃ h₄ = some hi → 0xD800 ≤ hi → hi < 0xDC00 →
      hex4 l₁ l₂ l₃ l₄ = some lo → 0xDC00 ≤ lo → lo < 0xE000 → Chars s d →
      Chars (ch '\\' :: ch 'u' :: h₁ :: h₂ :: h₃ :: h₄ ::
             ch '\\' :: ch 'u' :: l₁ :: l₂ :: l₃ :: l₄ :: s)
            (utf8 (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) ++ d)

/-- A quoted string. -/
def Str (s : List Byte) : Prop := ∃ body d, Chars body d ∧ s = ch '"' :: body ++ [ch '"']

/-! ## Values and the tape

The tape lists every value and object key in document order. `start` is the
byte offset where it begins. For strings, numbers and literals, `stop` is the
byte offset just past its end. For arrays and objects, `stop` is the tape index
just past its last descendant, so a reader can step over it or know when it
ends. The byte at `start` tells which kind of value it is. -/

structure Entry where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

inductive Part
  | value
  /-- a value with optional white space on both sides -/
  | item
  /-- one or more comma-separated items: the inside of a nonempty array -/
  | elements
  /-- a key, a colon and an item -/
  | member
  /-- one or more comma-separated members: the inside of a nonempty object -/
  | members

/-- `Parses part p s k t`: the text `s`, found at byte offset `p` of the
    document, is a `part`, and `t` is its tape, placed at tape index `k`. -/
inductive Parses : Part → Nat → List Byte → Nat → List Entry → Prop
  | literal {p s k} : Literal s → Parses .value p s k [⟨p, p + s.length⟩]
  | number {p s k} : Number s → Parses .value p s k [⟨p, p + s.length⟩]
  | string {p s k} : Str s → Parses .value p s k [⟨p, p + s.length⟩]
  | emptyArray {p w k} : Ws w → Parses .value p (ch '[' :: w ++ [ch ']']) k [⟨p, k + 1⟩]
  | array {p s k t} : Parses .elements (p + 1) s (k + 1) t →
      Parses .value p (ch '[' :: s ++ [ch ']']) k (⟨p, k + 1 + t.length⟩ :: t)
  | emptyObject {p w k} : Ws w → Parses .value p (ch '{' :: w ++ [ch '}']) k [⟨p, k + 1⟩]
  | object {p s k t} : Parses .members (p + 1) s (k + 1) t →
      Parses .value p (ch '{' :: s ++ [ch '}']) k (⟨p, k + 1 + t.length⟩ :: t)
  | item {p a s b k t} : Ws a → Parses .value (p + a.length) s k t → Ws b →
      Parses .item p (a ++ s ++ b) k t
  | lastElement {p s k t} : Parses .item p s k t → Parses .elements p s k t
  | element {p s s' k t t'} : Parses .item p s k t →
      Parses .elements (p + s.length + 1) s' (k + t.length) t' →
      Parses .elements p (s ++ ch ',' :: s') k (t ++ t')
  | member {p a key b s k t} : Ws a → Str key → Ws b →
      Parses .item (p + (a ++ key ++ b).length + 1) s (k + 1) t →
      Parses .member p (a ++ key ++ b ++ ch ':' :: s) k
        (⟨p + a.length, p + a.length + key.length⟩ :: t)
  | lastMember {p s k t} : Parses .member p s k t → Parses .members p s k t
  | members {p s s' k t t'} : Parses .member p s k t →
      Parses .members (p + s.length + 1) s' (k + t.length) t' →
      Parses .members p (s ++ ch ',' :: s') k (t ++ t')

/-- `src` is a strict JSON document with tape `t`. -/
def Document (src : List Byte) (t : List Entry) : Prop := Parses .item 0 src 0 t

end VJson
