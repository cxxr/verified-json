import VJson.Spec

/-!
  The parser as a mathematical function (untrusted: proven equivalent to the
  spec in `Complete.lean` and `Sound.lean`).

  It reads one byte at a time. The state says what may come next. There is no
  stack: an open array or object keeps the context word of its parent in its
  own tape entry, in the `stop` field that closing it will overwrite.

  A context word is 0 at the top level, `2 * (j + 1)` inside the array whose
  tape index is `j`, and `2 * (j + 1) + 1` inside the object at `j`.
-/

namespace VJson

instance : DecidablePred IsWs := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance : DecidablePred IsDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))

inductive St
  -- between tokens
  | value | arrayStart | objectStart | key | afterKey | afterElement | afterMember | afterTop
  -- inside a string: escapes, then hex digits still to come, then a low surrogate
  | str | esc | hexFirst | hexD | hex3 | hex2 | hex1 | high2 | high1 | lowSlash | lowU | lowD | lowX
  -- UTF-8 continuation bytes still to come
  | more1 | more2 | more3 | moreE0 | moreED | moreF0 | moreF4
  -- numbers, named by what was just read
  | minus | zero | int | dot | frac | exp | expSign | expDigits
  -- literals, named by what is left
  | rue | ue | e | alse | lse | se | ull | ll | l
  -- finished
  | accept | reject | full
  deriving DecidableEq, Repr

def St.live : St → Bool
  | .accept | .reject | .full => false
  | _ => true

/-- What to do with the next byte. Everything but `stopBefore` consumes it. -/
inductive Act
  | go (s : St)
  /-- open a tape entry here -/
  | push (s : St)
  /-- this byte ends the string or literal -/
  | stop
  /-- the number ended just before this byte -/
  | stopBefore
  /-- this byte ends the current array or object -/
  | close
  | colon
  /-- a comma between members -/
  | comma
  deriving DecidableEq, Repr

def startValue (b : Byte) : Act :=
  if b = ch '"' then .push .str
  else if b = ch '-' then .push .minus
  else if b = ch '0' then .push .zero
  else if IsDigit b then .push .int
  else if b = ch 't' then .push .rue
  else if b = ch 'f' then .push .alse
  else if b = ch 'n' then .push .ull
  else if b = ch '[' then .push .arrayStart
  else if b = ch '{' then .push .objectStart
  else .go .reject

def IsHex (b : Byte) : Prop :=
  IsDigit b ∨ ch 'A' ≤ b ∧ b ≤ ch 'F' ∨ ch 'a' ≤ b ∧ b ≤ ch 'f'
instance : DecidablePred IsHex := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Bytes that may directly follow a number. -/
def IsDelim (b : Byte) : Prop := IsWs b ∨ b = ch ',' ∨ b = ch ']' ∨ b = ch '}'
instance : DecidablePred IsDelim := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def goIf (p : Prop) [Decidable p] (s : St) : Act := if p then .go s else .go .reject
def endIf (b : Byte) : Act := if IsDelim b then .stopBefore else .go .reject
def cont (b lo hi : Byte) (s : St) : Act := goIf (lo ≤ b ∧ b ≤ hi) s
def isExp (b : Byte) : Prop := b = ch 'e' ∨ b = ch 'E'
instance : DecidablePred isExp := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The transition function on a byte. -/
def delta : St → Byte → Act
  | .value, b => if IsWs b then .go .value else startValue b
  | .arrayStart, b => if IsWs b then .go .arrayStart else if b = ch ']' then .close else startValue b
  | .objectStart, b => if IsWs b then .go .objectStart else if b = ch '}' then .close
      else if b = ch '"' then .push .str else .go .reject
  | .key, b => if IsWs b then .go .key else if b = ch '"' then .push .str else .go .reject
  | .afterKey, b => if IsWs b then .go .afterKey else if b = ch ':' then .colon else .go .reject
  | .afterElement, b => if IsWs b then .go .afterElement else if b = ch ',' then .go .value
      else if b = ch ']' then .close else .go .reject
  | .afterMember, b => if IsWs b then .go .afterMember else if b = ch ',' then .comma
      else if b = ch '}' then .close else .go .reject
  | .afterTop, b => goIf (IsWs b) .afterTop
  | .str, b =>
      if b = ch '"' then .stop
      else if b = ch '\\' then .go .esc
      else if b < 0x20 then .go .reject
      else if b < 0x80 then .go .str
      else if b < 0xC2 then .go .reject
      else if b < 0xE0 then .go .more1
      else if b = 0xE0 then .go .moreE0
      else if b = 0xED then .go .moreED
      else if b < 0xF0 then .go .more2
      else if b = 0xF0 then .go .moreF0
      else if b < 0xF4 then .go .more3
      else if b = 0xF4 then .go .moreF4
      else .go .reject
  | .esc, b => if b = ch 'u' then .go .hexFirst else goIf (simpleEscape b ≠ none) .str
  | .hexFirst, b => if b = ch 'D' ∨ b = ch 'd' then .go .hexD else goIf (IsHex b) .hex3
  | .hexD, b =>
      if ch '0' ≤ b ∧ b ≤ ch '7' then .go .hex2
      else goIf (b = ch '8' ∨ b = ch '9' ∨ b = ch 'A' ∨ b = ch 'B' ∨ b = ch 'a' ∨ b = ch 'b') .high2
  | .hex3, b => goIf (IsHex b) .hex2
  | .hex2, b => goIf (IsHex b) .hex1
  | .hex1, b => goIf (IsHex b) .str
  | .high2, b => goIf (IsHex b) .high1
  | .high1, b => goIf (IsHex b) .lowSlash
  | .lowSlash, b => goIf (b = ch '\\') .lowU
  | .lowU, b => goIf (b = ch 'u') .lowD
  | .lowD, b => goIf (b = ch 'D' ∨ b = ch 'd') .lowX
  | .lowX, b => goIf (ch 'C' ≤ b ∧ b ≤ ch 'F' ∨ ch 'c' ≤ b ∧ b ≤ ch 'f') .hex2
  | .more1, b => cont b 0x80 0xBF .str
  | .more2, b => cont b 0x80 0xBF .more1
  | .more3, b => cont b 0x80 0xBF .more2
  | .moreE0, b => cont b 0xA0 0xBF .more1
  | .moreED, b => cont b 0x80 0x9F .more1
  | .moreF0, b => cont b 0x90 0xBF .more2
  | .moreF4, b => cont b 0x80 0x8F .more2
  | .minus, b => if b = ch '0' then .go .zero else goIf (IsDigit b) .int
  | .zero, b => if b = ch '.' then .go .dot else if isExp b then .go .exp else endIf b
  | .int, b => if IsDigit b then .go .int else if b = ch '.' then .go .dot
      else if isExp b then .go .exp else endIf b
  | .dot, b => goIf (IsDigit b) .frac
  | .frac, b => if IsDigit b then .go .frac else if isExp b then .go .exp else endIf b
  | .exp, b => if b = ch '+' ∨ b = ch '-' then .go .expSign else goIf (IsDigit b) .expDigits
  | .expSign, b => goIf (IsDigit b) .expDigits
  | .expDigits, b => if IsDigit b then .go .expDigits else endIf b
  | .rue, b => goIf (b = ch 'r') .ue
  | .ue, b => goIf (b = ch 'u') .e
  | .e, b => if b = ch 'e' then .stop else .go .reject
  | .alse, b => goIf (b = ch 'a') .lse
  | .lse, b => goIf (b = ch 'l') .se
  | .se, b => goIf (b = ch 's') .e
  | .ull, b => goIf (b = ch 'u') .ll
  | .ll, b => goIf (b = ch 'l') .l
  | .l, b => if b = ch 'l' then .stop else .go .reject
  | .accept, _ | .reject, _ | .full, _ => .go .reject

/-- What to do at the end of the input. -/
def deltaEnd : St → Act
  | .afterTop => .go .accept
  | .zero | .int | .frac | .expDigits => .stopBefore
  | _ => .go .reject

/-- The state to enter when a value ends in the given context. -/
def endOf (ctx : Nat) : St :=
  if ctx = 0 then .afterTop else if ctx % 2 = 0 then .afterElement else .afterMember

structure Cfg where
  st : St
  /-- the state to enter when the current value or key ends -/
  after : St
  ctx : Nat
  pos : Nat
  tape : List Entry
  rest : List Byte

def setStop (t : List Entry) (j v : Nat) : List Entry := t.modify j fun x => ⟨x.start, v⟩

def Cfg.act (cap : Nat) (x : Cfg) : Act → Cfg
  | .go s => { x with st := s, pos := x.pos + 1, rest := x.rest.tail }
  | .push s =>
      let k := x.tape.length
      if k < cap then
        { st := s
          after := if s = .arrayStart then .afterElement else if s = .objectStart then .afterKey else x.after
          ctx := if s = .arrayStart then 2 * (k + 1) else if s = .objectStart then 2 * (k + 1) + 1 else x.ctx
          pos := x.pos + 1
          tape := x.tape ++ [⟨x.pos, x.ctx⟩]
          rest := x.rest.tail }
      else { x with st := .full }
  | .stop => { x with st := x.after, pos := x.pos + 1, rest := x.rest.tail
                      tape := setStop x.tape (x.tape.length - 1) (x.pos + 1) }
  | .stopBefore => { x with st := x.after, tape := setStop x.tape (x.tape.length - 1) x.pos }
  | .close =>
      let j := x.ctx / 2 - 1
      let parent := (x.tape[j]?.getD ⟨0, 0⟩).stop
      { st := endOf parent, after := endOf parent, ctx := parent, pos := x.pos + 1
        tape := setStop x.tape j x.tape.length, rest := x.rest.tail }
  | .colon => { x with st := .value, after := .afterMember, pos := x.pos + 1, rest := x.rest.tail }
  | .comma => { x with st := .key, after := .afterKey, pos := x.pos + 1, rest := x.rest.tail }

def Cfg.next (x : Cfg) : Act :=
  match x.rest with
  | [] => deltaEnd x.st
  | b :: _ => delta x.st b

def Cfg.adv (cap : Nat) (x : Cfg) : Cfg := x.act cap x.next

/-- `y` is reached from `x` by running the automaton while it is live. -/
inductive Reach (cap : Nat) : Cfg → Cfg → Prop
  | refl {x} : Reach cap x x
  | step {x y} : x.st.live = true → Reach cap (x.adv cap) y → Reach cap x y

def Cfg.init (src : List Byte) : Cfg :=
  { st := .value, after := .afterTop, ctx := 0, pos := 0, tape := [], rest := src }

theorem Reach.trans {cap x y z} (h : Reach cap x y) (h' : Reach cap y z) : Reach cap x z := by
  induction h with
  | refl => exact h'
  | step l _ ih => exact .step l (ih h')

theorem Reach.one {cap x y} (l : x.st.live = true) (h : x.adv cap = y) : Reach cap x y :=
  .step l (h ▸ .refl)

/-- The automaton is deterministic, so every partial run lies on the way to the end. -/
theorem Reach.resume {cap x y z} (h : Reach cap x y) (h' : Reach cap x z)
    (hz : z.st.live = false) : Reach cap y z := by
  induction h with
  | refl => exact h'
  | step l _ ih =>
    cases h' with
    | refl => rw [l] at hz; cases hz
    | step _ h' => exact ih h'

theorem Reach.unique {cap x y z} (h : Reach cap x y) (h' : Reach cap x z)
    (hy : y.st.live = false) (hz : z.st.live = false) : y = z := by
  cases h.resume h' hz with
  | refl => rfl
  | step l _ => rw [l] at hy; cases hy

end VJson
