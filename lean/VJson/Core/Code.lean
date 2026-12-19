import VJson.Core.Isa
import VJson.Automaton
import VJson.Unescape

/-!
  The parser and the string decoder as portable programs, with their tables.

  The parser spends one table lookup on the class of the next byte and one on
  what to do about it. A plain step only changes the state. Anything else
  opens, closes or finishes a tape entry. After an ordinary character inside a
  string, targets with vectors (`wide`) skip those that follow it, up to 16 at
  a time.
-/

namespace VJson

/-! ## Tables -/

/-- State numbers start at 4, so the row of state `s` starts at `64 * s.enc`
    and the first 256 table bytes are free for the byte classes. -/
def St.enc : St → Nat
  | .value => 4 | .arrayStart => 5 | .objectStart => 6 | .key => 7
  | .afterKey => 8 | .afterTop => 9 | .afterElement => 10 | .afterMember => 11
  | .str => 12 | .esc => 13 | .hexFirst => 14 | .hexD => 15 | .hex3 => 16 | .hex2 => 17 | .hex1 => 18
  | .high2 => 19 | .high1 => 20 | .lowSlash => 21 | .lowU => 22 | .lowD => 23 | .lowX => 24
  | .more1 => 25 | .more2 => 26 | .more3 => 27 | .moreE0 => 28 | .moreED => 29 | .moreF0 => 30 | .moreF4 => 31
  | .minus => 32 | .zero => 33 | .int => 34 | .dot => 35 | .frac => 36 | .exp => 37 | .expSign => 38
  | .expDigits => 39
  | .rue => 40 | .ue => 41 | .e => 42 | .alse => 43 | .lse => 44 | .se => 45 | .ull => 46 | .ll => 47 | .l => 48
  | .accept => 49 | .reject => 50 | .full => 51

def Act.enc : Act → Nat
  | .go s => s.enc
  | .push s => 64 + s.enc
  | .stop => 128 | .stopBefore => 129 | .close => 130 | .colon => 131 | .comma => 132

/-- The table's code for an action. An ordinary character inside a string gets its own. No state is 0, so no `push` uses it. -/
def code (s : St) (a : Act) : Nat := if s = .str ∧ a = .go .str then 64 else a.enc

def allStates : List St :=
  [.value, .arrayStart, .objectStart, .key, .afterKey, .afterTop, .afterElement, .afterMember,
   .str, .esc, .hexFirst, .hexD, .hex3, .hex2, .hex1, .high2, .high1, .lowSlash, .lowU, .lowD, .lowX,
   .more1, .more2, .more3, .moreE0, .moreED, .moreF0, .moreF4,
   .minus, .zero, .int, .dot, .frac, .exp, .expSign, .expDigits,
   .rue, .ue, .e, .alse, .lse, .se, .ull, .ll, .l]

/-- One byte from each class of bytes that no state tells apart. -/
def reps : List Byte :=
  [0x00, 0x09, ch ' ', ch '"', ch '\\', ch '/', ch '[', ch ']', ch '{', ch '}', ch ',', ch ':', ch '-', ch '+',
   ch '.', ch '0', ch '1', ch '8', ch 'A', ch 'C', ch 'D', ch 'E', ch 'a', ch 'b', ch 'd', ch 'e', ch 'f',
   ch 'l', ch 'n', ch 'r', ch 's', ch 't', ch 'u', ch '!', 0x80, 0x90, 0xA0, 0xC2, 0xE0, 0xE1, 0xED, 0xF0, 0xF1, 0xF4]

/-- The class of a byte: its position in `reps`. -/
def cls (b : Byte) : Nat :=
  if b = 0x09 ∨ b = 0x0A ∨ b = 0x0D then 1
  else if b < 0x20 then 0
  else if ch '1' ≤ b ∧ b ≤ ch '7' then 16
  else if b = ch '9' then 17
  else if b = ch 'B' then 18
  else if b = ch 'F' ∨ b = ch 'c' then 19
  else if 0x80 ≤ b ∧ b < 0x90 then 34
  else if 0x90 ≤ b ∧ b < 0xA0 then 35
  else if 0xA0 ≤ b ∧ b < 0xC0 then 36
  else if b = 0xC0 ∨ b = 0xC1 ∨ 0xF5 ≤ b then 0
  else if 0xC2 ≤ b ∧ b < 0xE0 then 37
  else if 0xE1 ≤ b ∧ b < 0xED ∨ b = 0xEE ∨ b = 0xEF then 39
  else if 0xF1 ≤ b ∧ b < 0xF4 then 42
  else (reps.idxOf? b).getD 33

/-- The column for the end of the input. -/
def endClass : Nat := 63

def transition (s k : Nat) : Nat :=
  let st := allStates.getD (s - 4) .reject
  if k = endClass then (deltaEnd st).enc else code st (delta st (reps.getD k 0))

/-- Byte classes, then one row of 64 actions per state. -/
@[irreducible] def parseTable : List Byte := List.ofFn (n := 49 * 64) fun i =>
  .ofNat 8 (if i.val < 256 then cls (.ofNat 8 i.val) else transition (i.val / 64) (i.val % 64))

def hexByte (b : Byte) : Byte := .ofNat 8 (hexNat b)

/-- Simple escapes by character, then hex digit values by character. -/
@[irreducible] def unescapeTable : List Byte := List.ofFn (n := 512) fun i =>
  if i.val < 256 then escapeByte (.ofNat 8 i.val) else hexByte (.ofNat 8 (i.val - 256))

namespace Core
open Instr Cond

/-! ## Parser

`I` input position, `N` input length, `K` tape length, `CAP` tape capacity,
`ST` state, `AF` state after the current value or key, `CTX` context word,
`C` and `A` scratch. The result is left in `K`. -/

abbrev I : Reg := 0
abbrev N : Reg := 1
abbrev K : Reg := 2
abbrev CAP : Reg := 3
abbrev ST : Reg := 4
abbrev AF : Reg := 5
abbrev CTX : Reg := 6
abbrev C : Reg := 7
abbrev A : Reg := 8

def seqs : List P → P
  | [] => .block []
  | [p] => p
  | p :: ps => .seq p (seqs ps)

def classify : P := .ite (lt I N) (.block [ldsrc C I, ldtab C C]) (.block [li C endClass])

def lookup : List Instr := [mov A ST, shl A 6, add A C, ldtab A A]

def doGo : P := .block [mov ST A, addi I 1]

/-- Open an entry holding the start offset and the parent's context word. -/
def doPush : P :=
  .ite (lt K CAP)
    (.seq (.block [mov ST A, subi ST 64, stw K 0 I, stw K 1 CTX, addi K 1, addi I 1])
      (.ite (eqi ST St.arrayStart.enc) (.block [mov CTX K, add CTX K, li AF St.afterElement.enc])
        (.ite (eqi ST St.objectStart.enc) (.block [mov CTX K, add CTX K, addi CTX 1, li AF St.afterKey.enc])
          (.block []))))
    (.block [li ST St.full.enc])

def doStop : P :=
  .seq (.ite (eqi A 128) (.block [addi I 1]) (.block []))
    (.block [mov C K, subi C 1, stw C 1 I, mov ST AF])

/-- Find the open entry through the context word, restore its parent and
    record where it ends. -/
def doClose : P :=
  .seq (.block [mov C CTX, shr C 1, subi C 1, ldw CTX C 1, stw C 1 K, addi I 1])
    (.seq (.ite (eqi CTX 0) (.block [li AF St.afterTop.enc])
        (.block [mov AF CTX, low AF 1, addi AF St.afterElement.enc]))
      (.block [mov ST AF]))

/-- Skip ordinary characters, if 16 bytes are left to look at. The ticks and `plain` count for 19 steps, which is how many
    instructions the longest translation takes. -/
def skip : P :=
  .seq (.block [mov C N, sub C I]) <| .ite (lti C 16) (.block []) <|
  .seq (.block (List.replicate 18 tick ++ [plain C I])) <|
  -- predicting that all are ordinary is faster than waiting for the count
  .ite (eqi C 16) (.block [addi I 16]) (.block [add I C])

def doPlain (wide : Bool) : P := .seq (.block [addi I 1]) (if wide then skip else .block [])

def doColon : P := .block [li ST St.value.enc, li AF St.afterMember.enc, addi I 1]
def doComma : P := .block [li ST St.key.enc, li AF St.afterKey.enc, addi I 1]

def other : P :=
  .ite (lti A 128) doPush <| .ite (lti A 130) doStop <|
  .ite (eqi A 130) doClose <| .ite (eqi A 131) doColon doComma

def dispatch (wide : Bool) : P := .ite (lti A 64) doGo <| .ite (eqi A 64) (doPlain wide) other

def parseLoop (wide : Bool) : P := .while (lti ST St.accept.enc) (seqs [classify, .block lookup, dispatch wide])

def parseInit : List Instr :=
  [li I 0, li K 0, li ST St.value.enc, li AF St.afterTop.enc, li CTX 0]

/-- Entries on success, `-(offset + 1)` on malformed input, 0 if the tape is too short. -/
def parseFinish : P :=
  .ite (eqi ST St.accept.enc) (.block []) <|
  .ite (eqi ST St.reject.enc) (.block [li K 0, sub K I]) (.block [li K 0])

def parse (wide : Bool) : P := seqs [.block parseInit, parseLoop wide, parseFinish]

/-! ## String decoder

`I` input position, `N` input length, `J` output length (the result),
`A` code point, `B`, `T` and `C` scratch. -/

abbrev J : Reg := 2
abbrev T : Reg := 4
abbrev B : Reg := 5

def hexDigit (d : Reg) : List Instr :=
  [ldsrc C I, addi C 256, ldtab C C, shl d 4, add d C, addi I 1]
def hexQuad (d : Reg) : List Instr :=
  li d 0 :: (hexDigit d ++ hexDigit d ++ hexDigit d ++ hexDigit d)

/-- Store `lead + (A >> k)`, or a continuation byte, at `J + off`. -/
def lead (k base : Nat) : List Instr := [mov C A, shr C k, addi C base, stb J 0 C]
def trail (k : Nat) (off : Fin 4) : List Instr := [mov C A, shr C k, low C 6, addi C 0x80, stb J off C]
def last (off : Fin 4) : List Instr := [mov C A, low C 6, addi C 0x80, stb J off C]

def putUtf8 : P :=
  .ite (lti A 0x80) (.block [stb J 0 A, addi J 1]) <|
  .ite (lti A 0x800) (.block (lead 6 0xC0 ++ last 1 ++ [addi J 2])) <|
  .ite (lti A 0x10000) (.block (lead 12 0xE0 ++ trail 6 1 ++ last 2 ++ [addi J 3])) <|
  .block (lead 18 0xF0 ++ trail 12 1 ++ trail 6 2 ++ last 3 ++ [addi J 4])

/-- Give up on truncated input, which the parser never accepts. -/
def truncated : P := .block [mov I N]

def unicodeEscape : P :=
  .seq (.block [mov T N, sub T I]) <|
  .ite (lti T 4) truncated <|
  .seq (.block (hexQuad A ++ [li B 0xD800, mov T A, sub T B])) <|
  .ite (lti T 0x400)
    (.seq (.block [mov C N, sub C I]) <|
     .ite (lti C 6) truncated <|
     .seq (.block (addi I 2 :: hexQuad B ++ [mov A T, shl A 10, add A B, li B 0x2400, add A B])) putUtf8)
    putUtf8

def unescapeStep : P :=
  .seq (.block [ldsrc C I, addi I 1]) <|
  .ite (eqi C 0x5C)
    (.ite (lt I N)
      (.seq (.block [ldsrc C I, addi I 1])
        (.ite (eqi C 0x75) unicodeEscape (.block [ldtab C C, stb J 0 C, addi J 1])))
      (.block []))
    (.block [stb J 0 C, addi J 1])

def unescape : P := .seq (.block [li I 0, li J 0]) (.while (lt I N) unescapeStep)

end Core
end VJson
