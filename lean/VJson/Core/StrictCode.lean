import VJson.Core.Code

/-!
  The strict parser: the parser, then a check that no object repeats a key.

  Keys are sorted by the text they stand for, so equal keys end up side by
  side. That takes `n log n` steps whatever the input is. The sort works on
  copies of the key entries in the unused part of the tape.
-/

namespace VJson

/-- The parser's table, then the string decoder's. -/
@[irreducible] def strictTable : List Byte := parseTable ++ unescapeTable

namespace Core
open Instr Cond

/-! ## Reading one character

`p` is the position of the next byte, before `e`, and `v` receives the code
point. `C` and `T` are scratch. The parser has already accepted the string, so
it cannot end in the middle of a character. The checks for that are there in
case the input has changed since, and then `v` means nothing. -/

namespace Strict

abbrev C : Reg := 6
abbrev T : Reg := 7

/-- Offsets of the two halves of the string decoder's table. -/
abbrev escapes : Nat := 3136
abbrev digits : Nat := 3392

def digit (p v : Reg) : List Instr := [ldsrc C p, addi C digits, ldtab C C, shl v 4, add v C, addi p 1]
def quad (p v : Reg) : List Instr := li v 0 :: (digit p v ++ digit p v ++ digit p v ++ digit p v)
def tail (p v : Reg) : List Instr := [ldsrc C p, low C 6, shl v 6, add v C, addi p 1]

/-- Run `q` if `k` bytes are left, and go to the end if not. -/
def need (p e t : Reg) (k : Nat) (q : P) : P := .seq (.block [mov t e, sub t p]) (.ite (lti t k) (.block [mov p e]) q)

def unicode (p v e : Reg) : P :=
  need p e T 4 <|
  .seq (.block (quad p v ++ [li C 0xD800, mov T v, sub T C])) <|
  .ite (lti T 0x400) (need p e C 6 (.block (addi p 2 :: quad p v ++ [shl T 10, add v T, li C 0x2400, add v C]))) (.block [])

def next (p v e : Reg) : P :=
  .seq (.block [ldsrc v p, addi p 1]) <|
  .ite (lti v 0x80)
    (.ite (eqi v 0x5C)
      (.ite (lt p e)
        (.seq (.block [ldsrc v p, addi p 1]) <|
          .ite (eqi v 0x75) (unicode p v e) (.block [addi v escapes, ldtab v v]))
        (.block []))
      (.block [])) <|
  .ite (lti v 0xE0) (.ite (lt p e) (.block (low v 5 :: tail p v)) (.block [])) <|
  .ite (lti v 0xF0) (need p e T 2 (.block (low v 4 :: tail p v ++ tail p v))) <|
  need p e T 3 (.block (low v 3 :: tail p v ++ tail p v ++ tail p v))

/-! ## Comparing two keys

`PA` up to `EA` and `PB` up to `EB` are the insides of two strings. Afterwards
`VA` and `VB` compare as the texts do. -/

abbrev PA : Reg := 0
abbrev EA : Reg := 1
abbrev PB : Reg := 2
abbrev EB : Reg := 3
abbrev VA : Reg := 4
abbrev VB : Reg := 5

/-- `C` is zero if `VA` and `VB` are equal. -/
def differ : P := .block [mov C VA, sub C VB]

def compareStep : P :=
  .ite (lt PB EB)
    (seqs [next PA VA EA, next PB VB EB, differ, .ite (eqi C 0) (.block []) (.block [mov PA EA])])
    (.block [li VA 1, li VB 0, mov PA EA])

def compare : P :=
  seqs [.block [li VA 0, li VB 0], .while (lt PA EA) compareStep, differ,
    .ite (eqi C 0) (.ite (lt PB EB) (.block [li VB 1, li VA 0]) (.block [])) (.block [])]

/-- Compare the strings at tape entries `r6` and `r4`. -/
def compareEntries : P :=
  .seq (.block [ldw PA 6 0, addi PA 1, ldw EA 6 1, subi EA 1, ldw PB 4 0, addi PB 1, ldw EB 4 1, subi EB 1]) compare

/-! ## Sorting

The keys start out at tape index `K`, and each pass merges runs of `W` keys
from one of two buffers into the other. `PI` and `PR` are the next entries of
the left and the right run, `MID` is the end of the left run, `PEND` the end of
the buffer and `PD` the next free entry of the other buffer. -/

abbrev vK : Var := 0
abbrev vCAP : Var := 1
abbrev vJ : Var := 2
abbrev vW : Var := 3
abbrev vPI : Var := 4
abbrev vPR : Var := 5
abbrev vPD : Var := 6
abbrev vPEND : Var := 7
abbrev MID : Reg := 8

/-- Move the entry at `x` to the output. -/
def take (x : Var) : P :=
  .block [ldv 0 x, ldw 1 0 0, ldw 2 0 1, ldv 3 vPD, stw 3 0 1, stw 3 1 2, addi 3 1, stv vPD 3, addi 0 1, stv x 0]

/-- `r0 := PI + PR` and `r1 := MID +` the end of the right run. Entries remain while `r0 < r1`. -/
def mergeHead : P :=
  seqs [.block [mov 1 MID, ldv 2 vW, add 1 2, ldv 2 vPEND], .ite (lt 2 1) (.block [mov 1 2]) (.block []),
    .block [add 1 MID, ldv 0 vPI, ldv 2 vPR, add 0 2]]

/-- Entries with the same text keep the order they had. -/
def choose : P :=
  seqs [compareEntries, differ,
    .ite (eqi C 0) (.block [ldv VA vPI, ldw VA VA 0, ldv VB vPR, ldw VB VB 0]) (.block []),
    .ite (lt VB VA) (take vPR) (take vPI)]

def mergeStep : P :=
  seqs [.block [mov 5 1, sub 5 MID, ldv 6 vPI, ldv 4 vPR],
    .ite (lt 6 MID) (.ite (lt 4 5) choose (take vPI)) (take vPR),
    mergeHead]

def mergeRuns : P := .seq mergeHead (.while (lt 0 1) mergeStep)

def passStep : P :=
  seqs [.block [ldv 2 vW, add 0 2], .ite (lt 1 0) (.block [mov 0 1]) (.block []), .block [mov MID 0, stv vPR 0],
    mergeRuns, .block [ldv 0 vPR, stv vPI 0, ldv 1 vPEND]]

def passLoop : P := .while (lt 0 1) passStep

/-- The buffers trade places. -/
def swap : P :=
  seqs [.block [ldv 0 vPEND, ldv 1 vPD, stv vPEND 1, ldv 2 vK],
    .ite (lt 1 0) (.block [stv vPI 2]) (.block [stv vPI 0, stv vPD 2]),
    .block [ldv 0 vW, add 0 0, stv vW 0, ldv 1 vPEND, ldv 2 vPI, sub 1 2]]

def sort : P := .while (lt 0 1) (seqs [.block [ldv 0 vPI, ldv 1 vPEND], passLoop, swap])

/-! ## Looking for equal neighbours

`BEST` is where the first repeated key found so far starts. -/

abbrev BEST : Reg := 8

def scanStep : P :=
  seqs [.block [stv vPR 0, mov 4 0, mov 6 0, subi 6 1], compareEntries, differ,
    .ite (eqi C 0) (.seq (.block [ldv 0 vPR, ldw 0 0 0]) (.ite (lt 0 BEST) (.block [mov BEST 0]) (.block []))) (.block []),
    .block [ldv 0 vPR, addi 0 1, ldv 1 vPEND]]

def scan : P :=
  .seq (.block [ldv 0 vPI, ldv 1 vPEND, li BEST 0, subi BEST 1, addi 0 1]) (.while (lt 0 1) scanStep)

/-! ## One object, then all of them

Between objects `r0` is the index of the entry to look at and `r2` the number
of entries. To stop early, both become the result. -/

/-- Copy the key at `r4` to `r6` and step over the value after it. -/
def collectStep : P :=
  .ite (lt 6 7)
    (seqs [.block [ldw 8 4 0, stw 6 0 8, ldw 8 4 1, stw 6 1 8, addi 6 1, addi 4 1, ldw 8 4 0, ldsrc 8 8, low 8 5],
      -- of all the bytes that begin a value only the two opening brackets end in these five bits
      .ite (eqi 8 0x1B) (.block [ldw 4 4 1]) (.block [addi 4 1])])
    (.block [addi 6 1, mov 4 5])

def verdict : P :=
  .seq (.block [addi BEST 1]) <|
  .ite (eqi BEST 0) (.block [ldv 0 vJ, addi 0 1, ldv 2 vK]) (.block [li 2 0, sub 2 BEST, mov 0 2])

def object : P :=
  seqs [.block [stv vJ 0, ldw 5 0 1, mov 4 0, addi 4 1, mov 6 2, ldv 7 vCAP],
    -- an object never ends past the tape, unless the byte that said it was one has changed
    .ite (lt 2 5) (.block [mov 5 2]) (.block []), .while (lt 4 5) collectStep,
    .block [mov 8 6, sub 8 2, add 8 6],
    .ite (lt 7 8) (.block [li 2 0, mov 0 2]) <|
      seqs [.block [stv vPI 2, stv vPD 6, stv vPEND 6, mov 1 6, sub 1 2, li 0 1, stv vW 0], sort, scan, verdict]]

def checkStep : P :=
  .seq (.block [ldw 4 0 0, ldsrc 4 4]) (.ite (eqi 4 0x7B) object (.block [addi 0 1]))

def check : P := .seq (.block [stv vK 2, stv vCAP 3, li 0 0]) (.while (lt 0 2) checkStep)

def finish : P :=
  .ite (eqi ST St.accept.enc) check <|
  .ite (eqi ST St.reject.enc) (.block [li K 0, sub K I]) (.block [li K 0])

end Strict

/-- The parser, except that an object may not repeat a key. -/
def parseStrict (wide : Bool) : P := seqs [.block parseInit, parseLoop wide, Strict.finish]

end Core
end VJson
