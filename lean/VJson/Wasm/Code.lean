import VJson.Wasm.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  WebAssembly routines (untrusted: proven in `Proof.lean`).

    parse(tape, src, n, capacity) -> i32
    unescape(dst, src, n) -> i32
-/

namespace VJson.Wasm

/-- Where each portable register lives. Locals 0 and 1 keep the output and
    input addresses and local 11 the table address. -/
def loc (r : Core.Reg) : Local :=
  match r with
  | 0 => 4 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 10

/-- The extra variables live in locals 12–19. -/
def vloc (i : Core.Var) : Local := ⟨12 + i.val, by omega⟩

/-- The first `v128` local holds 16 bytes of input. Mark the ordinary ones in the second and find how many there are
    before one that is not: with one bit for each mark, add one. The carry runs through them and sets the first bit
    that was clear. -/
def count (d : Local) : List Instr :=
  [.vgt 1 0 0x1F, .vdrop 1 0 0x22, .vdrop 1 0 0x5C, .bitmask d 1, .opi .add d d 1, .ctz d d]

def lower : Lowering Core.isa isa where
  instr
    | .li d imm => [.const (loc d) imm]
    | .mov d a => [.copy (loc d) (loc a)]
    | .addi d imm => [.opi .add (loc d) (loc d) imm]
    | .subi d imm => [.opi .sub (loc d) (loc d) imm]
    | .add d a => [.op .add (loc d) (loc d) (loc a)]
    | .sub d a => [.op .sub (loc d) (loc d) (loc a)]
    | .shl d k => [.opi .shl (loc d) (loc d) k]
    | .shr d k => [.opi .shr (loc d) (loc d) k]
    | .low d k => [.opi .and (loc d) (loc d) (2 ^ k - 1)]
    | .ldsrc d i => [.loadb (loc d) 1 (loc i)]
    | .ldtab d i => [.loadb (loc d) 11 (loc i)]
    | .ldw d k f => [.load (loc d) 0 (loc k) (4 * f.val)]
    | .stw k f v => [.store 0 (loc k) (4 * f.val) (loc v)]
    | .stb j off v => [.storeb 0 (loc j) off.val (loc v)]
    | .ldv d i => [.copy (loc d) (vloc i)]
    | .stv i a => [.copy (vloc i) (loc a)]
    | .plain d i => .vload 0 1 (loc i) :: count (loc d)
    | .tick => []
  cond
    | .lt a b => ([], .lt (loc a) (loc b))
    | .lti a imm => ([], .lti (loc a) imm)
    | .eqi a imm => ([], .eqi (loc a) imm)

/-- Shift counts that WebAssembly would not reduce. -/
def shiftsFit : Core.Instr → Bool
  | .shl _ k | .shr _ k => k < 32
  | _ => true

/-- Reserve the entire module's table prefix, across all three exports. -/
def heap : Nat := 8192

/-- The caller's fourth argument is only read by the parser. -/
def routine (tape : Bool) (p : Core.P) : P :=
  let reject : P := .block [.const 0 0x80000000]
  .ite (.lti 0 heap) reject <|
  .ite (.lti 1 heap) reject <|
  .ite (.pastEnd 1 2 false) reject <|
  .ite (.pastEnd 0 (if tape then 3 else 2) tape) reject <|
  .seq (.block [.tableAt 11]) (.seq (lower.prog p) (.block [.copy 0 (loc 2)]))

def parse : P := routine true (Core.parse true)
def strict : P := routine true (Core.parseStrict true)
def unescape : P := routine false Core.unescape

def funcs : List Func :=
  [⟨"parse", 4, parse, parseTable⟩, ⟨"parse_strict", 4, strict, strictTable⟩, ⟨"unescape", 3, unescape, unescapeTable⟩]

end VJson.Wasm
