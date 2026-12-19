import VJson.Arm32.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  ARMv7-A routines (untrusted: proven in `Proof.lean`).

    int32_t vjson_parse_armv7(uint32_t *tape, const uint8_t *src, uint32_t n, uint32_t cap)
    int32_t vjson_unescape_armv7(uint8_t *dst, const uint8_t *src, uint32_t n)

  AAPCS passes the arguments in r0–r3 and returns in r0. The routines borrow
  r4–r11, keeping the caller's values in d0–d3 (all caller-saved), so they
  never touch the stack.
-/

namespace VJson.Arm32

/-- Where each portable register lives. r0 and r1 keep the output and input
    addresses, r10 the table address and r11 is scratch. -/
def loc (r : Core.Reg) : Reg :=
  match r with
  | 0 => 12 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9

/-- The extra variables live in s8–s15, the halves of d4–d7. -/
def vloc (i : Core.Var) : Fin 16 × Bool := (⟨4 + i.val / 2, by omega⟩, i.val % 2 == 1)

def lower : Lowering Core.isa isa where
  instr
    | .li d imm => [.movi (loc d) imm]
    | .mov d a => [.mov (loc d) (loc a)]
    | .addi d imm => [.addi (loc d) (loc d) imm]
    | .subi d imm => [.subi (loc d) (loc d) imm]
    | .add d a => [.add (loc d) (loc d) (loc a)]
    | .sub d a => [.sub (loc d) (loc d) (loc a)]
    | .shl d k => [.lsl (loc d) (loc d) k]
    | .shr d k => [.lsr (loc d) (loc d) k]
    | .low d k => [.low (loc d) (loc d) k]
    | .ldsrc d i => [.ldrb (loc d) 1 (loc i)]
    | .ldtab d i => [.ldrb (loc d) 10 (loc i)]
    | .ldw d k f => [.lea 11 0 (loc k) 3, .ldr (loc d) 11 (4 * f.val)]
    | .stw k f v => [.lea 11 0 (loc k) 3, .str (loc v) 11 (4 * f.val)]
    | .stb j off v => [.lea 11 0 (loc j) 0, .strb (loc v) 11 off.val]
    | .ldv d i => [.fetch (loc d) (vloc i).1 (vloc i).2]
    | .stv i a => [.park (vloc i).1 (vloc i).2 (loc a)]
    | .plain _ _ => [] -- not used, see `Core.scalar`
    | .tick => []
  cond
    | .lt a b => ([], .lt (loc a) (loc b))
    | .lti a imm => ([], .lti (loc a) imm)
    | .eqi a imm => ([], .eqi (loc a) imm)

def enter : List Instr := [.save 0 4 5, .save 1 6 7, .save 2 8 9, .save 3 10 11, .adr 10]

/-- Both programs leave their result in portable register 2. -/
def leave : List Instr := [.mov 0 (loc 2), .restore 4 5 0, .restore 6 7 1, .restore 8 9 2, .restore 10 11 3]

def routine (p : Core.P) : P := .seq (.block enter) (.seq (lower.prog p) (.block leave))

def parse : P := routine (Core.parse false)
def strict : P := routine (Core.parseStrict false)
def unescape : P := routine Core.unescape

end VJson.Arm32
