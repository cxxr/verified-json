import VJson.Arm.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  AArch64 routines (untrusted: proven in `Proof.lean`).

    int32_t vjson_parse_aarch64(uint32_t *tape, const uint8_t *src, uint32_t n, uint32_t cap)
    int32_t vjson_unescape_aarch64(uint8_t *dst, const uint8_t *src, uint32_t n)

  AAPCS64 passes the arguments in x0, x1, w2 and w3 and returns in w0. Only
  x0–x13 and v16–v26 are written, all of them caller-saved. The stack is not used.
-/

namespace VJson.Arm

/-- Where each portable register lives. x0 and x1 keep the output and input
    addresses, x12 the table address and x13 is scratch. -/
def loc (r : Core.Reg) : Reg :=
  match r with
  | 0 => 4 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 10

/-- The extra variables live in v16–v23. -/
def vloc (i : Core.Var) : Fin 32 := ⟨16 + i.val, by omega⟩

/-- v24 holds 16 bytes of input. Find how many are ordinary before one that is not: mark the ordinary ones, squeeze
    each mark into 4 bits, and add one. The carry runs through them and sets the first bit that was clear. -/
def count (d : Reg) : List Instr :=
  [.movb 25 0x1F, .cmgt 25 24 25, .movb 26 0x22, .cmeq 26 24 26, .bic 25 25 26, .movb 26 0x5C, .cmeq 26 24 26, .bic 25 25 26,
   .shrn 25 25, .fmovx 13 25, .addx 13 13 1, .ctz 13 13, .lsr d 13 2]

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
    | .ldtab d i => [.ldrb (loc d) 12 (loc i)]
    | .ldw d k f => [.lea 13 0 (loc k) 3, .ldr (loc d) 13 (4 * f.val)]
    | .stw k f v => [.lea 13 0 (loc k) 3, .str (loc v) 13 (4 * f.val)]
    | .stb j off v => [.lea 13 0 (loc j) 0, .strb (loc v) 13 off.val]
    | .ldv d i => [.fetch (loc d) (vloc i)]
    | .stv i a => [.park (vloc i) (loc a)]
    | .plain d i => .ldrq 24 1 (loc i) :: count (loc d)
    | .tick => []
  cond
    | .lt a b => ([], .lt (loc a) (loc b))
    | .lti a imm => ([], .lti (loc a) imm)
    | .eqi a imm => ([], .eqi (loc a) imm)

/-- The arguments are already in place. Only the table has to be found. -/
def enter : List Instr := [.adr 12]

/-- Both programs leave their result in portable register 2. -/
def leave : List Instr := [.mov 0 (loc 2)]

def routine (p : Core.P) : P := .seq (.block enter) (.seq (lower.prog p) (.block leave))

def parse : P := routine (Core.parse true)
def strict : P := routine (Core.parseStrict true)
def unescape : P := routine Core.unescape

end VJson.Arm
