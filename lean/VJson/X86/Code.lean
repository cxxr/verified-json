import VJson.X86.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  x86-64 routines (untrusted: proven in `Proof.lean`).

    int32_t vjson_parse_x86_64(uint32_t *tape, const uint8_t *src, uint32_t n, uint32_t cap)
    int32_t vjson_unescape_x86_64(uint8_t *dst, const uint8_t *src, uint32_t n)

  System V AMD64 passes the arguments in rdi, rsi, edx and ecx and returns in
  eax. The routines borrow rbx, rbp and r12, keeping the caller's values in
  xmm0–xmm2 (all caller-saved), so they never write to the stack.
-/

namespace VJson.X86

/-- Where each portable register lives. rdi and rsi keep the output and input
    addresses and r12 the table address. -/
def loc (r : Core.Reg) : Reg :=
  match r with
  | 0 => 0 | 1 => 2 | 2 => 8 | 3 => 1 | 4 => 9 | 5 => 10 | 6 => 11 | 7 => 3 | 8 => 5

/-- The extra variables live in xmm3–xmm10. -/
def vloc (i : Core.Var) : Fin 16 := ⟨3 + i.val, by omega⟩

/-- xmm11 holds 16 bytes of input. Mark the ordinary ones in xmm13. SSE2 has no constants, so they come from `d`. -/
def marks (d : Reg) : List Instr :=
  [.movi d 0x1F1F1F1F, .park 12 d, .splat 12 12, .movdqa 13 11, .pcmpgtb 13 12,
   .movi d 0x22222222, .park 12 d, .splat 12 12, .pcmpeqb 12 11, .pandn 12 13,
   .movi d 0x5C5C5C5C, .park 13 d, .splat 13 13, .pcmpeqb 13 11, .pandn 13 12]

/-- Find how many there are before one that is not: with one bit for each mark, add one. The carry runs through them and
    sets the first bit that was clear. -/
def count (d : Reg) : List Instr := marks d ++ [.pmovmskb d 13, .addi d 1, .bsf d d]

def lower : Lowering Core.isa isa where
  instr
    | .li d imm => [.movi (loc d) imm]
    | .mov d a => [.mov (loc d) (loc a)]
    | .addi d imm => [.addi (loc d) imm]
    | .subi d imm => [.subi (loc d) imm]
    | .add d a => [.add (loc d) (loc a)]
    | .sub d a => [.sub (loc d) (loc a)]
    | .shl d k => [.shl (loc d) k]
    | .shr d k => [.shr (loc d) k]
    | .low d k => [.low (loc d) k]
    | .ldsrc d i => [.loadb (loc d) 6 (loc i)]
    | .ldtab d i => [.loadb (loc d) 12 (loc i)]
    | .ldw d k f => [.load (loc d) 7 (loc k) (4 * f.val)]
    | .stw k f v => [.store 7 (loc k) (4 * f.val) (loc v)]
    | .stb j off v => [.storeb 7 (loc j) off.val (loc v)]
    | .ldv d i => [.fetch (loc d) (vloc i)]
    | .stv i a => [.park (vloc i) (loc a)]
    | .plain d i => .movdqu 11 6 (loc i) :: count (loc d)
    | .tick => []
  cond
    | .lt a b => ([], .lt (loc a) (loc b))
    | .lti a imm => ([], .lti (loc a) imm)
    | .eqi a imm => ([], .eqi (loc a) imm)

/-- Save the borrowed registers, then clear every high half so that 32-bit
    values can be used as 64-bit indices. -/
def enter : List Instr :=
  [.save 0 3, .save 1 5, .save 2 12,
   .mov 0 0, .mov 1 1, .mov 2 2, .mov 3 3, .mov 5 5, .mov 8 8, .mov 9 9, .mov 10 10, .mov 11 11, .lea 12]

/-- Both programs leave their result in portable register 2. -/
def leave : List Instr := [.mov 0 (loc 2), .restore 3 0, .restore 5 1, .restore 12 2]

def routine (p : Core.P) : P := .seq (.block enter) (.seq (lower.prog p) (.block leave))

def parse : P := routine (Core.parse true)
def strict : P := routine (Core.parseStrict true)
def unescape : P := routine Core.unescape

end VJson.X86
