import VJson.X86_32.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  i686 routines (untrusted: proven in `Proof.lean`).

    int32_t vjson_parse_i686(uint32_t *tape, const uint8_t *src, uint32_t n, uint32_t cap)
    int32_t vjson_unescape_i686(uint8_t *dst, const uint8_t *src, uint32_t n)

  System V i386 passes the arguments on the stack and returns in eax. There are
  too few registers, so most portable registers live in a stack frame:

    [esp +  0 .. 15]  the caller's ebx, esi, edi and ebp
    [esp + 16]        output address
    [esp + 20 .. 43]  portable registers 1 to 6
    [esp + 44 .. 75]  the extra variables
-/

namespace VJson.X86_32

inductive Loc
  | reg (r : Reg)
  | slot (i : Nat)

/-- Portable registers 0, 7 and 8 (position, class and action) get real registers. -/
def loc (r : Core.Reg) : Loc :=
  match r with
  | 0 => .reg 1 | 7 => .reg 0 | 8 => .reg 5
  | 1 => .slot 5 | 2 => .slot 6 | 3 => .slot 7 | 4 => .slot 8 | 5 => .slot 9 | 6 => .slot 10

/-- Copy a portable register to machine register `x`. -/
def fetch (x : Reg) (q : Core.Reg) : Instr := match loc q with
  | .reg r => .mov x r
  | .slot i => .load x 4 (4 * i)

/-- Copy machine register `x` to a portable register. -/
def put (q : Core.Reg) (x : Reg) : Instr := match loc q with
  | .reg r => .mov r x
  | .slot i => .store 4 (4 * i) x

/-- edx and edi are scratch, esi holds the input address and ebx the table address. -/
def lower : Lowering Core.isa isa where
  instr
    | .li d imm => [.movi 2 imm, put d 2]
    | .mov d a => [fetch 2 a, put d 2]
    | .addi d imm => [fetch 2 d, .addi 2 imm, put d 2]
    | .subi d imm => [fetch 2 d, .subi 2 imm, put d 2]
    | .add d a => [fetch 2 d, fetch 7 a, .add 2 7, put d 2]
    | .sub d a => [fetch 2 d, fetch 7 a, .sub 2 7, put d 2]
    | .shl d k => [fetch 2 d, .shl 2 k, put d 2]
    | .shr d k => [fetch 2 d, .shr 2 k, put d 2]
    | .low d k => [fetch 2 d, .low 2 k, put d 2]
    | .ldsrc d i => [fetch 7 i, .loadb 2 6 7, put d 2]
    | .ldtab d i => [fetch 7 i, .loadb 2 3 7, put d 2]
    | .ldw d k f => [fetch 2 k, .load 7 4 16, .lea 7 2, .load 2 7 (4 * f.val), put d 2]
    | .stw k f v => [fetch 2 k, .load 7 4 16, .lea 7 2, fetch 2 v, .store 7 (4 * f.val) 2]
    | .stb j off v => [fetch 2 j, .load 7 4 16, .add 7 2, fetch 2 v, .storeb 7 off.val 2]
    | .ldv d i => [.load 2 4 (4 * (11 + i.val)), put d 2]
    | .stv i a => [fetch 2 a, .store 4 (4 * (11 + i.val)) 2]
    | .plain _ _ => [] -- not used, see `Core.scalar`
    | .tick => []
  cond
    | .lt a b => ([fetch 2 a, fetch 7 b], .lt 2 7)
    | .lti a imm => ([fetch 2 a], .lti 2 imm)
    | .eqi a imm => ([fetch 2 a], .eqi 2 imm)

/-- Open the frame, save the caller's registers, and copy the arguments. The
    string decoder has no fourth argument, so it copies the length twice. -/
def enter (capacity : Nat) : List Instr :=
  [.subi 4 76, .store 4 0 3, .store 4 4 6, .store 4 8 7, .store 4 12 5,
   .getTable 3,
   .load 2 4 80, .store 4 16 2,
   .load 6 4 84,
   .load 2 4 88, .store 4 20 2,
   .load 2 4 capacity, .store 4 28 2]

/-- Both programs leave their result in portable register 2. -/
def leave : List Instr :=
  [fetch 0 2, .load 3 4 0, .load 6 4 4, .load 7 4 8, .load 5 4 12, .addi 4 76]

def routine (capacity : Nat) (p : Core.P) : P := .seq (.block (enter capacity)) (.seq (lower.prog p) (.block leave))

def parse : P := routine 92 (Core.parse false)
def strict : P := routine 92 (Core.parseStrict false)
def unescape : P := routine 88 Core.unescape

end VJson.X86_32
