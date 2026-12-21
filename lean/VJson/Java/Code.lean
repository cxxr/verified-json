import VJson.Java.Isa
import VJson.Core.StrictCode
import VJson.Lower

/-
  The Java methods (untrusted: proven in `Proof.lean`).

    int parse(int[] start, int[] stop, byte[] src, int n, int capacity)
    int unescape(byte[] dst, byte[] src, int n)
-/

namespace VJson.Java

def loc (r : Core.Reg) : Local := ⟨r.val, by omega⟩
def vloc (i : Core.Var) : Local := ⟨9 + i.val, by omega⟩

def lower : Lowering Core.isa isa where
  instr
    | .li d imm => [.const (loc d) imm]
    | .mov d a => [.copy (loc d) (loc a)]
    | .addi d imm => [.addi (loc d) imm]
    | .subi d imm => [.subi (loc d) imm]
    | .add d a => [.add (loc d) (loc a)]
    | .sub d a => [.sub (loc d) (loc a)]
    | .shl d k => [.shl (loc d) k]
    | .shr d k => [.ushr (loc d) k]
    | .low d k => [.andi (loc d) (2 ^ k - 1)]
    | .ldsrc d i => [.src (loc d) (loc i)]
    | .ldtab d i => [.tab (loc d) (loc i)]
    | .ldw d k 0 => [.start (loc d) (loc k)]
    | .ldw d k 1 => [.stop (loc d) (loc k)]
    | .stw k 0 v => [.setStart (loc k) (loc v)]
    | .stw k 1 v => [.setStop (loc k) (loc v)]
    | .stb j off v => [.setDst (loc j) off.val (loc v)]
    | .ldv d i => [.copy (loc d) (vloc i)]
    | .stv i a => [.copy (vloc i) (loc a)]
    -- not used without vectors
    | .plain .. | .tick => []
  cond
    | .lt a b => ([], .lt (loc a) (loc b))
    | .lti a imm => ([], .lti (loc a) imm)
    | .eqi a imm => ([], .eqi (loc a) imm)

/-- What a method that writes a tape may contain, and one that writes text. -/
def fits (tape : Bool) : Core.Instr → Bool
  | .shl _ k | .shr _ k => k < 32
  | .ldw .. | .stw .. => tape
  | .stb .. => !tape
  | .plain .. => false
  | _ => true

def parse : P := lower.prog (Core.parse false)
def strict : P := lower.prog (Core.parseStrict false)
def unescape : P := lower.prog Core.unescape

end VJson.Java
