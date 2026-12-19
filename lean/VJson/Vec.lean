import VJson.Spec

/-!
  128-bit vector registers, shared by the target models (TRUSTED definitions).
-/

namespace VJson

/-- Sixteen byte lanes. Lane 0 is the lowest and is loaded from the lowest address. -/
abbrev Vec := Fin 16 → Byte

namespace Vec

/-- The first `n` lanes as one little-endian number. -/
def nat (q : Vec) : Nat → Nat
  | 0 => 0
  | n + 1 => q.nat n + 256 ^ n * (q (.ofNat 16 n)).toNat

/-- A number written to the lanes. Those it does not reach are 0. -/
def ofNat (v : Nat) : Vec := fun j => .ofNat 8 (v / 256 ^ j.val)

def low32 (q : Vec) : BitVec 32 := .ofNat 32 (q.nat 4)
def low64 (q : Vec) : BitVec 64 := .ofNat 64 (q.nat 8)

/-- All ones where the condition holds and 0 elsewhere, as vector comparisons give. -/
def mask (p : Fin 16 → Bool) : Vec := fun j => if p j then 0xFF else 0

/-- The top bit of each of the first `n` lanes, that of lane `j` in bit `j`. -/
def topBits (q : Vec) : Nat → Nat
  | 0 => 0
  | n + 1 => q.topBits n + 2 ^ n * (q (.ofNat 16 n)).msb.toNat

end Vec

/-- The position of the lowest set bit, or `w` if no bit is set. -/
def lowestBit {w : Nat} (v : BitVec w) : Nat := ((List.range w).find? fun j => v.getLsbD j).getD w

end VJson
