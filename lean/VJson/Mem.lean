import VJson.Spec

/-!
  Byte-addressed memory and access permissions shared by the target models
  (TRUSTED definitions). `w` is the width of an address.
-/

namespace VJson

abbrev Mem (w : Nat) := BitVec w → Byte

variable {w : Nat}

/-- Little-endian 32-bit load. -/
def Mem.load32 (m : Mem w) (a : BitVec w) : BitVec 32 :=
  m (a + .ofNat w 3) ++ m (a + .ofNat w 2) ++ m (a + .ofNat w 1) ++ m a

def Mem.store8 (m : Mem w) (a : BitVec w) (v : Byte) : Mem w := fun x => if x = a then v else m x

/-- Little-endian 32-bit store. -/
def Mem.store32 (m : Mem w) (a : BitVec w) (v : BitVec 32) : Mem w := fun x =>
  if (x - a).toNat < 4 then v.extractLsb' (8 * (x - a).toNat) 8 else m x

/-- `size` bytes starting at address `base`. -/
structure Region (w : Nat) where
  base : BitVec w
  size : Nat

/-- All of the `k` bytes from address `a` up lie in the region. Natural
    numbers, so nothing here can wrap around. -/
def Region.Has (r : Region w) (a k : Nat) : Prop := r.base.toNat ≤ a ∧ a + k ≤ r.base.toNat + r.size

def Region.Disjoint (r r' : Region w) : Prop := ∀ a, r.Has a 1 → ¬ r'.Has a 1

/-- The memory a call may use, and how. Anything else is off limits, even to
    a read whose result is ignored. -/
structure Layout (w : Nat) where
  /-- input bytes, read only -/
  src : Region w
  /-- output, writable -/
  out : Region w
  /-- lookup table, read only -/
  tab : Region w
  /-- arguments passed on the stack, read only -/
  args : Region w := ⟨0, 0⟩
  /-- return address on the stack, which may be neither read nor written -/
  ret : Region w := ⟨0, 0⟩
  /-- scratch stack space below the stack pointer, readable and writable -/
  frame : Region w := ⟨0, 0⟩
  /-- whether the output may also be read back -/
  readOut : Bool := true
  /-- whether every access to a word must be at a multiple of 4 -/
  aligned : Bool := false

/-- The `k` bytes at address `a` may be loaded together by an instruction that does not care where they start. -/
def Layout.Readable (L : Layout w) (a k : Nat) : Prop :=
  L.src.Has a k ∨ (L.readOut = true ∧ L.out.Has a k) ∨ L.tab.Has a k ∨ L.args.Has a k ∨ L.frame.Has a k

/-- The `k` bytes at address `a` may be loaded together. -/
def Layout.CanRead (L : Layout w) (a k : Nat) : Prop := (L.aligned = true → k ∣ a) ∧ L.Readable a k

/-- The `k` bytes at address `a` may be stored together. -/
def Layout.CanWrite (L : Layout w) (a k : Nat) : Prop :=
  (L.aligned = true → k ∣ a) ∧ (L.out.Has a k ∨ L.frame.Has a k)

/-- No region wraps past the end of the address space, and nothing overlaps
    the writable ones or the return address. -/
structure Layout.Valid (L : Layout w) : Prop where
  src_fits : L.src.base.toNat + L.src.size ≤ 2 ^ w
  out_fits : L.out.base.toNat + L.out.size ≤ 2 ^ w
  tab_fits : L.tab.base.toNat + L.tab.size ≤ 2 ^ w
  args_fits : L.args.base.toNat + L.args.size ≤ 2 ^ w
  frame_fits : L.frame.base.toNat + L.frame.size ≤ 2 ^ w
  out_src : L.out.Disjoint L.src
  out_tab : L.out.Disjoint L.tab
  out_args : L.out.Disjoint L.args
  out_frame : L.out.Disjoint L.frame
  frame_src : L.frame.Disjoint L.src
  frame_tab : L.frame.Disjoint L.tab
  frame_args : L.frame.Disjoint L.args
  ret_fits : L.ret.base.toNat + L.ret.size ≤ 2 ^ w
  src_ret : L.src.Disjoint L.ret
  tab_ret : L.tab.Disjoint L.ret
  args_ret : L.args.Disjoint L.ret
  out_ret : L.out.Disjoint L.ret
  frame_ret : L.frame.Disjoint L.ret
  /-- aligned accesses can only be promised for memory that starts aligned -/
  starts_aligned : L.aligned = true → 4 ∣ L.out.base.toNat ∧ 4 ∣ L.args.base.toNat ∧ 4 ∣ L.frame.base.toNat

/-- No part of a permitted read, including a multi-byte read, touches the return slot. -/
theorem Layout.Valid.read_avoids_ret {L : Layout w} (h : L.Valid) {a k i : Nat}
    (hr : L.Readable a k) (lo : a ≤ i) (hi : i < a + k) : ¬ L.ret.Has i 1 := by
  have sub (r : Region w) (hr : r.Has a k) : r.Has i 1 := by unfold Region.Has at *; omega
  rcases hr with hr | ⟨_, hr⟩ | hr | hr | hr
  · exact h.src_ret i (sub _ hr)
  · exact h.out_ret i (sub _ hr)
  · exact h.tab_ret i (sub _ hr)
  · exact h.args_ret i (sub _ hr)
  · exact h.frame_ret i (sub _ hr)

/-- The bytes of `l` are in memory from `a` up. -/
def Mem.Holds (m : Mem w) (a : BitVec w) (l : List Byte) : Prop := ∀ i b, l[i]? = some b → m (a + .ofNat w i) = b

/-- Memory outside the writable regions is untouched. -/
def Layout.Unchanged (L : Layout w) (m m' : Mem w) : Prop := ∀ a, ¬ L.CanWrite a.toNat 1 → m' a = m a

/-- What something else may write to while a routine runs: the input, except where it overlaps the
    lookup table, the arguments or the return address, which belong to the program and the call. -/
def Layout.Shared (L : Layout w) (a : BitVec w) : Prop := L.src.Has a.toNat 1 ∧ ¬ L.tab.Has a.toNat 1 ∧ ¬ L.args.Has a.toNat 1 ∧ ¬ L.ret.Has a.toNat 1

/-- `m'` is `m` after something else wrote to the input. -/
def Layout.InputChanged (L : Layout w) (m m' : Mem w) : Prop := ∀ a, ¬ L.Shared a → m' a = m a

/-- So any region that does not overlap them is intact. -/
theorem Layout.Unchanged.region {L : Layout w} {m m' : Mem w} (h : L.Unchanged m m') {r : Region w} (ho : L.out.Disjoint r)
    (hf : L.frame.Disjoint r) {a : BitVec w} (ha : r.Has a.toNat 1) : m' a = m a :=
  h a fun ⟨_, hw⟩ => hw.elim (fun x => ho _ x ha) (fun x => hf _ x ha)

end VJson
