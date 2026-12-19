import VJson.Vec

/-! Counting ordinary characters with vectors (untrusted, proven): one bit, or
    four, for each lane, plus one, and then the position of the lowest set bit. -/

namespace VJson

/-- An ordinary character of a string, of one byte: not a control character, a quote or a backslash. -/
def plainByte (b : Byte) : Bool := 0x20 ≤ b && b < 0x80 && b != ch '"' && b != ch '\\'

/-- How many of `p 0`, `p 1`, ... up to `p (n - 1)` hold before the first that does not. -/
def run (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p 0 then run (fun k => p (k + 1)) n + 1 else 0

theorem run_le (p : Nat → Bool) (n : Nat) : run p n ≤ n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [run]; split; exact Nat.succ_le_succ (ih _); exact Nat.zero_le _

theorem run_holds {p : Nat → Bool} {n k : Nat} (h : k < run p n) : p k = true := by
  induction n generalizing p k with
  | zero => simp only [run] at h; omega
  | succ n ih =>
    simp only [run] at h; split at h
    · cases k with
      | zero => assumption
      | succ k => exact ih (p := fun k => p (k + 1)) (by omega)
    · omega

theorem run_congr {p q : Nat → Bool} {n : Nat} (h : ∀ k < n, p k = q k) : run p n = run q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => simp only [run, h 0 (by omega), ih fun k hk => h (k + 1) (by omega)]

/-- `b` set bits for each `p k` that holds and `b` clear ones for each that does not. -/
def bits (b : Nat) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if p 0 then 2 ^ b - 1 else 0) + 2 ^ b * bits b (fun k => p (k + 1)) n

/-- The carry from adding one stops at the first group that is clear. -/
theorem bits_succ (b : Nat) (p : Nat → Bool) (n : Nat) :
    bits b p n + 1 = 2 ^ (b * n) ∧ run p n = n ∨ ∃ c, bits b p n + 1 = 2 ^ (b * run p n) * (1 + 2 ^ b * c) ∧ run p n < n := by
  have hb := Nat.two_pow_pos b
  induction n generalizing p with
  | zero => exact .inl ⟨by simp [bits], rfl⟩
  | succ n ih =>
    simp only [bits, run]
    split
    · have e : ∀ m, 2 ^ b - 1 + 2 ^ b * m + 1 = 2 ^ b * (m + 1) := fun m => by rw [Nat.mul_add]; omega
      rw [e]
      rcases ih fun k => p (k + 1) with ⟨h1, h2⟩ | ⟨c, h1, h2⟩
      · exact .inl ⟨by rw [h1, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm], by omega⟩
      · exact .inr ⟨c, by rw [h1, ← Nat.mul_assoc, ← Nat.pow_add, show b * (run (fun k => p (k + 1)) n + 1) = b + b * run (fun k => p (k + 1)) n by rw [Nat.mul_add]; omega], by omega⟩
    · exact .inr ⟨_, by rw [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_comm], by omega⟩

theorem lowestBit_eq {w : Nat} {v : BitVec w} {k : Nat} (hk : k < w) (h : v.getLsbD k = true) (low : ∀ j < k, v.getLsbD j = false) : lowestBit v = k := by
  have : (List.range w).find? (fun j => v.getLsbD j) = some k := by
    rw [List.find?_range_eq_some]
    exact ⟨h, List.mem_range.mpr hk, fun j hj => by simp [low j hj]⟩
  simp only [lowestBit, this, Option.getD_some]

theorem lowestBit_zero {w : Nat} : lowestBit (0 : BitVec w) = w := by
  have : (List.range w).find? (fun j => (0 : BitVec w).getLsbD j) = none := by
    rw [List.find?_eq_none]; intro j _; simp
  simp only [lowestBit, this, Option.getD_none]

/-- So the lowest set bit tells how long the run is, also when nothing stops it. -/
theorem lowestBit_bits {w b : Nat} (hb : 0 < b) {p : Nat → Bool} {n : Nat} (hw : b * n ≤ w) (hn : b * n < w ∨ b * n = w) :
    lowestBit (BitVec.ofNat w (bits b p n + 1)) = b * run p n := by
  have key : ∀ k c, k < w → lowestBit (BitVec.ofNat w (2 ^ k * (1 + 2 ^ b * c))) = k := by
    intro k c hk
    have odd : (1 + 2 ^ b * c) % 2 = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]; omega
    refine lowestBit_eq hk ?_ fun j hj => ?_
    · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul]
      simp [hk, Nat.testBit_zero, odd]
    · rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ j by omega]
  rcases bits_succ b p n with ⟨h1, h2⟩ | ⟨c, h1, h2⟩
  · rw [h1, h2]
    rcases hn with hn | hn
    · have := key (b * n) 0 hn; simpa using this
    · rw [hn]
      have : BitVec.ofNat w (2 ^ w) = 0 := by apply BitVec.eq_of_toNat_eq; simp
      rw [this, lowestBit_zero]
  · rw [h1]
    exact key _ c (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2 hb) hw)

/-! ### What the vector instructions compute -/

theorem low32_ofNat (x : BitVec 32) : (Vec.ofNat x.toNat).low32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [Vec.low32, Vec.nat, Vec.ofNat, BitVec.toNat_ofNat, Fin.ofNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem low64_ofNat (x : BitVec 64) : (Vec.ofNat x.toNat).low64 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [Vec.low64, Vec.nat, Vec.ofNat, BitVec.toNat_ofNat, Fin.ofNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- The three comparisons that find ordinary characters. Vectors compare signed bytes, so 0x80 and up count as small. -/
theorem plainByte_eq : ∀ b : Byte, plainByte b = (((0x1F : Byte).slt b && !(b == 0x22)) && !(b == 0x5C)) := by decide

theorem mask_and_not (p q : Bool) : ((if p then 0xFF else 0 : Byte) &&& ~~~(if q then 0xFF else 0)) = if (p && !q) then 0xFF else 0 := by
  cases p <;> cases q <;> decide

/-- One bit for each lane, as x86 and WebAssembly give. -/
theorem topBits_mask (p : Nat → Bool) (n : Nat) (hn : n ≤ 16) : (Vec.mask fun j => p j.val).topBits n = bits 1 p n := by
  have key : ∀ n (p : Nat → Bool), bits 1 p (n + 1) = bits 1 p n + 2 ^ n * (p n).toNat := by
    intro n
    induction n with
    | zero => intro p; simp only [bits]; cases p 0 <;> rfl
    | succ n ih => intro p; rw [bits, ih, bits]; simp only [Nat.pow_succ]; have : ∀ a b : Nat, 2 ^ 1 * (2 ^ n * a) = 2 ^ n * 2 * a := fun a _ => by rw [Nat.pow_one, ← Nat.mul_assoc, Nat.mul_comm 2]
                   rw [Nat.mul_add, this _ 0]; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [key, Vec.topBits, ih (by omega)]
    have : (Fin.ofNat 16 n).val = n := by simp [Fin.ofNat]; omega
    simp only [Vec.mask, this]
    cases p n <;> rfl

/-- Four bits for each lane: what is left of a mask when every pair of lanes is squeezed into one. -/
theorem squeeze_nat (p : Nat → Bool) (q : Vec) (hq : ∀ j : Fin 16, q j = if p j.val then 0xFF else 0) :
    Vec.nat (fun j => if j.val < 8 then ((q (.ofNat 16 (2 * j.val + 1)) ++ q (.ofNat 16 (2 * j.val))) >>> 4).setWidth 8 else 0) 8 = bits 4 p 16 := by
  have pair : ∀ a b : Bool, (((((if a then 0xFF else 0 : Byte) ++ (if b then 0xFF else 0 : Byte)) >>> 4).setWidth 8 : Byte)).toNat = (if b then 2 ^ 4 - 1 else 0) + 16 * (if a then 2 ^ 4 - 1 else 0) := by decide
  obtain ⟨a, ha⟩ : ∃ a : Nat → Nat, ∀ k, (if p k then 2 ^ 4 - 1 else 0) = a k := ⟨fun k => if p k then 2 ^ 4 - 1 else 0, fun _ => rfl⟩
  have lane : ∀ j < 8, ((fun j : Fin 16 => if j.val < 8 then ((q (.ofNat 16 (2 * j.val + 1)) ++ q (.ofNat 16 (2 * j.val))) >>> 4).setWidth 8 else (0 : Byte)) (.ofNat 16 j)).toNat = a (2 * j) + 16 * a (2 * j + 1) := by
    intro j hj
    have e : ∀ k < 16, (Fin.ofNat 16 k).val = k := fun k hk => Nat.mod_eq_of_lt hk
    simp only [e j (by omega), hj, ite_true, hq, e (2 * j) (by omega), e (2 * j + 1) (by omega), pair, ha]
  generalize (fun j : Fin 16 => if j.val < 8 then ((q (.ofNat 16 (2 * j.val + 1)) ++ q (.ofNat 16 (2 * j.val))) >>> 4).setWidth 8 else (0 : Byte)) = r at lane ⊢
  have l0 := lane 0 (by decide); have l1 := lane 1 (by decide); have l2 := lane 2 (by decide); have l3 := lane 3 (by decide)
  have l4 := lane 4 (by decide); have l5 := lane 5 (by decide); have l6 := lane 6 (by decide); have l7 := lane 7 (by decide)
  simp only [Vec.nat, l0, l1, l2, l3, l4, l5, l6, l7, bits, ha, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  omega

theorem bits_lt (b : Nat) (p : Nat → Bool) (n : Nat) : bits b p n < 2 ^ (b * n) := by
  induction n generalizing p with
  | zero => simp [bits]
  | succ n ih =>
    have hb := Nat.two_pow_pos b
    have e : 2 ^ (b * (n + 1)) = 2 ^ b * 2 ^ (b * n) := by rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    have := Nat.mul_le_mul_left (2 ^ b) (Nat.succ_le_of_lt (ih fun k => p (k + 1)))
    rw [Nat.mul_succ] at this
    simp only [bits, e]
    split <;> omega

/-- The same with one bit for each lane, when there is room for the carry. -/
theorem lowestBit_mask {p : Nat → Bool} {q : Vec} (hq : ∀ j : Fin 16, q j = if p j.val then 0xFF else 0) :
    BitVec.ofNat 32 (q.topBits 16) + .ofNat 32 1 ≠ 0 ∧ lowestBit (BitVec.ofNat 32 (q.topBits 16) + .ofNat 32 1) = run p 16 := by
  have e : q = Vec.mask fun j => p j.val := funext hq
  rw [e, topBits_mask p 16 (by decide), ← BitVec.ofNat_add]
  have := bits_lt 1 p 16
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, show (0 : BitVec 32).toNat = 0 from rfl] at this
    omega
  · rw [lowestBit_bits (w := 32) (b := 1) (n := 16) (by decide) (by decide) (.inl (by decide)), Nat.one_mul]

end VJson
