import VJson.Contract
import VJson.Core.StrictProof
import VJson.Lower

/-! How a target's flat memory represents the portable program's three
    memories, and what each kind of access does to that picture. -/

namespace VJson

variable {w : Nat} {L : Layout w} {m₀ m : Mem w} {src tab : List Byte} {out : Nat → Byte}

/-- `m` holds the input, the table and the output, and differs from `m₀` only where writing is allowed. -/
structure MemRel (L : Layout w) (m₀ : Mem w) (src tab : List Byte) (size : Nat) (out : Nat → Byte) (m : Mem w) : Prop where
  valid : L.Valid
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  out_size : L.out.size = size
  src : m.Holds L.src.base src
  tab : m.Holds L.tab.base tab
  out : ∀ i < size, m (L.out.base + .ofNat w i) = out i
  same : L.Unchanged m₀ m

theorem addr_toNat {r : Region w} (h : r.base.toNat + r.size ≤ 2 ^ w) {i : Nat} (hi : i < r.size) :
    (r.base + BitVec.ofNat w i).toNat = r.base.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ w by omega), Nat.mod_eq_of_lt (by omega)]

theorem near {x a : BitVec w} (ha : a.toNat + 4 ≤ 2 ^ w) :
    ((x - a).toNat < 4 ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 4) ∧ (a.toNat ≤ x.toNat → (x - a).toNat = x.toNat - a.toNat) := by
  have hx := x.isLt
  rw [BitVec.toNat_sub]
  by_cases h : a.toNat ≤ x.toNat
  · have : 2 ^ w - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ w := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, fun _ => rfl⟩
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, fun h' => absurd h' h⟩

theorem getD_of_lt {l : List Byte} {i : Nat} (h : i < l.length) : l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

namespace MemRel
variable {size : Nat}

theorem load_src (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i < src.length) :
    m (L.src.base + .ofNat w i) = src.getD i 0 ∧ L.CanRead (L.src.base + .ofNat w i).toNat 1 := by
  refine ⟨h.src i _ (getD_of_lt hi), fun _ => Nat.one_dvd _, .inl ?_⟩
  rw [addr_toNat h.valid.src_fits (by rw [h.src_size]; exact hi)]
  have := h.src_size
  constructor <;> omega

/-- Sixteen bytes at once, starting anywhere. -/
theorem load_vector (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i + 16 ≤ src.length) :
    (∀ k < 16, m (L.src.base + .ofNat w i + .ofNat w k) = src.getD (i + k) 0) ∧ L.Readable (L.src.base + .ofNat w i).toNat 16 := by
  refine ⟨fun k hk => ?_, .inl ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.src _ _ (getD_of_lt (by omega))
  · have := h.src_size
    rw [addr_toNat h.valid.src_fits (by omega)]
    constructor <;> omega

theorem load_tab (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i < tab.length) :
    m (L.tab.base + .ofNat w i) = tab.getD i 0 ∧ L.CanRead (L.tab.base + .ofNat w i).toNat 1 := by
  refine ⟨h.tab i _ (getD_of_lt hi), fun _ => Nat.one_dvd _, .inr (.inr (.inl ?_))⟩
  rw [addr_toNat h.valid.tab_fits (by rw [h.tab_size]; exact hi)]
  have := h.tab_size
  constructor <;> omega

theorem out_addr (h : MemRel L m₀ src tab size out m) {i k : Nat} (hk : 0 < k) (hi : i + k ≤ size) :
    (L.out.base + BitVec.ofNat w i).toNat = L.out.base.toNat + i ∧ L.out.Has (L.out.base + .ofNat w i).toNat k := by
  have hs := h.out_size
  have := addr_toNat h.valid.out_fits (show i < L.out.size by omega)
  refine ⟨this, ?_⟩
  rw [this]; constructor <;> omega

theorem out_aligned (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i + 4 ≤ size) (h4 : 4 ∣ i) :
    L.aligned = true → 4 ∣ (L.out.base + BitVec.ofNat w i).toNat := by
  intro ha
  rw [(h.out_addr (k := 4) (by decide) hi).1]
  exact Nat.dvd_add (h.valid.starts_aligned ha).1 h4

theorem load_out (h : MemRel L m₀ src tab size out m) (hread : L.readOut = true) {i : Nat} (hi : i + 4 ≤ size) (h4 : 4 ∣ i) :
    m.load32 (L.out.base + .ofNat w i) = rd32 out i ∧ L.CanRead (L.out.base + .ofNat w i).toNat 4 := by
  refine ⟨?_, h.out_aligned hi h4, .inr (.inl ⟨hread, (h.out_addr (by decide) hi).2⟩)⟩
  simp only [Mem.load32, rd32, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h.out _ (by omega), h.out _ (by omega), h.out _ (by omega), h.out _ (by omega)]

/-- A write inside the output region cannot touch anything else. -/
private theorem write (h : MemRel L m₀ src tab size out m) {m' : Mem w} {out' : Nat → Byte} {a k : Nat}
    (hr : L.out.Has a k ∨ L.frame.Has a k)
    (hother : ∀ x : BitVec w, ¬ (a ≤ x.toNat ∧ x.toNat < a + k) → m' x = m x)
    (hout : ∀ i < size, m' (L.out.base + .ofNat w i) = out' i) : MemRel L m₀ src tab size out' m' := by
  have v := h.valid
  have inside : ∀ x : BitVec w, a ≤ x.toNat ∧ x.toNat < a + k → L.out.Has x.toNat 1 ∨ L.frame.Has x.toNat 1 := by
    intro x hx
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  refine ⟨v, h.src_size, h.tab_size, h.out_size, ?_, ?_, hout, ?_⟩
  · intro i b hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [hother _ fun hx => ?_]
    · exact h.src i b hi
    · have hsrc : L.src.Has (L.src.base + BitVec.ofNat w i).toNat 1 := by
        have := h.src_size
        rw [addr_toNat v.src_fits (by omega)]; constructor <;> omega
      rcases inside _ hx with hx | hx
      · exact v.out_src _ hx hsrc
      · exact v.frame_src _ hx hsrc
  · intro i b hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [hother _ fun hx => ?_]
    · exact h.tab i b hi
    · have htab : L.tab.Has (L.tab.base + BitVec.ofNat w i).toNat 1 := by
        have := h.tab_size
        rw [addr_toNat v.tab_fits (by omega)]; constructor <;> omega
      rcases inside _ hx with hx | hx
      · exact v.out_tab _ hx htab
      · exact v.frame_tab _ hx htab
  · intro x hx
    rw [hother x fun hx' => hx ⟨fun _ => Nat.one_dvd _, inside x hx'⟩]
    exact h.same x hx

theorem store32_out (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i + 4 ≤ size) (h4 : 4 ∣ i) (v : BitVec 32) :
    MemRel L m₀ src tab size (wr32 out i v) (m.store32 (L.out.base + .ofNat w i) v) ∧
      L.CanWrite (L.out.base + .ofNat w i).toNat 4 := by
  obtain ⟨e, hr⟩ := h.out_addr (by decide) hi
  have hf := h.valid.out_fits
  have hs := h.out_size
  have hn : (L.out.base + BitVec.ofNat w i).toNat + 4 ≤ 2 ^ w := by omega
  refine ⟨h.write (.inl hr) (fun x hx => ?_) (fun j hj => ?_), h.out_aligned hi h4, .inl hr⟩
  · simp only [Mem.store32]; rw [ite_eq_right]; rw [(near hn).1]; exact hx
  · have ej := addr_toNat hf (show j < L.out.size by omega)
    obtain ⟨n1, n2⟩ := near (x := L.out.base + BitVec.ofNat w j) hn
    simp only [Mem.store32, wr32]
    by_cases hj' : i ≤ j ∧ j < i + 4
    · rw [ite_eq_left (n1.mpr (by omega)), n2 (by omega), ej, e]
      obtain rfl | rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by omega
      · simp
      · rw [ite_eq_right (by omega), ite_eq_left rfl]; congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; congr 1; omega
    · rw [ite_eq_right (by rw [n1]; omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact h.out j hj

theorem store8_out (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i < size) (v : BitVec 32) :
    MemRel L m₀ src tab size (wr8 out i v) (m.store8 (L.out.base + .ofNat w i) (v.setWidth 8)) ∧
      L.CanWrite (L.out.base + .ofNat w i).toNat 1 := by
  obtain ⟨e, hr⟩ := h.out_addr (k := 1) (by decide) hi
  have hf := h.valid.out_fits
  have hs := h.out_size
  refine ⟨h.write (.inl hr) (fun x hx => ?_) (fun j hj => ?_), fun _ => Nat.one_dvd _, .inl hr⟩
  · simp only [Mem.store8]; rw [ite_eq_right]; rintro rfl; exact hx (by omega)
  · have ej := addr_toNat hf (show j < L.out.size by omega)
    simp only [Mem.store8, wr8]
    by_cases hj' : j = i
    · subst hj'; simp
    · rw [ite_eq_right hj', ite_eq_right]
      · exact h.out j hj
      · intro he; have := congrArg BitVec.toNat he; omega

/-- A write to scratch stack space leaves the picture alone. -/
theorem store32_frame (h : MemRel L m₀ src tab size out m) {a : BitVec w} (ha : L.frame.Has a.toNat 4)
    (hal : L.aligned = true → 4 ∣ a.toNat) (v : BitVec 32) :
    MemRel L m₀ src tab size out (m.store32 a v) ∧ L.CanWrite a.toNat 4 := by
  have hf := h.valid.frame_fits
  have hs := h.out_size
  have hn : a.toNat + 4 ≤ 2 ^ w := by have := ha.2; omega
  have other : ∀ x : BitVec w, ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 4) → m.store32 a v x = m x := by
    intro x hx; simp only [Mem.store32]; rw [ite_eq_right]; rw [(near hn).1]; exact hx
  refine ⟨h.write (.inr ha) other (fun j hj => ?_), hal, .inr ha⟩
  rw [other _ fun hx => ?_]
  · exact h.out j hj
  · have ej := addr_toNat h.valid.out_fits (show j < L.out.size by omega)
    refine h.valid.out_frame (L.out.base + BitVec.ofNat w j).toNat ?_ ?_
    · rw [ej]; constructor <;> omega
    · have := ha.1; have := ha.2; constructor <;> omega

/-! ### From the portable results to the contract -/

/-- A 32-bit load from output memory, whether or not the program itself may do one. -/
theorem word (h : MemRel L m₀ src tab size out m) {i : Nat} (hi : i + 4 ≤ size) : m.load32 (L.out.base + .ofNat w i) = rd32 out i := by
  simp only [Mem.load32, rd32, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h.out _ (by omega), h.out _ (by omega), h.out _ (by omega), h.out _ (by omega)]

theorem tape (h : MemRel L m₀ src tab size out m) {t : List Entry} (ht : TapeAt out t) (hs : 8 * t.length ≤ size) :
    TapeIn m L.out.base t := by
  intro j e hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.word (by omega), h.word (by omega)]
  exact ht j e hj

/-- Output memory before the call. -/
def _root_.VJson.Layout.before (L : Layout w) (m₀ : Mem w) : Nat → Byte := fun i => m₀ (L.out.base + .ofNat w i)

theorem parseOK (h : MemRel L m₀ src tab size out m) {cap : Nat} (hs : size = 8 * cap) {r : BitVec 32}
    (hr : ParseResult src cap (L.before m₀) out r) : ParseOK src cap m₀ m L.out.base r := by
  rcases hr with ⟨h1, t, h2, h3, h4, h5, h6⟩ | h' | h'
  · exact .inl ⟨h1, t, h2, h3, h4, h.tape h5 (by omega), fun n a b => (h.out n (by omega)).trans (h6 n a)⟩
  · exact .inr (.inl h')
  · exact .inr (.inr h')

theorem strictOK (h : MemRel L m₀ src tab size out m) {cap : Nat} (hs : size = 8 * cap) {r : BitVec 32}
    (hr : StrictResult src cap out r) : StrictOK src cap m L.out.base r := by
  rcases hr with ⟨h1, t, h2, h3, h4, h5, h6⟩ | h' | h'
  · exact .inl ⟨h1, t, h2, h3, h4, h.tape h5 (by omega), h6⟩
  · exact .inr (.inl h')
  · exact .inr (.inr h')

theorem unescapeOK (h : MemRel L m₀ src tab size out m) (hs : size = src.length) (hn : src.length < 2 ^ 31) {r : BitVec 32}
    (hr : r = .ofNat 32 (unesc src).length ∧ (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧
      ∀ i, (unesc src).length ≤ i → out i = L.before m₀ i) :
    UnescapeOK src m₀ m L.out.base r := by
  obtain ⟨rfl, h2, h3, h4⟩ := hr
  refine ⟨unesc src, Core.toNat_ofNat (by omega), h2, fun i b hi => ?_, fun n a b => (h.out n (by omega)).trans (h4 n a),
    fun d hd => unesc_chars hd, rfl⟩
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [h.out i (by omega)]
  exact h3 i b hi

end MemRel
theorem zext_eq (v : BitVec 32) : v.setWidth w = BitVec.ofNat w v.toNat := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem shift_eq (n k : Nat) : BitVec.ofNat w n <<< k = BitVec.ofNat w (2 ^ k * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2 ^ k) n, Nat.mod_mul_mod]

theorem index_eq (v : BitVec 32) (k : Nat) : v.setWidth w <<< k = BitVec.ofNat w (2 ^ k * v.toNat) := by
  rw [zext_eq, shift_eq]

namespace Core

/-- Running a portable program never changes the input, the table or the output size. -/
theorem runs_const {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : isa.Runs ok p s n Q) :
    isa.Runs ok p s n (fun u => Q u ∧ u.src = s.src ∧ u.tab = s.tab ∧ u.size = s.size) := by
  obtain ⟨u, c, e, hc, hq⟩ := h
  have := e.preserves (fun s : State => (s.src, s.tab, s.size)) (fun i s => by cases i <;> rfl)
  simp only [Prod.mk.injEq] at this
  exact ⟨u, c, e, hc, hq, this⟩

/-- What a target has to arrange, and what it gets, for the parser and the string decoder alike. -/
structure Entry (o₀ : Nat → Byte) (src tab : List Byte) (size : Nat) (s : State) : Prop where
  input : s.src = src
  tab : s.tab = tab
  size : s.size = size
  n : s.r 1 = .ofNat 32 src.length
  out : s.out = o₀

/-- Whether an instruction leaves the output unread. -/
def noReadBack : Instr → Bool
  | .ldw .. => false
  | _ => true

/-- The instructions a target may translate, given what the layout allows. -/
def readable (L : Layout w) (i : Instr) : Bool := L.readOut || noReadBack i

theorem readable_all {L : Layout w} {p : P} (h : L.readOut = true ∨ p.all noReadBack (fun _ => true) = true) :
    p.all (readable L) (fun _ => true) = true := by
  rcases h with h | h
  · induction p <;> simp_all [Prog.all, readable]
  · induction p <;> simp_all [Prog.all, readable]

theorem all_and {f g : Instr → Bool} {p : P} (h : p.all f (fun _ => true) = true) (h' : p.all g (fun _ => true) = true) : p.all (fun i => f i && g i) (fun _ => true) = true := by
  induction p <;> simp_all [Prog.all]

/-- The same for a target without vectors. -/
theorem readable_scalar {L : Layout w} {p : P} (h : L.readOut = true ∨ p.all noReadBack (fun _ => true) = true) (hp : p.all scalar (fun _ => true) = true) :
    p.all (fun i => readable L i && scalar i) (fun _ => true) = true := all_and (readable_all h) hp

theorem parse_covered (wide : Bool) : (parse wide).covered cost 0 = true := by cases wide <;> decide
theorem strict_covered (wide : Bool) : (parseStrict wide).covered cost 0 = true := by cases wide <;> decide
theorem unescape_covered : unescape.covered cost 0 = true := by decide

theorem unescape_noReadBack : unescape.all noReadBack (fun _ => true) = true := by decide

end Core

theorem all_true {I C : Type} (p : Prog I C) : p.all (fun _ => true) (fun _ => true) = true := by
  induction p <;> simp_all [Prog.all]

end VJson
