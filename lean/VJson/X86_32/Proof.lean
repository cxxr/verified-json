import VJson.X86_32.Code
import VJson.Refine

/-! The i686 routines meet the contract. -/

namespace VJson

section
variable {w : Nat} {m : Mem w}

theorem load32_congr {m' : Mem w} {a : BitVec w} (ha : a.toNat + 4 ≤ 2 ^ w)
    (h : ∀ x : BitVec w, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → m' x = m x) : m'.load32 a = m.load32 a := by
  have e : ∀ i < 4, (a + BitVec.ofNat w i).toNat = a.toNat + i := fun i hi =>
    addr_toNat (r := ⟨a, 4⟩) ha hi
  have g : ∀ i < 4, m' (a + BitVec.ofNat w i) = m (a + BitVec.ofNat w i) := fun i hi =>
    h _ (by rw [e i hi]; omega) (by rw [e i hi]; omega)
  simp only [Mem.load32, g 3 (by omega), g 2 (by omega), g 1 (by omega), h a (Nat.le_refl _) (by omega)]

theorem load32_store32 {a : BitVec w} (ha : a.toNat + 4 ≤ 2 ^ w) (v : BitVec 32) : (m.store32 a v).load32 a = v := by
  have e : ∀ i < 4, (a + BitVec.ofNat w i - a).toNat = i := by
    intro i hi
    have := addr_toNat (r := ⟨a, 4⟩) ha hi
    simp only at this
    rw [(near ha).2 (by omega)]; omega
  have e0 : (a - a).toNat = 0 := by simp
  simp only [Mem.load32, Mem.store32, e 3 (by omega), e 2 (by omega), e 1 (by omega), e0]
  have := rd32_wr32 (fun _ => 0) 0 v
  simpa [rd32, wr32] using this

theorem load32_store32_ne {a b : BitVec w} (ha : a.toNat + 4 ≤ 2 ^ w) (hb : b.toNat + 4 ≤ 2 ^ w)
    (h : b.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ b.toNat) (v : BitVec 32) : (m.store32 a v).load32 b = m.load32 b := by
  refine load32_congr hb fun x h1 h2 => ?_
  simp only [Mem.store32]; rw [ite_eq_right]; rw [(near ha).1]; omega

theorem apart {r r' : Region w} (h : r.Disjoint r') {a b k : Nat} (hk : 0 < k) (ha : r.Has a k) (hb : r'.Has b 4) :
    b + 4 ≤ a ∨ a + k ≤ b := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact h (max a b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
end

namespace X86_32

variable {L : Layout 32} {t₀ t : State} {s : Core.State}

/-- Word `i` of the frame. -/
def State.word (t : State) (i : Nat) : BitVec 32 := t.mem.load32 (t.r 4 + .ofNat 32 (4 * i))

/-- The registers, frame and memory represent a portable state. `t₀` is the state at entry. -/
structure Rel (L : Layout 32) (t₀ : State) (s : Core.State) (t : State) : Prop where
  sp : t.r 4 = L.frame.base + .ofNat 32 4
  size : L.frame.size = 80
  regs : ∀ q r, loc q = .reg r → t.r r = s.r q
  slots : ∀ q i, loc q = .slot i → t.word i = s.r q
  out : t.word 4 = L.out.base
  src : t.r 6 = L.src.base
  tab : t.r 3 = L.tab.base
  mem : MemRel L t₀.mem s.src s.tab s.size s.out t.mem
  vars : ∀ i : Core.Var, t.word (11 + i.val) = s.v i
  saved : t.word 0 = t₀.r 3 ∧ t.word 1 = t₀.r 6 ∧ t.word 2 = t₀.r 7 ∧ t.word 3 = t₀.r 5

theorem slot_addr (hv : L.Valid) (hs : L.frame.size = 80)
    (hsp : t.r 4 = L.frame.base + .ofNat 32 4) {i : Nat} (hi : i ≤ 18) :
    (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat = L.frame.base.toNat + 4 + 4 * i ∧
      L.frame.Has (t.r 4 + .ofNat 32 (4 * i)).toNat 4 ∧ (L.aligned = true → 4 ∣ (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat) ∧
      (t.r 4).toNat ≤ (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat := by
  have hf := hv.frame_fits
  have : (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat = L.frame.base.toNat + 4 + 4 * i := by
    rw [hsp, BitVec.add_assoc, ← BitVec.ofNat_add, addr_toNat hf (by omega)]; omega
  have h4 : (t.r 4).toNat = L.frame.base.toNat + 4 := by rw [hsp, addr_toNat hf (by omega)]
  refine ⟨this, by rw [this]; constructor <;> omega, fun ha => ?_, by rw [this, h4]; omega⟩
  have := (hv.starts_aligned ha).2.2
  omega

theorem Rel.slot (h : Rel L t₀ s t) {i : Nat} (hi : i ≤ 18) :
    (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat = L.frame.base.toNat + 4 + 4 * i ∧
      L.frame.Has (t.r 4 + .ofNat 32 (4 * i)).toNat 4 ∧ (L.aligned = true → 4 ∣ (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat) ∧
      (t.r 4).toNat ≤ (t.r 4 + BitVec.ofNat 32 (4 * i)).toNat := slot_addr h.mem.valid h.size h.sp hi

theorem loc_reg : ∀ q r, loc q = .reg r → r = 0 ∨ r = 1 ∨ r = 5 := by
  intro q r h
  match q with
  | 0 | 7 | 8 => simp only [loc, Loc.reg.injEq] at h; subst h; decide
  | 1 | 2 | 3 | 4 | 5 | 6 => cases h
theorem loc_slot : ∀ q i, loc q = .slot i → 5 ≤ i ∧ i ≤ 10 := by
  intro q r h
  match q with
  | 0 | 7 | 8 => cases h
  | 1 | 2 | 3 | 4 | 5 | 6 => simp only [loc, Loc.slot.injEq] at h; omega

instance : DecidableEq Loc := fun a b => match a, b with
  | .reg r, .reg r' => if h : r = r' then isTrue (by rw [h]) else isFalse (by simpa using h)
  | .slot i, .slot j => if h : i = j then isTrue (by rw [h]) else isFalse (by simpa using h)
  | .reg _, .slot _ | .slot _, .reg _ => isFalse (by simp)
theorem loc_inj : ∀ a b : Core.Reg, loc a = loc b → a = b := by decide

def Scratch (x : Reg) : Prop := x = 2 ∨ x = 7

theorem Scratch.ne {x : Reg} (h : Scratch x) : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 := by
  rcases h with rfl | rfl <;> decide

theorem Rel.scratch (h : Rel L t₀ s t) {x : Reg} (hx : Scratch x) (v : BitVec 32) : Rel L t₀ s (t.set x v) := by
  obtain ⟨n0, n1, n3, n4, n5, n6⟩ := hx.ne
  have w : ∀ i, (t.set x v).word i = t.word i := by
    intro i; simp only [State.word, State.set, Ne.symm n4, ite_false]
  refine ⟨?_, h.size, fun q r hq => ?_, fun q i hq => ?_, ?_, ?_, ?_, h.mem, fun i => (w _).trans (h.vars i), ?_⟩
  · simp only [State.set, Ne.symm n4, ite_false]; exact h.sp
  · have hr := loc_reg q r hq
    have : r ≠ x := by rintro rfl; rcases hr with rfl | rfl | rfl <;> contradiction
    simp only [State.set, this, ite_false]; exact h.regs q r hq
  · rw [w]; exact h.slots q i hq
  · rw [w]; exact h.out
  · simp only [State.set, Ne.symm n6, ite_false]; exact h.src
  · simp only [State.set, Ne.symm n3, ite_false]; exact h.tab
  · simp only [w]; exact h.saved

/-- Reading a portable register, wherever it lives. -/
theorem Rel.fetch (h : Rel L t₀ s t) (x : Reg) (q : Core.Reg) :
    ok L (fetch x q) t ∧ step (fetch x q) t = t.set x (s.r q) := by
  unfold X86_32.fetch
  cases hq : loc q with
  | reg r => exact ⟨trivial, by simp only [step, h.regs q r hq]⟩
  | slot i =>
    obtain ⟨_, hi⟩ := loc_slot q i hq
    replace hi : i ≤ 18 := by omega
    have hs := h.slots q i hq
    unfold State.word at hs
    exact ⟨⟨⟨(h.slot hi).2.2.1, .inr (.inr (.inr (.inr (h.slot hi).2.1)))⟩, fun _ => (h.slot hi).2.2.2⟩, by simp only [step, hs]⟩

/-- Writing a frame slot changes only that slot. -/
theorem Rel.word_store (h : Rel L t₀ s t) {i j : Nat} (hi : i ≤ 18) (hj : j ≤ 18) (v : BitVec 32) :
    ({ t with mem := t.mem.store32 (t.r 4 + .ofNat 32 (4 * i)) v } : State).word j = if j = i then v else t.word j := by
  obtain ⟨ei, _⟩ := h.slot hi
  obtain ⟨ej, _⟩ := h.slot hj
  have hf := h.mem.valid.frame_fits
  have hs := h.size
  simp only [State.word]
  split
  · subst j; exact load32_store32 (by omega) v
  · exact load32_store32_ne (by omega) (by omega) (by omega) v

/-- Writing a portable register, wherever it lives. -/
theorem Rel.put (h : Rel L t₀ s t) {x : Reg} {q : Core.Reg} {v : BitVec 32} (hv : t.r x = v) :
    ok L (put q x) t ∧ Rel L t₀ (s.set q v) (step (put q x) t) := by
  unfold X86_32.put
  cases hq : loc q with
  | reg r =>
    refine ⟨trivial, ?_⟩
    have hr := loc_reg q r hq
    have n3 : r ≠ 3 := by rintro rfl; revert hr; decide
    have n4 : r ≠ 4 := by rintro rfl; revert hr; decide
    have n6 : r ≠ 6 := by rintro rfl; revert hr; decide
    have w : ∀ i, (t.set r (t.r x)).word i = t.word i := by
      intro i; simp only [State.word, State.set, Ne.symm n4, ite_false]
    simp only [step]
    refine ⟨?_, h.size, fun q' r' hq' => ?_, fun q' i hq' => ?_, ?_, ?_, ?_, h.mem, fun i => (w _).trans (h.vars i), ?_⟩
    · simp only [State.set, Ne.symm n4, ite_false]; exact h.sp
    · simp only [State.set, Core.State.set]
      by_cases e : r' = r
      · subst e
        have := loc_inj q' q (hq'.trans hq.symm); subst this
        simp only [ite_true]; exact hv
      · have : q' ≠ q := by rintro rfl; rw [hq] at hq'; cases hq'; exact e rfl
        simp only [e, this, ite_false]; exact h.regs q' r' hq'
    · have : q' ≠ q := by rintro rfl; rw [hq] at hq'; cases hq'
      rw [w]; simp only [Core.State.set, this, ite_false]; exact h.slots q' i hq'
    · rw [w]; exact h.out
    · simp only [State.set, Ne.symm n6, ite_false]; exact h.src
    · simp only [State.set, Ne.symm n3, ite_false]; exact h.tab
    · simp only [w]; exact h.saved
  | slot i =>
    obtain ⟨lo, hi'⟩ := loc_slot q i hq
    have hi : i ≤ 18 := by omega
    obtain ⟨hm, hw⟩ := h.mem.store32_frame (h.slot hi).2.1 (h.slot hi).2.2.1 (t.r x)
    refine ⟨⟨hw, fun _ => (h.slot hi).2.2.2⟩, ?_⟩
    simp only [step]
    have w := fun j hj => h.word_store hi (j := j) hj (t.r x)
    refine ⟨h.sp, h.size, fun q' r' hq' => ?_, fun q' j hq' => ?_, ?_, h.src, h.tab, hm,
      fun j => by rw [w _ (by omega), ite_eq_right (by omega)]; exact h.vars j, ?_⟩
    · have : q' ≠ q := by rintro rfl; rw [hq] at hq'; cases hq'
      simp only [Core.State.set, this, ite_false]; exact h.regs q' r' hq'
    · rw [w j (by have := (loc_slot q' j hq').2; omega)]
      by_cases e : j = i
      · subst e
        have := loc_inj q' q (hq'.trans hq.symm); subst this
        simp only [Core.State.set, ite_true]; exact hv
      · have : q' ≠ q := by rintro rfl; rw [hq] at hq'; cases hq'; exact e rfl
        simp only [Core.State.set, e, this, ite_false]; exact h.slots q' j hq'
    · rw [w 4 (by omega), ite_eq_right (by omega)]; exact h.out
    · rw [w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h.saved

/-- A write to the output leaves the frame alone. -/
theorem Rel.output (h : Rel L t₀ s t) {m : Mem 32} {o : Nat → Byte} {a k : Nat} (hk : 0 < k) (ha : L.out.Has a k)
    (hm : MemRel L t₀.mem s.src s.tab s.size o m)
    (hother : ∀ x : BitVec 32, ¬ (a ≤ x.toNat ∧ x.toNat < a + k) → m x = t.mem x) :
    Rel L t₀ { s with out := o } { t with mem := m } := by
  have hf := h.mem.valid.frame_fits
  have hs := h.size
  have w : ∀ i ≤ 18, ({ t with mem := m } : State).word i = t.word i := by
    intro i hi
    obtain ⟨e, hr, _⟩ := h.slot hi
    have := apart h.mem.valid.out_frame hk ha hr
    show m.load32 (t.r 4 + .ofNat 32 (4 * i)) = t.mem.load32 (t.r 4 + .ofNat 32 (4 * i))
    exact load32_congr (by omega) fun x h1 h2 => hother x (by omega)
  refine ⟨h.sp, h.size, h.regs, fun q i hq => (w i (by have := (loc_slot q i hq).2; omega)).trans (h.slots q i hq), (w 4 (by omega)).trans h.out,
    h.src, h.tab, hm, fun i => (w _ (by omega)).trans (h.vars i), ?_⟩
  rw [w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega)]; exact h.saved

/-- The rule about stack writes says nothing about the output, which is elsewhere. -/
theorem output_not_frame (hv : L.Valid) {a k : Nat} (hk : 0 < k) (ha : L.out.Has a k) {P : Prop} : L.frame.Has a k → P := by
  intro hf
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hf
  exact absurd (⟨h3, by omega⟩ : L.frame.Has a 1) (hv.out_frame a ⟨h1, by omega⟩)

theorem input_not_frame {r : Region 32} (hr : r.base.toNat + r.size ≤ 2 ^ 32) (hd : L.frame.Disjoint r) {v : BitVec 32} (hv : v.toNat < r.size) {P : Prop} :
    L.frame.Has (r.base + v).toNat 1 → P := by
  intro hf
  have e := addr_toNat hr hv
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
  exact absurd (⟨by omega, by omega⟩ : r.Has (r.base + v).toNat 1) (hd _ hf)

theorem set_get (t : State) (x y : Reg) (v : BitVec 32) : (t.set x v).r y = if y = x then v else t.r y := rfl

/-- Every arithmetic instruction is: fetch, compute in edx, put back. -/
theorem Rel.unary (h : Rel L t₀ s t) {i : Instr} (d : Core.Reg) (f : BitVec 32 → BitVec 32) (hi : ∀ u, ok L i u)
    (hs : ∀ u, step i u = u.set 2 (f (u.r 2))) :
    Isa.Block (M := isa) (ok L) [X86_32.fetch 2 d, i, X86_32.put d 2] t (Rel L t₀ (s.set d (f (s.r d)))) := by
  obtain ⟨o1, e1⟩ := h.fetch 2 d
  refine ⟨o1, ?_⟩
  simp only [e1]
  refine ⟨hi _, ?_⟩
  simp only [hs, set_get, ite_true]
  exact ((h.scratch (.inl rfl) _).scratch (.inl rfl) _).put (by simp only [set_get, ite_true])

theorem Rel.binary (h : Rel L t₀ s t) {i : Instr} (d a : Core.Reg) (f : BitVec 32 → BitVec 32 → BitVec 32)
    (hi : ∀ u, ok L i u) (hs : ∀ u, step i u = u.set 2 (f (u.r 2) (u.r 7))) :
    Isa.Block (M := isa) (ok L) [X86_32.fetch 2 d, X86_32.fetch 7 a, i, X86_32.put d 2] t (Rel L t₀ (s.set d (f (s.r d) (s.r a)))) := by
  obtain ⟨o1, e1⟩ := h.fetch 2 d
  have h1 := h.scratch (x := 2) (.inl rfl) (s.r d)
  obtain ⟨o2, e2⟩ := h1.fetch 7 a
  refine ⟨o1, ?_⟩
  simp only [e1]
  refine ⟨o2, ?_⟩
  simp only [e2]
  refine ⟨hi _, ?_⟩
  simp +decide only [hs, set_get, ite_true, ite_false]
  exact ((h1.scratch (.inr rfl) _).scratch (.inl rfl) _).put (by simp only [set_get, ite_true])

theorem self_eq (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat := by simp
theorem shift_index (v : BitVec 32) (k : Nat) : v <<< k = BitVec.ofNat 32 (2 ^ k * v.toNat) := by
  rw [self_eq v, shift_eq, ← self_eq]

/-- Load the output address. -/
theorem Rel.base (h : Rel L t₀ s t) : ok L (.load 7 4 16) t ∧ step (.load 7 4 16) t = t.set 7 L.out.base := by
  have := h.out
  unfold State.word at this
  exact ⟨⟨⟨(h.slot (i := 4) (by omega)).2.2.1, .inr (.inr (.inr (.inr (h.slot (i := 4) (by omega)).2.1)))⟩, fun _ => (h.slot (i := 4) (by omega)).2.2.2⟩, by simp only [step]; rw [this]⟩

theorem sound (L : Layout 32) (t₀ : State) :
    lower.Sound Core.ok (ok L) (Rel L t₀) (fun i => Core.readable L i && Core.scalar i) (fun _ => true) 5 Core.cost := by
  refine ⟨fun i s t hread hi h => ?_, fun c s t _ h => ?_, fun i => by cases i <;> simp [lower, Core.cost], fun c => by cases c <;> simp [lower]⟩
  · cases i with
    | li d imm =>
      exact ⟨trivial, (h.scratch (x := 2) (.inl rfl) _).put (by simp only [set_get, ite_true])⟩
    | mov d a =>
      obtain ⟨o1, e1⟩ := h.fetch 2 a
      refine ⟨o1, ?_⟩
      simp only [e1]
      exact (h.scratch (.inl rfl) _).put (by simp only [set_get, ite_true])
    | addi d imm => exact h.unary (i := .addi 2 imm) d (· + .ofNat 32 imm) (fun _ h => absurd h (by decide)) (fun _ => rfl)
    | subi d imm => exact h.unary (i := .subi 2 imm) d (· - .ofNat 32 imm) (fun _ h => absurd h (by decide)) (fun _ => rfl)
    | shl d k => exact h.unary (i := .shl 2 k) d (· <<< k) (fun _ => trivial) (fun _ => rfl)
    | shr d k => exact h.unary (i := .shr 2 k) d (· >>> k) (fun _ => trivial) (fun _ => rfl)
    | low d k => exact h.unary (i := .low 2 k) d (· &&& .ofNat 32 (2 ^ k - 1)) (fun _ => trivial) (fun _ => rfl)
    | add d a => exact h.binary (i := .add 2 7) d a (· + ·) (fun _ => trivial) (fun _ => rfl)
    | sub d a => exact h.binary (i := .sub 2 7) d a (· - ·) (fun _ => trivial) (fun _ => rfl)
    | ldsrc d i =>
      obtain ⟨e, hr⟩ := h.mem.load_src hi
      obtain ⟨o1, e1⟩ := h.fetch 7 i
      have h1 := h.scratch (x := 7) (.inr rfl) (s.r i)
      rw [← self_eq] at e hr
      refine ⟨o1, ?_⟩
      simp only [e1]
      simp +decide only [Isa.Block, ok, step, set_get, ite_true, ite_false, h.src]
      refine ⟨⟨hr, input_not_frame h.mem.valid.src_fits h.mem.valid.frame_src (by rw [h.mem.src_size]; exact hi)⟩, ?_⟩
      have : (t.set 7 (s.r i)).mem (L.src.base + s.r i) = s.src.getD (s.r i).toNat 0 := e
      rw [this]
      exact (h1.scratch (.inl rfl) _).put (by simp only [set_get, ite_true])
    | ldtab d i =>
      obtain ⟨e, hr⟩ := h.mem.load_tab hi
      obtain ⟨o1, e1⟩ := h.fetch 7 i
      have h1 := h.scratch (x := 7) (.inr rfl) (s.r i)
      rw [← self_eq] at e hr
      refine ⟨o1, ?_⟩
      simp only [e1]
      simp +decide only [Isa.Block, ok, step, set_get, ite_true, ite_false, h.tab]
      refine ⟨⟨hr, input_not_frame h.mem.valid.tab_fits h.mem.valid.frame_tab (by rw [h.mem.tab_size]; exact hi)⟩, ?_⟩
      have : (t.set 7 (s.r i)).mem (L.tab.base + s.r i) = s.tab.getD (s.r i).toNat 0 := e
      rw [this]
      exact (h1.scratch (.inl rfl) _).put (by simp only [set_get, ite_true])
    | ldw d k f =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.load_out (by simpa [Core.readable, Core.noReadBack, Core.scalar] using hread) (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega)
      obtain ⟨o1, e1⟩ := h.fetch 2 k
      have h1 := h.scratch (x := 2) (.inl rfl) (s.r k)
      obtain ⟨o2, e2⟩ := h1.base
      have h2 := h1.scratch (x := 7) (.inr rfl) L.out.base
      have h3 := h2.scratch (x := 7) (.inr rfl) (L.out.base + s.r k <<< 3)
      refine ⟨o1, ?_⟩
      simp only [e1]
      refine ⟨o2, ?_⟩
      simp only [e2]
      have ha : L.out.base + s.r k <<< 3 + BitVec.ofNat 32 (4 * f.val) = L.out.base + .ofNat 32 (8 * (s.r k).toNat + 4 * f.val) := by
        rw [shift_index, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp +decide only [Isa.Block, ok, step, set_get, ite_true, ite_false, ha]
      refine ⟨trivial, ⟨hr, output_not_frame h.mem.valid (by decide) (h.mem.out_addr (by decide) (by simp only [Core.ok] at hi; omega)).2⟩, ?_⟩
      have : (((t.set 2 (s.r k)).set 7 L.out.base).set 7 (L.out.base + s.r k <<< 3)).mem.load32
          (L.out.base + .ofNat 32 (8 * (s.r k).toNat + 4 * f.val)) = rd32 s.out (8 * (s.r k).toNat + 4 * f.val) := e
      rw [this]
      exact (h3.scratch (.inl rfl) _).put (by simp only [set_get, ite_true])
    | stw k f v =>
      have hf := f.isLt
      have hbound : 8 * (s.r k).toNat + 4 * f.val + 4 ≤ s.size := by simp only [Core.ok] at hi; omega
      obtain ⟨e, hr⟩ := h.mem.store32_out hbound (by omega) (s.r v)
      obtain ⟨o1, e1⟩ := h.fetch 2 k
      have h1 := h.scratch (x := 2) (.inl rfl) (s.r k)
      obtain ⟨o2, e2⟩ := h1.base
      have h3 := (h1.scratch (x := 7) (.inr rfl) L.out.base).scratch (x := 7) (.inr rfl) (L.out.base + s.r k <<< 3)
      obtain ⟨o3, e3⟩ := h3.fetch 2 v
      have h4 := h3.scratch (x := 2) (.inl rfl) (s.r v)
      refine ⟨o1, ?_⟩
      simp only [e1]
      refine ⟨o2, ?_⟩
      simp only [e2]
      refine ⟨trivial, ?_⟩
      have el : step (.lea 7 2) ((t.set 2 (s.r k)).set 7 L.out.base) =
          ((t.set 2 (s.r k)).set 7 L.out.base).set 7 (L.out.base + s.r k <<< 3) := by
        simp +decide only [step, set_get, ite_true, ite_false]
      show Isa.Block (M := isa) (ok L) [X86_32.fetch 2 v, .store 7 (4 * f.val) 2] (step (.lea 7 2) _) _
      rw [el]
      refine ⟨o3, ?_⟩
      simp only [e3]
      have ha : L.out.base + s.r k <<< 3 + BitVec.ofNat 32 (4 * f.val) = L.out.base + .ofNat 32 (8 * (s.r k).toNat + 4 * f.val) := by
        rw [shift_index, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp +decide only [Isa.Block, ok, step, set_get, ite_true, ite_false, ha]
      refine ⟨⟨hr, output_not_frame h.mem.valid (by decide) (h.mem.out_addr (by decide) hbound).2⟩, h4.output (k := 4) (by decide) (h.mem.out_addr (by decide) hbound).2 e fun x hx => ?_⟩
      have := (h.mem.out_addr (by decide) hbound).1
      have hb := h.mem.valid.out_fits
      have hz := h.mem.out_size
      simp only [Mem.store32]; rw [ite_eq_right]
      rw [(near (by omega)).1]; exact hx
    | stb j off v =>
      have hbound : (s.r j).toNat + off.val < s.size := hi
      obtain ⟨e, hr⟩ := h.mem.store8_out hbound (s.r v)
      obtain ⟨o1, e1⟩ := h.fetch 2 j
      have h1 := h.scratch (x := 2) (.inl rfl) (s.r j)
      obtain ⟨o2, e2⟩ := h1.base
      have h3 := (h1.scratch (x := 7) (.inr rfl) L.out.base).scratch (x := 7) (.inr rfl) (L.out.base + s.r j)
      obtain ⟨o3, e3⟩ := h3.fetch 2 v
      have h4 := h3.scratch (x := 2) (.inl rfl) (s.r v)
      refine ⟨o1, ?_⟩
      simp only [e1]
      refine ⟨o2, ?_⟩
      simp only [e2]
      refine ⟨trivial, ?_⟩
      have el : step (.add 7 2) ((t.set 2 (s.r j)).set 7 L.out.base) =
          ((t.set 2 (s.r j)).set 7 L.out.base).set 7 (L.out.base + s.r j) := by
        simp +decide only [step, set_get, ite_true, ite_false]
      show Isa.Block (M := isa) (ok L) [X86_32.fetch 2 v, .storeb 7 off.val 2] (step (.add 7 2) _) _
      rw [el]
      refine ⟨o3, ?_⟩
      simp only [e3]
      have ha : L.out.base + s.r j + BitVec.ofNat 32 off.val = L.out.base + .ofNat 32 ((s.r j).toNat + off.val) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add, ← self_eq]
      simp +decide only [Isa.Block, ok, step, set_get, ite_true, ite_false, ha]
      refine ⟨⟨hr, output_not_frame h.mem.valid (by decide) (h.mem.out_addr (by decide) hbound).2⟩, h4.output (k := 1) (by decide) (h.mem.out_addr (by decide) hbound).2 e fun x hx => ?_⟩
      have := (h.mem.out_addr (k := 1) (by decide) hbound).1
      simp only [Mem.store8]; rw [ite_eq_right]
      rintro rfl; exact hx (by omega)
    | ldv d i =>
      have hv := h.vars i
      have hi : 11 + i.val ≤ 18 := by omega
      unfold State.word at hv
      refine ⟨⟨⟨(h.slot hi).2.2.1, .inr (.inr (.inr (.inr (h.slot hi).2.1)))⟩, fun _ => (h.slot hi).2.2.2⟩, ?_⟩
      simp only [step, hv]
      exact (h.scratch (.inl rfl) _).put (by simp only [set_get, ite_true])
    | plain d i => simp [Core.scalar] at hread
    | tick => exact h
    | stv i a =>
      obtain ⟨o1, e1⟩ := h.fetch 2 a
      have hi : 11 + i.val ≤ 18 := by omega
      have h1 := h.scratch (x := 2) (.inl rfl) (s.r a)
      obtain ⟨hm, hw⟩ := h1.mem.store32_frame (h1.slot hi).2.1 (h1.slot hi).2.2.1 (s.r a)
      refine ⟨o1, ?_⟩
      simp only [e1]
      have w := fun j hj => h1.word_store hi (j := j) hj (s.r a)
      have e : (t.set 2 (s.r a)).r 2 = s.r a := by simp only [set_get, ite_true]
      refine ⟨?_, ?_⟩
      · simp only [ok, e]; exact ⟨hw, fun _ => (h1.slot hi).2.2.2⟩
      simp only [step, e]
      refine ⟨h1.sp, h1.size, h1.regs, fun q j hq => ?_, ?_, h1.src, h1.tab, hm, fun j => ?_, ?_⟩
      · have := loc_slot q j hq
        rw [w j (by omega), ite_eq_right (by omega)]; exact h1.slots q j hq
      · rw [w 4 (by omega), ite_eq_right (by omega)]; exact h1.out
      · rw [w _ (by omega)]
        simp only [Core.step, Core.State.setV]
        by_cases e : j = i
        · subst e; simp
        · have : 11 + j.val ≠ 11 + i.val := fun h => e (Fin.ext (by omega))
          simp only [this, e, ite_false]; exact h1.vars j
      · rw [w 0 (by omega), w 1 (by omega), w 2 (by omega), w 3 (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h1.saved
  · cases c with
    | lt a b =>
      obtain ⟨o1, e1⟩ := h.fetch 2 a
      have h1 := h.scratch (x := 2) (.inl rfl) (s.r a)
      obtain ⟨o2, e2⟩ := h1.fetch 7 b
      refine ⟨o1, ?_⟩
      simp only [e1]
      refine ⟨o2, ?_⟩
      simp only [e2]
      exact ⟨h1.scratch (.inr rfl) _, by simp +decide only [lower, test, Core.test, set_get, ite_true, ite_false]⟩
    | lti a imm =>
      obtain ⟨o1, e1⟩ := h.fetch 2 a
      refine ⟨o1, ?_⟩
      simp only [e1]
      exact ⟨h.scratch (.inl rfl) _, by simp only [lower, test, Core.test, set_get, ite_true]⟩
    | eqi a imm =>
      obtain ⟨o1, e1⟩ := h.fetch 2 a
      refine ⟨o1, ?_⟩
      simp only [e1]
      exact ⟨h.scratch (.inl rfl) _, by simp only [lower, test, Core.test, set_get, ite_true]⟩

/-! ### Entry and exit -/

/-- What a caller sets up, for a routine with `args` arguments. They sit above
    the return address. The 80 bytes below it are free. The table is part of
    the routine. -/
structure Call (L : Layout 32) (args : Nat) (src tab : List Byte) (t : State) : Prop where
  layout : L.Valid
  room : 80 ≤ (t.r 4).toNat
  frame : L.frame = ⟨t.r 4 - .ofNat 32 80, 80⟩
  args_at : L.args = ⟨t.r 4 + .ofNat 32 4, 4 * args⟩
  return_slot : L.ret = ⟨t.r 4, 4⟩
  arg_out : t.mem.load32 (t.r 4 + .ofNat 32 4) = L.out.base
  arg_src : t.mem.load32 (t.r 4 + .ofNat 32 8) = L.src.base
  arg_len : t.mem.load32 (t.r 4 + .ofNat 32 12) = .ofNat 32 src.length
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab

/-- ebx, esp, ebp, esi and edi are preserved, and so are the return address and the arguments. -/
def Saved (args : Nat) (t u : State) : Prop :=
  (∀ r : Reg, 3 ≤ r.val → u.r r = t.r r) ∧ ∀ i < 4 + 4 * args, u.mem (t.r 4 + .ofNat 32 i) = t.mem (t.r 4 + .ofNat 32 i)

/-- What entering a routine relies on: `Call`, but for any length `len`. -/
structure Enters (L : Layout 32) (args : Nat) (src tab : List Byte) (len : BitVec 32) (t : State) : Prop where
  layout : L.Valid
  room : 80 ≤ (t.r 4).toNat
  frame : L.frame = ⟨t.r 4 - .ofNat 32 80, 80⟩
  args_at : L.args = ⟨t.r 4 + .ofNat 32 4, 4 * args⟩
  arg_out : t.mem.load32 (t.r 4 + .ofNat 32 4) = L.out.base
  arg_src : t.mem.load32 (t.r 4 + .ofNat 32 8) = L.src.base
  arg_len : t.mem.load32 (t.r 4 + .ofNat 32 12) = len
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab

theorem Call.enters {args : Nat} {src tab : List Byte} (h : Call L args src tab t) : Enters L args src tab (.ofNat 32 src.length) t :=
  ⟨h.layout, h.room, h.frame, h.args_at, h.arg_out, h.arg_src, h.arg_len, h.table, h.src_size, h.tab_size, h.src_mem, h.tab_mem⟩

def upd {α β : Type} [DecidableEq α] (f : α → β) (i : α) (v : β) : α → β := fun j => if j = i then v else f j

/-- Between instructions of `enter`: the registers are `r` and the frame's words are `f`. -/
structure Mid (L : Layout 32) (t₀ : State) (src tab : List Byte) (size : Nat) (o : Nat → Byte)
    (r : Reg → BitVec 32) (f : Nat → BitVec 32) (u : State) : Prop where
  regs : u.r = r
  sp : r 4 = L.frame.base + .ofNat 32 4
  fsize : L.frame.size = 80
  mem : MemRel L t₀.mem src tab size o u.mem
  words : ∀ j ≤ 18, u.word j = f j
  table : u.table = t₀.table

variable {src tab : List Byte} {size args : Nat} {o : Nat → Byte} {r : Reg → BitVec 32} {f : Nat → BitVec 32} {u : State}

theorem Mid.congr (h : Mid L t₀ src tab size o r f u) {r' : Reg → BitVec 32} {f' : Nat → BitVec 32} (hr : r' = r) (hf : f' = f) :
    Mid L t₀ src tab size o r' f' u := by subst hr; subst hf; exact h

theorem Mid.store (h : Mid L t₀ src tab size o r f u) {i : Nat} (hi : i ≤ 18) (x : Reg) :
    ok L (.store 4 (4 * i) x) u ∧ Mid L t₀ src tab size o r (upd f i (r x)) (step (.store 4 (4 * i) x) u) := by
  have hf := h.mem.valid.frame_fits
  have hsp : u.r 4 = L.frame.base + .ofNat 32 4 := by rw [h.regs]; exact h.sp
  obtain ⟨ei, hr, hal, hab⟩ := slot_addr h.mem.valid h.fsize hsp hi
  obtain ⟨hm, hw⟩ := h.mem.store32_frame hr hal (u.r x)
  refine ⟨⟨hw, fun _ => hab⟩, h.regs, h.sp, h.fsize, hm, fun j hj => ?_, h.table⟩
  obtain ⟨ej, _⟩ := slot_addr h.mem.valid h.fsize hsp hj
  have hs := h.fsize
  have hj' := h.words j hj
  simp only [State.word] at hj' ⊢
  simp only [step, upd]
  split
  · subst j; rw [← h.regs]; exact load32_store32 (by omega) _
  · rw [← hj']; exact load32_store32_ne (by omega) (by omega) (by omega) _

theorem Mid.set (h : Mid L t₀ src tab size o r f u) {x : Reg} (hx : x ≠ 4) (v : BitVec 32) :
    Mid L t₀ src tab size o (upd r x v) f (u.set x v) := by
  refine ⟨by simp only [State.set, h.regs]; rfl, by simp only [upd, Ne.symm hx, ite_false]; exact h.sp, h.fsize, h.mem, fun j hj => ?_, h.table⟩
  rw [← h.words j hj]; simp only [State.word, State.set, Ne.symm hx, ite_false]

/-- Arguments are still where the caller put them. -/
theorem Mid.arg (h : Mid L t₀ src tab size o r f u) {len : BitVec 32} (c : Enters L args src tab len t₀) {x : Reg} (hx : x ≠ 4) {k : Nat} (hk : k < args)
    {v : BitVec 32} (hv : t₀.mem.load32 (t₀.r 4 + .ofNat 32 (4 * k + 4)) = v) :
    ok L (.load x 4 (4 * k + 80)) u ∧ Mid L t₀ src tab size o (upd r x v) f (step (.load x 4 (4 * k + 80)) u) := by
  have hf := c.layout.args_fits
  have ha : L.args.base = t₀.r 4 + .ofNat 32 4 ∧ L.args.size = 4 * args := by rw [c.args_at]; exact ⟨rfl, rfl⟩
  have e : u.r 4 + BitVec.ofNat 32 (4 * k + 80) = L.args.base + .ofNat 32 (4 * k) := by
    rw [h.regs, h.sp, c.frame, ha.1]
    simp only
    rw [show 4 * k + 80 = 80 + 4 * k by omega, BitVec.ofNat_add]
    bv_omega
  have e' : t₀.r 4 + BitVec.ofNat 32 (4 * k + 4) = L.args.base + .ofNat 32 (4 * k) := by
    rw [ha.1, show 4 * k + 4 = 4 + 4 * k by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have en : (L.args.base + BitVec.ofNat 32 (4 * k)).toNat = L.args.base.toNat + 4 * k := addr_toNat hf (by omega)
  have hr : L.args.Has (L.args.base + BitVec.ofNat 32 (4 * k)).toNat 4 := by rw [en]; constructor <;> omega
  have hl : u.mem.load32 (L.args.base + .ofNat 32 (4 * k)) = v := by
    rw [← hv, e']
    exact load32_congr (by omega) fun y h1 h2 => h.mem.same.region c.layout.out_args c.layout.frame_args (by constructor <;> omega)
  refine ⟨?_, ?_⟩
  · simp only [ok, e]
    refine ⟨⟨fun hal => ?_, .inr (.inr (.inr (.inl hr)))⟩, fun hf => ?_⟩
    · have := (c.layout.starts_aligned hal).2.1
      rw [en]; omega
    · exact absurd (⟨hr.1, by have := hr.2; omega⟩ : L.args.Has _ 1) (c.layout.frame_args _ ⟨hf.1, by have := hf.2; omega⟩)
  · simp only [step, e, hl]; exact h.set hx v

theorem Mid.getTable (h : Mid L t₀ src tab size o r f u) :
    ok L (.getTable 3) u ∧ Mid L t₀ src tab size o (upd r 3 t₀.table) f (step (.getTable 3) u) := by
  have hf := h.mem.valid.frame_fits
  have hs := h.fsize
  have hsp : u.r 4 = L.frame.base + .ofNat 32 4 := by rw [h.regs]; exact h.sp
  have e : u.r 4 - BitVec.ofNat 32 4 = L.frame.base := by rw [hsp, BitVec.add_sub_cancel]
  have hr : L.frame.Has (u.r 4 - BitVec.ofNat 32 4).toNat 4 := by rw [e]; constructor <;> omega
  obtain ⟨hm, hw⟩ := h.mem.store32_frame hr (by rw [e]; exact fun hal => (h.mem.valid.starts_aligned hal).2.2) u.here
  have h' := h.set (x := 3) (by decide) t₀.table
  refine ⟨hw, ?_⟩
  simp only [step, h.table]
  refine ⟨h'.regs, h'.sp, h'.fsize, hm, fun j hj => ?_, h.table⟩
  obtain ⟨ej, _⟩ := slot_addr h.mem.valid h.fsize hsp hj
  rw [← h.words j hj]
  simp +decide only [State.word, State.set, ite_false]
  exact load32_store32_ne (by rw [e]; omega) (by omega) (by rw [e]; omega) _

/-- The frame word behind each portable register, or the machine register. -/
def Loc.read (l : Loc) (r : Reg → BitVec 32) (f : Nat → BitVec 32) : BitVec 32 := match l with
  | .reg x => r x
  | .slot i => f i

theorem Mid.rel (h : Mid L t₀ src tab size o r f u) (h1 : f 4 = L.out.base) (h2 : r 6 = L.src.base) (h3 : r 3 = L.tab.base)
    (h4 : f 0 = t₀.r 3 ∧ f 1 = t₀.r 6 ∧ f 2 = t₀.r 7 ∧ f 3 = t₀.r 5) :
    Rel L t₀ { r := fun q => (loc q).read r f, v := fun i => f (11 + i.val), src := src, tab := tab, size := size, out := o } u := by
  refine ⟨by rw [h.regs]; exact h.sp, h.fsize, fun q x hq => by rw [h.regs]; simp only [hq, Loc.read],
    fun q i hq => by rw [h.words i (by have := (loc_slot q i hq).2; omega)]; simp only [hq, Loc.read], ?_, ?_, ?_, h.mem,
    fun i => h.words _ (by omega), ?_⟩
  · rw [h.words 4 (by omega)]; exact h1
  · rw [h.regs]; exact h2
  · rw [h.regs]; exact h3
  · rw [h.words 0 (by omega), h.words 1 (by omega), h.words 2 (by omega), h.words 3 (by omega)]; exact h4

theorem high_regs : ∀ x : Reg, 3 ≤ x.val → x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide

/-- The way in sets up the frame and the registers. -/
theorem enter_block {len : BitVec 32} (h : Enters L args src tab len t) (hargs : 3 ≤ args) {last : Nat} (hlast : last < args) :
    Isa.Block (M := isa) (ok L) (enter (4 * last + 80)) t (fun u => ∃ s, Rel L t s u ∧ s.src = src ∧ s.tab = tab ∧ s.size = L.out.size ∧ s.out = L.before t.mem ∧ s.r 1 = len ∧
      s.r 3 = t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4))) := by
  let o : Nat → Byte := fun i => t.mem (L.out.base + .ofNat 32 i)
  have hm : MemRel L t.mem src tab L.out.size o t.mem :=
    ⟨h.layout, h.src_size, h.tab_size, rfl, h.src_mem, h.tab_mem, fun _ _ => rfl, fun _ _ => rfl⟩
  have hfs : L.frame.size = 80 := by rw [h.frame]
  have hsp : t.r 4 - BitVec.ofNat 32 76 = L.frame.base + .ofNat 32 4 := by
    rw [h.frame]; simp only
    bv_omega
  -- the frame is open
  have m0 : Mid L t src tab L.out.size o (upd t.r 4 (t.r 4 - .ofNat 32 76)) (step (.subi 4 76) t).word (step (.subi 4 76) t) :=
    ⟨rfl, by simp only [upd, ite_true]; exact hsp, hfs, hm, fun _ _ => rfl, rfl⟩
  -- the caller's registers are saved
  obtain ⟨k1, m1⟩ := m0.store (i := 0) (by omega) 3
  obtain ⟨k2, m2⟩ := m1.store (i := 1) (by omega) 6
  obtain ⟨k3, m3⟩ := m2.store (i := 2) (by omega) 7
  obtain ⟨k4, m4⟩ := m3.store (i := 3) (by omega) 5
  obtain ⟨k5, m5⟩ := m4.getTable
  -- the arguments are copied
  obtain ⟨k6, m6⟩ := m5.arg h (x := 2) (by decide) (k := 0) (by omega) h.arg_out
  obtain ⟨k7, m7⟩ := m6.store (i := 4) (by omega) 2
  obtain ⟨k8, m8⟩ := m7.arg h (x := 6) (by decide) (k := 1) (by omega) h.arg_src
  obtain ⟨k9, m9⟩ := m8.arg h (x := 2) (by decide) (k := 2) (by omega) h.arg_len
  obtain ⟨k10, m10⟩ := m9.store (i := 5) (by omega) 2
  obtain ⟨k11, m11⟩ := m10.arg h (x := 2) (by decide) hlast rfl
  obtain ⟨k12, m12⟩ := m11.store (i := 7) (by omega) 2
  refine ⟨fun _ => ?_, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, ?_⟩
  · show L.frame.base.toNat ≤ (t.r 4 - .ofNat 32 76).toNat ∧ (t.r 4 - .ofNat 32 76).toNat ≤ L.frame.base.toNat + L.frame.size
    rw [hsp, addr_toNat h.layout.frame_fits (by omega)]; omega
  obtain ⟨r, hr⟩ : ∃ r, r = upd (upd (upd (upd (upd (upd t.r 4 (t.r 4 - .ofNat 32 76)) 3 t.table) 2 L.out.base) 6 L.src.base) 2
    len) 2 (t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4))) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = upd (upd (upd (upd (upd (upd (upd (step (.subi 4 76) t).word 0 (t.r 3)) 1 (t.r 6)) 2 (t.r 7)) 3 (t.r 5)) 4
    L.out.base) 5 len) 7 (t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4))) := ⟨_, rfl⟩
  replace m12 := m12.congr hr hf
  let s : Core.State := { r := fun q => (loc q).read r f, v := fun i => f (11 + i.val), src := src, tab := tab, size := L.out.size, out := o }
  have rel := m12.rel (by rw [hf]; simp +decide only [upd, ite_true, ite_false])
    (by rw [hr]; simp +decide only [upd, ite_true, ite_false])
    (by rw [hr]; simp +decide only [upd, ite_true, ite_false]; exact h.table)
    (by rw [hf]; simp +decide only [upd, ite_true, ite_false, and_self])
  have e1 : s.r 1 = len := by
    simp only [s, loc, Loc.read, hf]; simp +decide only [upd, ite_true, ite_false]
  have e3 : s.r 3 = t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4)) := by
    simp only [s, loc, Loc.read, hf]; simp +decide only [upd, ite_true, ite_false]
  exact ⟨s, rel, rfl, rfl, rfl, rfl, e1, e3⟩

/-- The way out moves the result to eax, brings the caller's registers back and closes the frame. -/
theorem leave_block {v : State} (h : Rel L t₀ s v) (hsp : t₀.r 4 - BitVec.ofNat 32 76 = L.frame.base + .ofNat 32 4) (hroom : 80 ≤ (t₀.r 4).toNat) : Isa.Block (M := isa) (ok L) leave v (fun w =>
    w.mem = v.mem ∧ w.r 0 = s.r 2 ∧ ∀ x : Reg, 3 ≤ x.val → w.r x = t₀.r x) := by
  obtain ⟨o0, e0⟩ := h.fetch 0 2
  obtain ⟨w0, w1, w2, w3⟩ := h.saved
  have back : ∀ (z : State) (x : Reg) (i : Nat), z.mem = v.mem → z.r 4 = v.r 4 → i ≤ 18 →
      ok L (.load x 4 (4 * i)) z ∧ step (.load x 4 (4 * i)) z = z.set x (v.word i) := by
    intro z x i hz hz' hi
    refine ⟨?_, ?_⟩
    · simp only [ok, hz']; exact ⟨⟨(h.slot hi).2.2.1, .inr (.inr (.inr (.inr (h.slot hi).2.1)))⟩, fun _ => by rw [hz']; exact (h.slot hi).2.2.2⟩
    · simp only [step, hz, hz', State.word]
  refine ⟨o0, ?_⟩
  simp only [e0]
  obtain ⟨b3, b3'⟩ := back (v.set 0 (s.r 2)) 3 0 rfl rfl (by omega)
  refine ⟨b3, ?_⟩
  show Isa.Block (M := isa) (ok L) _ (step (.load 3 4 (4 * 0)) _) _
  rw [b3']
  obtain ⟨b6, b6'⟩ := back ((v.set 0 (s.r 2)).set 3 (v.word 0)) 6 1 rfl rfl (by omega)
  refine ⟨b6, ?_⟩
  show Isa.Block (M := isa) (ok L) _ (step (.load 6 4 (4 * 1)) _) _
  rw [b6']
  obtain ⟨b7, b7'⟩ := back (((v.set 0 (s.r 2)).set 3 (v.word 0)).set 6 (v.word 1)) 7 2 rfl rfl (by omega)
  refine ⟨b7, ?_⟩
  show Isa.Block (M := isa) (ok L) _ (step (.load 7 4 (4 * 2)) _) _
  rw [b7']
  obtain ⟨b5, b5'⟩ := back ((((v.set 0 (s.r 2)).set 3 (v.word 0)).set 6 (v.word 1)).set 7 (v.word 2)) 5 3 rfl rfl (by omega)
  refine ⟨b5, ?_⟩
  show Isa.Block (M := isa) (ok L) _ (step (.load 5 4 (4 * 3)) _) _
  rw [b5', w0, w1, w2, w3]
  have hsp' : v.r 4 + BitVec.ofNat 32 76 = t₀.r 4 := by
    rw [h.sp, ← hsp, BitVec.sub_add_cancel]
  refine ⟨fun _ => ?_, rfl, ?_, fun x hx => ?_⟩
  · have e : t₀.r 4 = L.frame.base + .ofNat 32 80 := by
      rw [← hsp', h.sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    show L.frame.base.toNat ≤ (v.r 4 + .ofNat 32 76).toNat ∧ (v.r 4 + .ofNat 32 76).toNat ≤ L.frame.base.toNat + L.frame.size
    have := h.mem.valid.frame_fits
    rw [h.size] at this ⊢
    rw [hsp']
    rw [e] at hroom ⊢
    generalize L.frame.base = b at this hroom ⊢
    bv_omega
  · simp +decide only [step, set_get, ite_true, ite_false]
  · rcases high_regs x hx with rfl | rfl | rfl | rfl | rfl <;> simp +decide only [step, set_get, ite_true, ite_false]
    exact hsp'

theorem routine_runs (h : Call L args src tab t) (hargs : 3 ≤ args) {last : Nat} (hlast : last < args) {p : Core.P} (cov : p.covered Core.cost 0 = true) (hs : p.all Core.scalar (fun _ => true) = true) {n : Nat}
    {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.mem.load32 (t.r 4 + .ofNat 32 (4 * last + 4)) →
      Core.isa.Runs Core.ok p s n (fun u => Q u.out (u.r 2))) :
    isa.Runs (ok L) (routine (4 * last + 80) p) t (5 * n + 19) (fun u =>
      (∃ out, MemRel L t.mem src tab L.out.size out u.mem ∧ Q out (u.r 0)) ∧ Saved args t u) := by
  have hsp : t.r 4 - BitVec.ofNat 32 76 = L.frame.base + .ofNat 32 4 := by
    rw [h.frame]; simp only
    bv_omega
  refine Isa.Runs.mono (n := 13 + (5 * n + 6)) ?_ (by omega) (fun _ h => h)
  refine .seq (.block (Isa.Block.mono (enter_block h.enters hargs hlast) ?_))
  rintro e ⟨s, rel, a1, a2, a3, a4, a5, a6⟩
  have run := (sound L t).runs (Core.runs_const (hp s ⟨a1, a2, a3, a5, a4⟩ a6)) (Core.readable_scalar hread hs) cov rel
  refine .seq (run.mono (Nat.le_refl _) ?_)
  -- the result moves to eax, and the caller's registers come back
  rintro v ⟨u, ⟨hq, h1, h2, h3⟩, hv⟩
  have hvm := hv.mem; rw [h1, h2, h3, a1, a2, a3] at hvm
  refine .block (Isa.Block.mono (leave_block hv hsp h.room) fun w ⟨w1, w2, w3⟩ => ⟨⟨u.out, w1 ▸ hvm, w2 ▸ hq⟩, w3, fun i hi => ?_⟩)
  rw [w1]
  by_cases h4 : i < 4
  · -- the return address
    refine hvm.same.region h.layout.out_ret h.layout.frame_ret ?_
    have e := addr_toNat h.layout.ret_fits (i := i) (by rw [h.return_slot]; exact h4)
    rw [h.return_slot] at e ⊢
    simp only at e
    rw [e]; constructor <;> simp only <;> omega
  · -- the arguments
    refine hvm.same.region h.layout.out_args h.layout.frame_args ?_
    have e := addr_toNat h.layout.args_fits (i := i - 4) (by rw [h.args_at]; simp only; omega)
    have e' : L.args.base + BitVec.ofNat 32 (i - 4) = t.r 4 + .ofNat 32 i := by
      rw [h.args_at]; simp only
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 + (i - 4) = i by omega]
    rw [e'] at e
    rw [e]
    have : L.args.size = 4 * args := by rw [h.args_at]
    constructor <;> omega

/-- **The parser.** From any call that respects the layout it finishes in linear
    time, touches only permitted memory, answers as the contract says and
    leaves everything else as it was. -/
theorem parse_correct {cap : Nat} (h : Call L 4 src parseTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 32) (arg_cap : t.mem.load32 (t.r 4 + .ofNat 32 16) = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) parse t (5 * parseSteps false src.length + 19) (fun u =>
      ParseOK src cap t.mem u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved 4 t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (by omega) (last := 3) (by omega) (p := Core.parse false) (Core.parse_covered false) (by decide) (Q := ParseResult src cap (L.before t.mem)) (.inl read_back) fun s e e3 =>
    Core.parse_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_self, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, _⟩
  exact ⟨hm.parseOK out_size hq, hm.same, hs⟩

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {cap : Nat} (h : Call L 4 src strictTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 31) (arg_cap : t.mem.load32 (t.r 4 + .ofNat 32 16) = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) strict t (5 * strictSteps false src.length + 19) (fun u =>
      StrictOK src cap u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved 4 t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (by omega) (last := 3) (by omega) (p := Core.parseStrict false) (Core.strict_covered false) (by decide) (Q := StrictResult src cap) (.inl read_back) fun s e e3 =>
    Core.parseStrict_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_strict, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩ e.tab).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, _⟩
  exact ⟨hm.strictOK out_size hq, hm.same, hs⟩

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct (h : Call L 3 src unescapeTable t) (hn : src.length ≤ maxInput) (out_size : L.out.size = src.length) :
    isa.Runs (safe L) unescape t (495 * src.length + 34) (fun u =>
      UnescapeOK src t.mem u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ Saved 3 t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (by omega) (last := 2) (by omega) (p := Core.unescape) Core.unescape_covered (by decide) (Q := fun out r => r = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → out i = L.before t.mem i)
      (.inr Core.unescape_noReadBack) fun s e _ =>
    Core.unescape_runs (by omega) ⟨e.input, e.tab, e.size.trans out_size, e.n, e.out⟩).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, _⟩
  exact ⟨hm.unescapeOK out_size (by omega) hq, hm.same, hs⟩

/-- Whether an instruction leaves esp where it is. -/
def still : Instr → Bool
  | .addi d _ | .subi d _ => d != 4
  | _ => true

/-- The frame is opened by the first instruction and closed by the last, and esp stays put in between. `ok` looks at esp
    only when the frame is used. It would allow giving the frame back and taking it again, but a signal in between can
    overwrite what was saved there. -/
def framed : P → Bool
  | .seq (.block (.subi 4 k :: is)) (.seq p (.block js)) => is.all still && p.all still (fun _ => true) &&
      match js.reverse with
      | .addi 4 k' :: js => k == k' && js.all still
      | _ => false
  | _ => false

theorem framed_all : framed parse = true ∧ framed strict = true ∧ framed unescape = true := by decide

/-- No instruction and no comparison names a register it may not. -/
theorem confined_all : parse.all confined confinedCond = true ∧ strict.all confined confinedCond = true ∧ unescape.all confined confinedCond = true := by decide

/-- The assembler can encode every instruction. -/
theorem encodable_all : parse.all encodable encodableCond = true ∧ strict.all encodable encodableCond = true ∧ unescape.all encodable encodableCond = true := by decide

end X86_32
end VJson
