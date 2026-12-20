import VJson.Refine
import VJson.LowerChanging
import VJson.Core.ChangingStrict
import VJson.Core.ChangingText

/-! A target's memory when the input changes. The trick is to look at it through
    a layout without the input: what a program may do there cannot depend on
    the input, so nothing that happens to the input can matter. -/

namespace VJson

variable {w : Nat} {L : Layout w} {m₀ m : Mem w} {tab : List Byte} {out : Nat → Byte} {size : Nat}

/-- The same layout, but with none of the input. -/
def Layout.blind (L : Layout w) : Layout w := { L with src := ⟨L.src.base, 0⟩ }

theorem no_bytes {b : BitVec w} {a : Nat} : ¬ (⟨b, 0⟩ : Region w).Has a 1 := fun h => by have := h.1; have := h.2; simp only at *; omega

theorem Layout.Valid.blind (v : L.Valid) : L.blind.Valid :=
  { v with src_fits := by have := v.src_fits; simp only [Layout.blind]; omega, out_src := fun _ _ h => no_bytes h, frame_src := fun _ _ h => no_bytes h,
           src_ret := fun _ h => (no_bytes h).elim }

theorem blind_read {a k : Nat} (hk : 0 < k) (h : L.blind.CanRead a k) : L.CanRead a k ∧
    ∃ r : Region w, r.Has a k ∧ (r = L.out ∨ r = L.tab ∨ r = L.args ∨ r = L.frame) := by
  obtain ⟨h1, h | ⟨h2, h⟩ | h | h | h⟩ := h
  · have := h.1; have := h.2; simp only [Layout.blind] at *; omega
  · exact ⟨⟨h1, .inr (.inl ⟨h2, h⟩)⟩, _, h, .inl rfl⟩
  · exact ⟨⟨h1, .inr (.inr (.inl h))⟩, _, h, .inr (.inl rfl)⟩
  · exact ⟨⟨h1, .inr (.inr (.inr (.inl h)))⟩, _, h, .inr (.inr (.inl rfl))⟩
  · exact ⟨⟨h1, .inr (.inr (.inr (.inr h)))⟩, _, h, .inr (.inr (.inr rfl))⟩

/-- Memory `m` with the bytes others may write to taken from `c`. -/
noncomputable def over (L : Layout w) (c m : Mem w) : Mem w := fun a => open Classical in if L.Shared a then c a else m a

theorem over_over (a b m : Mem w) : over L a (over L b m) = over L a m := by funext x; unfold over; split <;> rfl
theorem over_self (m : Mem w) : over L m m = m := by funext x; unfold over; split <;> rfl
theorem over_not {c m : Mem w} {a : BitVec w} (h : ¬ L.Shared a) : over L c m a = m a := by unfold over; rw [ite_eq_right h]

theorem over_changed (c m : Mem w) : L.InputChanged m (over L c m) := fun _ h => over_not h
theorem changed_over {m m' : Mem w} (h : L.InputChanged m m') : m' = over L m' m := by
  funext a; unfold over; split
  · rfl
  · exact h a (by assumption)

/-- Nothing that the routine itself works with is shared. -/
theorem not_shared (v : L.Valid) {r : Region w} (hr : r = L.out ∨ r = L.tab ∨ r = L.args ∨ r = L.frame) {a : BitVec w} (h : r.Has a.toNat 1) : ¬ L.Shared a := by
  rintro ⟨h1, h2, h3, _⟩
  rcases hr with rfl | rfl | rfl | rfl
  · exact v.out_src _ h h1
  · exact h2 h
  · exact h3 h
  · exact v.frame_src _ h h1

theorem fits (v : L.Valid) {r : Region w} (hr : r = L.out ∨ r = L.tab ∨ r = L.args ∨ r = L.frame) : r.base.toNat + r.size ≤ 2 ^ w := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact v.out_fits
  · exact v.tab_fits
  · exact v.args_fits
  · exact v.frame_fits

/-- Loads from there do not notice any change. -/
theorem over_load8 (v : L.Valid) {c m : Mem w} {a : BitVec w} (h : L.blind.CanRead a.toNat 1) : over L c m a = m a := by
  obtain ⟨_, r, h, hr⟩ := blind_read (by decide) h
  exact over_not (not_shared v hr h)

theorem over_loads (v : L.Valid) {c m : Mem w} {a : BitVec w} {k : Nat} (h : L.blind.Readable a.toNat k) : ∀ i < k, over L c m (a + .ofNat w i) = m (a + .ofNat w i) := by
  intro i hi
  have : L.blind.src.Has a.toNat k → False := fun h => by have := h.1; have := h.2; simp only [Layout.blind] at *; omega
  obtain ⟨r, hr, h⟩ : ∃ r : Region w, (r = L.out ∨ r = L.tab ∨ r = L.args ∨ r = L.frame) ∧ r.Has a.toNat k := by
    rcases h with h | ⟨_, h⟩ | h | h | h
    · exact (this h).elim
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr (.inl rfl), h⟩
    · exact ⟨_, .inr (.inr (.inl rfl)), h⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), h⟩
  have hf := fits v hr
  have hb := h.1; have hs := h.2
  have e : (a + BitVec.ofNat w i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ w by omega), Nat.mod_eq_of_lt (by omega)]
  exact over_not (not_shared v hr (by rw [e]; constructor <;> omega))

theorem blind_readable {a k : Nat} (hk : 0 < k) (h : L.blind.Readable a k) : L.Readable a k := by
  rcases h with h | h | h | h | h
  · have := h.1; have := h.2; simp only [Layout.blind] at *; omega
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

theorem over_load32 (v : L.Valid) {c m : Mem w} {a : BitVec w} (h : L.blind.CanRead a.toNat 4) : (over L c m).load32 a = m.load32 a := by
  obtain ⟨_, r, h, hr⟩ := blind_read (by decide) h
  have hf := fits v hr
  have hb := h.1; have hs := h.2
  have key : ∀ i < 4, over L c m (a + .ofNat w i) = m (a + .ofNat w i) := by
    intro i hi
    have e : (a + BitVec.ofNat w i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ w by omega), Nat.mod_eq_of_lt (by omega)]
    exact over_not (not_shared v hr (by rw [e]; constructor <;> omega))
  have k0 := key 0 (by decide)
  simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] at k0
  simp only [Mem.load32, key 3 (by decide), key 2 (by decide), key 1 (by decide), k0]

/-- And stores change the same bytes either way. -/
theorem over_store8 (c m : Mem w) (a : BitVec w) (b : Byte) : ∃ d, (over L c m).store8 a b = over L d (m.store8 a b) := by
  refine ⟨(over L c m).store8 a b, ?_⟩
  funext x; unfold over; split
  · simp only [Mem.store8, *, ite_true]
  · simp only [Mem.store8]; split
    all_goals rfl

theorem over_store32 (c m : Mem w) (a : BitVec w) (b : BitVec 32) : ∃ d, (over L c m).store32 a b = over L d (m.store32 a b) := by
  refine ⟨(over L c m).store32 a b, ?_⟩
  funext x; unfold over; split
  · simp only [Mem.store32, *, ite_true]
  · simp only [Mem.store32]; split
    all_goals rfl

namespace MemRel

theorem blind {src : List Byte} (h : MemRel L m₀ src tab size out m) : MemRel L.blind m₀ [] tab size out m :=
  ⟨h.valid.blind, rfl, h.tab_size, h.out_size, fun i b hi => by simp at hi, h.tab, h.out, h.same⟩

/-- Seen from there, a change to the input is no change at all, except to what counts as the memory before. -/
theorem sw (v : L.Valid) (h : MemRel L.blind m₀ [] tab size out m) (c : Mem w) : MemRel L.blind (over L c m₀) [] tab size out (over L c m) := by
  refine ⟨h.valid, h.src_size, h.tab_size, h.out_size, fun i b hi => by simp at hi, fun i b hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have hs : L.tab.size = tab.length := h.tab_size
    rw [over_not (not_shared v (.inr (.inl rfl)) (r := L.tab) ?_)]
    · exact h.tab i b hi
    · have := addr_toNat v.tab_fits (show i < L.tab.size by omega)
      show L.tab.Has (L.tab.base + _).toNat 1
      rw [this]; constructor <;> omega
  · have hs : L.out.size = size := h.out_size
    rw [over_not (not_shared v (.inl rfl) (r := L.out) ?_)]
    · exact h.out i hi
    · have := addr_toNat v.out_fits (show i < L.out.size by omega)
      show L.out.Has (L.out.base + _).toNat 1
      rw [this]; constructor <;> omega
  · unfold over; split
    · rfl
    · exact h.same a ha

/-- And the input is whatever it is. -/
theorem unblind (v : L.Valid) (h : MemRel L.blind m₀ [] tab size out m) : ∃ l, l.length = L.src.size ∧ MemRel L m₀ l tab size out m := by
  refine ⟨(List.range L.src.size).map fun i => m (L.src.base + .ofNat w i), by simp, v, by simp, h.tab_size, h.out_size, fun i b hi => ?_, h.tab, h.out, h.same⟩
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_map, List.length_range] at hlt
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at hi
  exact hi

theorem parseInRange {src : List Byte} (h : MemRel L m₀ src tab size out m) {n cap : Nat} (hs : size = 8 * cap) {r : BitVec 32} (hr : InRange n cap out r) :
    ParseInRange n cap m L.out.base r := by
  exact hr.imp_right fun ⟨hp, t, hl, hn, h1, h2, h3⟩ => ⟨hp, t, hl, hn, h1, h.tape h2 (by omega), h3⟩

theorem unescapeInRange {src : List Byte} (h : MemRel L m₀ src tab size out m) {n : Nat} (hs : size = n) {r : BitVec 32} (hr : DecodedInRange n (L.before m₀) out r) :
    UnescapeInRange n m₀ m L.out.base r := ⟨hr.1, fun i h1 h2 => (h.out i (by omega)).trans (hr.2 i h1)⟩

end MemRel

namespace Core

/-- A portable state without its input. -/
def State.blind (s : State) : State := { s with src := [] }

theorem step_blind {i : Instr} (h : noInput i = true) (s : State) : step i s.blind = (step i s).blind := by cases i <;> first | rfl | cases h
theorem ok_blind {i : Instr} (h : noInput i = true) {s : State} (hs : ok i s) : ok i s.blind := by cases i <;> first | exact hs | cases h

theorem step_length (i : Instr) (s : State) : (step i s).src.length = s.src.length := by cases i <;> rfl

theorem any_refl (s : State) : input.any s s := input.own s
theorem any_withSrc (s : State) {l : List Byte} (h : l.length = s.src.length) : input.any s (s.withSrc l) := by
  obtain ⟨a, e⟩ := eq_sw s h; exact ⟨a, e⟩
theorem any_length {s s' : State} (h : input.any s s') : s'.src.length = s.src.length ∧ s'.blind = s.blind := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨l, hl, e⟩ := sw_eq a s; rw [e]; exact ⟨hl, rfl⟩

/-- No program changes the table or the size of the output. -/
theorem always_const {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : Always p s n Q) : Always p s n (fun u => Q u ∧ u.tab = s.tab ∧ u.size = s.size) := by
  have all : ∀ p : P, p.all (only [0, 1, 2, 3, 4, 5, 6, 7, 8] [0, 1, 2, 3, 4, 5, 6, 7] true) (fun _ => true) = true := by
    have r : ∀ d : Reg, ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Reg).contains d = true := by decide
    have v : ∀ d : Var, ([0, 1, 2, 3, 4, 5, 6, 7] : List Var).contains d = true := by decide
    intro p
    induction p with
    | block is => simp only [Prog.all, List.all_eq_true]; intro i _; cases i <;> first | exact r _ | exact v _ | rfl
    | seq _ _ a b => simp only [Prog.all, a, b, Bool.and_self]
    | ite _ _ _ a b => simp only [Prog.all, a, b, Bool.and_self]
    | «while» _ _ a => simp only [Prog.all, a, Bool.and_self]
  exact (h.same _ _ _ (all p)).mono (Nat.le_refl _) fun u ⟨a, b⟩ => ⟨a, b.tab, b.size⟩

end Core

/-! ## From the undisturbed proof of a target to the disturbed one -/

section
open Isa
variable {N : Isa} {C : Type} {T : Lowering Core.isa N} {W : Swaps N C} {okN okB : N.Instr → N.State → Prop} {R : C → Core.State → N.State → Prop}
  {f : Core.Instr → Bool} {κ : Nat}

/-- `s` and `t` agree, apart from the input, of which only the length is known. -/
def Linked (R : C → Core.State → N.State → Prop) (n : Nat) (s : Core.State) (t : N.State) : Prop := s.src.length = n ∧ ∃ c, R c s.blind t

/-- A target needs no new proof about instructions that leave the input alone:
    `hsound` is its old one, for a layout without the input. -/
theorem soundD (n : Nat) (hsound : ∀ c, T.Sound Core.ok okB (R c) f (fun _ => true) κ Core.cost)
    (hquiet : ∀ i t, okB i t → ∀ a, okN i (W.sw a t) ∧ ∃ b, N.step i (W.sw a t) = W.sw b (N.step i t))
    (hsw : ∀ {c s t}, R c s t → ∀ a, ∃ c', R c' s (W.sw a t))
    (hread : ∀ i s t, Core.noInput i = false → f i = true → (∀ s', Core.input.any s s' → Core.ok i s') → Linked R n s t → ∀ {Q K m},
      (∀ s' t', Core.input.any s s' → Linked R n (Core.step i s') t' → Safe N okN W.any Q m K t') → Safe N okN W.any Q (κ * Core.cost i + m) (.block (T.instr i) :: K) t) :
    T.SoundD Core.ok okN Core.input.any W.any (Linked R n) f κ Core.cost := by
  refine ⟨fun i s t hf hi h Q K m hk => ?_, fun c s t h Q K m hk => ?_⟩
  · by_cases hn : Core.noInput i = true
    · obtain ⟨hl, c, hr⟩ := h
      obtain ⟨a, ha⟩ := W.own t
      have b := (hsound c).instr i s.blind t hf (Core.ok_blind hn (hi s (Core.any_refl s))) hr
      have := quiet_block (W := W) (k := K) (m := m) (Q := Q) hquiet b (fun u a hu => hk s _ (Core.any_refl s) ?_) a
      · rw [← ha] at this
        exact this.mono (Nat.add_le_add_right ((hsound c).size i) m) fun _ h => h
      · obtain ⟨c', h'⟩ := hsw hu a
        exact ⟨(Core.step_length i s).trans hl, c', by rw [← Core.step_blind hn]; exact h'⟩
    · exact hread i s t (by simpa using hn) hf hi h hk
  · obtain ⟨hl, c', hr⟩ := h
    obtain ⟨a, ha⟩ := W.own t
    have b := (hsound c').cond c s.blind t rfl hr
    refine ⟨(T.cond c).1.length, (hsound c').size_cond c, ?_⟩
    have := quiet_block (W := W) (k := K) (m := m) (Q := Q) hquiet b (fun u a hu => ?_) a
    · rw [← ha] at this; exact this
    · obtain ⟨c'', h'⟩ := hsw hu.1 a
      refine hk _ ⟨hl, c'', h'⟩ ?_
      rw [W.test, hu.2]; cases c <;> rfl
end

end VJson
