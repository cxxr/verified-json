import VJson.Automaton

/-! Numbers, literals and strings: the automaton's inner states accept exactly
    the byte sequences the spec allows. Pure facts about lists. -/

namespace VJson

/-- Run inside one token. `none` if anything but a plain step happens. -/
def lexRun : St → List Byte → Option St
  | s, [] => some s
  | s, b :: r => match delta s b with
    | .go .reject => none
    | .go s' => lexRun s' r
    | _ => none

theorem lexRun_append (s : St) (a b : List Byte) :
    lexRun s (a ++ b) = (lexRun s a).bind (lexRun · b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, lexRun]; split <;> simp_all

theorem lexRun_go {s s' b r} (h : delta s b = .go s') (hs : s' ≠ .reject) :
    lexRun s (b :: r) = lexRun s' r := by
  simp only [lexRun, h]

/-! ## Numbers -/

def St.numEnd : St → Bool
  | .zero | .int | .frac | .expDigits => true
  | _ => false

theorem run_digits {s : St} (hs : s = .int ∨ s = .frac ∨ s = .expDigits) {ds : List Byte}
    (h : ∀ b ∈ ds, IsDigit b) : lexRun s ds = some s := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    have hb := h b (by simp)
    rw [lexRun_go (s' := s), ih fun b hb => h b (by simp [hb])]
    · rcases hs with rfl | rfl | rfl <;> simp [delta, hb]
    · rcases hs with rfl | rfl | rfl <;> decide

theorem digit_not {b : Byte} (h : IsDigit b) : b ≠ ch '.' ∧ ¬ isExp b ∧ ¬ (b = ch '+' ∨ b = ch '-') := by
  revert h; revert b; decide

theorem digit_start {b : Byte} (h : IsDigit b) : b ≠ ch '"' ∧ b ≠ ch '-' := by
  revert h; revert b; decide

theorem run_exp {s : St} (hs : s = .zero ∨ s = .int ∨ s = .frac) {x : List Byte} (h : ExpPart x) :
    ∃ s', lexRun s x = some s' ∧ s'.numEnd := by
  rcases h with rfl | ⟨e, sg, ds, he, hsg, ⟨hne, hd⟩, rfl⟩
  · exact ⟨s, rfl, by rcases hs with rfl | rfl | rfl <;> rfl⟩
  · refine ⟨.expDigits, ?_, rfl⟩
    have he' : isExp e := he
    have h1 : ¬ IsDigit e ∧ e ≠ ch '.' := by rcases he with rfl | rfl <;> decide
    rw [List.cons_append, lexRun_go (s' := .exp) _ (by decide)]
    · obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hd0 := hd d (by simp)
      have ht := run_digits (s := .expDigits) (by simp) (fun b hb => hd b (List.mem_cons_of_mem _ hb))
      obtain ⟨_, _, h3⟩ := digit_not hd0
      rcases hsg with rfl | rfl | rfl
      · rw [List.nil_append, lexRun_go (s' := .expDigits) _ (by decide), ht]
        simp [delta, h3, goIf, hd0]
      all_goals
        rw [List.singleton_append, lexRun_go (s' := .expSign) (by decide) (by decide),
          lexRun_go (s' := .expDigits) _ (by decide), ht]
        simp [delta, goIf, hd0]
    · rcases hs with rfl | rfl | rfl <;> simp [delta, h1, he']

theorem run_frac_exp {s : St} (hs : s = .zero ∨ s = .int) {f x : List Byte} (hf : FracPart f)
    (h : ExpPart x) : ∃ s', lexRun s (f ++ x) = some s' ∧ s'.numEnd := by
  rcases hf with rfl | ⟨ds, ⟨hne, hd⟩, rfl⟩
  · exact run_exp (by rcases hs with rfl | rfl <;> simp) h
  · obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
    have ht := run_digits (s := .frac) (by simp) (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    obtain ⟨s', h1, h2⟩ := run_exp (s := .frac) (by simp) h
    refine ⟨s', ?_, h2⟩
    rw [List.cons_append, lexRun_go (s' := .dot) _ (by decide), List.cons_append,
      lexRun_go (s' := .frac) _ (by decide), lexRun_append, ht]
    · exact h1
    · simp [delta, goIf, hd d (by simp)]
    · rcases hs with rfl | rfl <;> decide

theorem run_int {i f x : List Byte} (hi : IntPart i) (hf : FracPart f) (h : ExpPart x) :
    ∃ b w s₀ s', i ++ f ++ x = b :: w ∧ IsDigit b ∧ delta .minus b = .go s₀ ∧
      (startValue b = .push s₀) ∧ lexRun s₀ w = some s' ∧ s'.numEnd := by
  obtain ⟨⟨hne, hd⟩, hz⟩ := hi
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd0 := hd d (by simp)
  have h1 := digit_start hd0
  by_cases h0 : d = ch '0'
  · have := hz (by simp [h0]); simp only [List.cons.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨s', h2, h3⟩ := run_frac_exp (s := .zero) (by simp) hf h
    exact ⟨_, _, .zero, s', by simp, hd0, by decide, by decide, h2, h3⟩
  · obtain ⟨s', h2, h3⟩ := run_frac_exp (s := .int) (by simp) hf h
    have ht := run_digits (s := .int) (by simp) (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    refine ⟨d, ds ++ f ++ x, .int, s', by simp, hd0, by simp [delta, h0, goIf, hd0], by simp [startValue, h1, h0, hd0], ?_, h3⟩
    rw [List.append_assoc, lexRun_append, ht]; exact h2

/-- Every number starts with a push and runs to a state where a number may end. -/
theorem run_number {s : List Byte} (h : Number s) :
    ∃ b w s₀ s', s = b :: w ∧ startValue b = .push s₀ ∧ lexRun s₀ w = some s' ∧ s'.numEnd := by
  obtain ⟨m, i, f, x, hm, hi, hf, hx, rfl⟩ := h
  obtain ⟨b, w, s₀, s', h1, h2, h3, h4, h5, h6⟩ := run_int hi hf hx
  rcases hm with rfl | rfl
  · exact ⟨b, w, s₀, s', by simpa using h1, h4, h5, h6⟩
  · refine ⟨ch '-', b :: w, .minus, s', by simp [← h1], by decide, ?_, h6⟩
    rw [lexRun_go h3, h5]
    have : s₀ = .zero ∨ s₀ = .int := by
      simp only [delta] at h3; split at h3
      · cases h3; simp
      · simp only [goIf, h2, ite_true] at h3; cases h3; simp
    rcases this with rfl | rfl <;> decide

/-! ### and back -/

theorem inv_go {s : St} {b : Byte} {r : List Byte} {s' : St} (h : lexRun s (b :: r) = some s') :
    ∃ t, delta s b = .go t ∧ t ≠ .reject ∧ lexRun t r = some s' := by
  simp only [lexRun] at h
  split at h
  · cases h
  · rename_i t hne heq; exact ⟨t, heq, hne, h⟩
  · cases h

theorem goIf_inv {p : Prop} [Decidable p] {s t : St} (h : goIf p s = .go t) (ht : t ≠ .reject) :
    p ∧ s = t := by
  unfold goIf at h; split at h <;> cases h
  · exact ⟨by assumption, rfl⟩
  · exact absurd rfl ht

theorem endIf_inv {b : Byte} {t : St} (h : endIf b = .go t) : t = .reject := by
  unfold endIf at h; split at h <;> cases h; rfl

theorem inv_digits {w s'} (h : lexRun .expDigits w = some s') : ∀ b ∈ w, IsDigit b := by
  induction w with
  | nil => simp
  | cons b w ih =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    simp only [delta] at h1; split at h1
    · cases h1; intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · assumption
      · exact ih h3 c hc
    · exact absurd (endIf_inv h1) h2

theorem inv_exp {w s'} (h : lexRun .exp w = some s') (hs : s'.numEnd) :
    ∃ sg ds, Sign sg ∧ Digits ds ∧ w = sg ++ ds := by
  have dig : ∀ {s w}, (s = .exp ∨ s = .expSign) → lexRun s w = some s' → 
      (s = .exp → ∀ b r, w = b :: r → ¬ (b = ch '+' ∨ b = ch '-')) → Digits w := by
    intro s w hs' h hn
    cases w with
    | nil => simp only [lexRun, Option.some.injEq] at h; subst h; rcases hs' with rfl | rfl <;> cases hs
    | cons b w =>
      obtain ⟨t, h1, h2, h3⟩ := inv_go h
      have : IsDigit b ∧ St.expDigits = t := by
        rcases hs' with rfl | rfl
        · simp only [delta, hn rfl b w rfl, ite_false] at h1; exact goIf_inv h1 h2
        · exact goIf_inv h1 h2
      obtain ⟨hb, rfl⟩ := this
      refine ⟨by simp, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hb
      · exact inv_digits h3 c hc
  cases w with
  | nil => simp only [lexRun, Option.some.injEq] at h; subst h; cases hs
  | cons b w =>
    by_cases hb : b = ch '+' ∨ b = ch '-'
    · obtain ⟨t, h1, h2, h3⟩ := inv_go h
      simp only [delta, hb, ite_true] at h1; cases h1
      refine ⟨[b], w, ?_, dig (by simp) h3 (by simp), rfl⟩
      rcases hb with rfl | rfl <;> simp [Sign]
    · exact ⟨[], b :: w, by simp [Sign], dig (by simp) h (by rintro _ _ _ ⟨⟩; exact hb), rfl⟩

theorem inv_frac {w s'} (h : lexRun .frac w = some s') (hs : s'.numEnd) :
    ∃ ds x, (∀ b ∈ ds, IsDigit b) ∧ ExpPart x ∧ w = ds ++ x := by
  induction w with
  | nil => exact ⟨[], [], by simp, by simp [ExpPart], rfl⟩
  | cons b w ih =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    simp only [delta] at h1; split at h1
    · cases h1
      obtain ⟨ds, x, hd, hx, rfl⟩ := ih h3
      exact ⟨b :: ds, x, by simpa using ⟨by assumption, hd⟩, hx, rfl⟩
    · split at h1
      · cases h1
        obtain ⟨sg, ds, h4, h5, rfl⟩ := inv_exp h3 hs
        exact ⟨[], _, by simp, .inr ⟨b, sg, ds, by assumption, h4, h5, rfl⟩, rfl⟩
      · exact absurd (endIf_inv h1) h2

theorem inv_dot {w s'} (h : lexRun .dot w = some s') (hs : s'.numEnd) :
    ∃ ds x, Digits ds ∧ ExpPart x ∧ w = ds ++ x := by
  cases w with
  | nil => simp only [lexRun, Option.some.injEq] at h; subst h; cases hs
  | cons b w =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    obtain ⟨hb, rfl⟩ := goIf_inv h1 h2
    obtain ⟨ds, x, hd, hx, rfl⟩ := inv_frac h3 hs
    exact ⟨b :: ds, x, ⟨by simp, by simpa using ⟨hb, hd⟩⟩, hx, rfl⟩

theorem inv_zero {w s'} (h : lexRun .zero w = some s') (hs : s'.numEnd) :
    ∃ f x, FracPart f ∧ ExpPart x ∧ w = f ++ x := by
  cases w with
  | nil => exact ⟨[], [], by simp [FracPart], by simp [ExpPart], rfl⟩
  | cons b w =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    simp only [delta] at h1; split at h1
    · cases h1
      obtain ⟨ds, x, hd, hx, rfl⟩ := inv_dot h3 hs
      exact ⟨b :: ds, x, .inr ⟨ds, hd, by simp [*]⟩, hx, rfl⟩
    · split at h1
      · cases h1
        obtain ⟨sg, ds, h4, h5, rfl⟩ := inv_exp h3 hs
        exact ⟨[], _, by simp [FracPart], .inr ⟨b, sg, ds, by assumption, h4, h5, rfl⟩, rfl⟩
      · exact absurd (endIf_inv h1) h2

theorem inv_int {w s'} (h : lexRun .int w = some s') (hs : s'.numEnd) :
    ∃ ds f x, (∀ b ∈ ds, IsDigit b) ∧ FracPart f ∧ ExpPart x ∧ w = ds ++ f ++ x := by
  induction w with
  | nil => exact ⟨[], [], [], by simp, by simp [FracPart], by simp [ExpPart], rfl⟩
  | cons b w ih =>
    by_cases hb : IsDigit b
    · obtain ⟨t, h1, h2, h3⟩ := inv_go h
      simp only [delta, hb, ite_true] at h1; cases h1
      obtain ⟨ds, f, x, hd, hf, hx, rfl⟩ := ih h3
      exact ⟨b :: ds, f, x, by simpa using ⟨hb, hd⟩, hf, hx, rfl⟩
    · have : lexRun .zero (b :: w) = some s' := by
        rw [← h]; simp only [lexRun, delta, hb, ite_false]
      obtain ⟨f, x, hf, hx, e⟩ := inv_zero this hs
      exact ⟨[], f, x, by simp, hf, hx, by simpa using e⟩

theorem inv_first {b w s₀ s'} (hb : IsDigit b) (hs₀ : s₀ = if b = ch '0' then .zero else .int)
    (h : lexRun s₀ w = some s') (hs : s'.numEnd) :
    ∃ i f x, IntPart i ∧ FracPart f ∧ ExpPart x ∧ b :: w = i ++ f ++ x := by
  split at hs₀ <;> subst hs₀
  · obtain ⟨f, x, hf, hx, rfl⟩ := inv_zero h hs
    exact ⟨[b], f, x, ⟨⟨by simp, by simpa using hb⟩, by simp_all⟩, hf, hx, rfl⟩
  · obtain ⟨ds, f, x, hd, hf, hx, rfl⟩ := inv_int h hs
    exact ⟨b :: ds, f, x, ⟨⟨by simp, by simpa using ⟨hb, hd⟩⟩, by simp_all⟩, hf, hx, rfl⟩

/-- The states a number can start in. -/
def St.numStart : St → Bool
  | .minus | .zero | .int => true
  | _ => false

theorem inv_number {b w s₀ s'} (hp : startValue b = .push s₀) (hn : s₀.numStart)
    (h : lexRun s₀ w = some s') (hs : s'.numEnd) : Number (b :: w) := by
  have key : b = ch '-' ∧ s₀ = .minus ∨ IsDigit b ∧ s₀ = if b = ch '0' then .zero else .int := by
    revert hp hn; clear h; revert b; revert s₀; intro s₀ b
    unfold startValue
    repeat' split
    all_goals intro hp; cases hp
    all_goals first | (intro h; cases h; done) | skip
    all_goals intro _; simp_all
    decide
  rcases key with ⟨rfl, rfl⟩ | ⟨hb, hs₀⟩
  · cases w with
    | nil => simp only [lexRun, Option.some.injEq] at h; subst h; cases hs
    | cons b w =>
      obtain ⟨t, h1, h2, h3⟩ := inv_go h
      have : IsDigit b ∧ t = if b = ch '0' then .zero else .int := by
        simp only [delta] at h1; split at h1
        · cases h1; subst b; decide
        · obtain ⟨h4, rfl⟩ := goIf_inv h1 h2; exact ⟨h4, by simp [*]⟩
      obtain ⟨i, f, x, hi, hf, hx, e⟩ := inv_first this.1 this.2 h3 hs
      exact ⟨[ch '-'], i, f, x, by simp, hi, hf, hx, by simp [e]⟩
  · obtain ⟨i, f, x, hi, hf, hx, e⟩ := inv_first hb hs₀ h hs
    exact ⟨[], i, f, x, by simp, hi, hf, hx, by simpa using e⟩

/-! ## Strings -/

theorem str_delta (b : Byte) : delta .str b =
    if b.toNat = 0x22 then .stop else if b.toNat = 0x5C then .go .esc
    else if b.toNat < 0x20 then .go .reject else if b.toNat < 0x80 then .go .str
    else if b.toNat < 0xC2 then .go .reject else if b.toNat < 0xE0 then .go .more1
    else if b.toNat = 0xE0 then .go .moreE0 else if b.toNat = 0xED then .go .moreED
    else if b.toNat < 0xF0 then .go .more2 else if b.toNat = 0xF0 then .go .moreF0
    else if b.toNat < 0xF4 then .go .more3 else if b.toNat = 0xF4 then .go .moreF4
    else .go .reject := by
  revert b; decide

theorem cont_eq (b lo hi : Byte) (s : St) :
    cont b lo hi s = if lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat then .go s else .go .reject := rfl

theorem toNat_byte {n : Nat} (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem cont_go {n lo hi : Nat} {s : St} (h1 : lo ≤ n) (h2 : n ≤ hi) (h3 : hi < 256) :
    cont (.ofNat 8 n) (.ofNat 8 lo) (.ofNat 8 hi) s = .go s := by
  rw [cont_eq, toNat_byte (by omega), toNat_byte (by omega), toNat_byte (by omega), ite_eq_left ⟨h1, h2⟩]

theorem run_utf8 {c : Nat} (hs : IsScalar c) (h1 : 0x20 ≤ c) (h2 : c ≠ 0x22) (h3 : c ≠ 0x5C) :
    lexRun .str (utf8 c) = some .str := by
  unfold IsScalar at hs
  have m1 : ∀ n, 0x80 ≤ n → n ≤ 0xBF → delta .more1 (.ofNat 8 n) = .go .str :=
    fun n a b => cont_go a b (by decide)
  have m2 : ∀ n, 0x80 ≤ n → n ≤ 0xBF → delta .more2 (.ofNat 8 n) = .go .more1 :=
    fun n a b => cont_go a b (by decide)
  unfold utf8
  split
  · rw [lexRun_go (s' := .str) _ (by decide)]; · rfl
    rw [str_delta, toNat_byte (by omega)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  split
  · rw [lexRun_go (s' := .more1) _ (by decide), lexRun_go (m1 _ (by omega) (by omega)) (by decide)]
    · rfl
    rw [str_delta, toNat_byte (by omega)]
    iterate 5 rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega)]
  split
  · have last : ∀ s, delta s (.ofNat 8 (0x80 + c / 64 % 64)) = .go .more1 → s ≠ .reject →
        delta .str (.ofNat 8 (0xE0 + c / 4096)) = .go s →
        lexRun .str [.ofNat 8 (0xE0 + c / 4096), .ofNat 8 (0x80 + c / 64 % 64),
          .ofNat 8 (0x80 + c % 64)] = some .str := by
      intro s hd hs hl
      rw [lexRun_go hl hs, lexRun_go hd (by decide), lexRun_go (m1 _ (by omega) (by omega)) (by decide)]
      rfl
    have lead : delta .str (.ofNat 8 (0xE0 + c / 4096)) =
        if c / 4096 = 0 then .go .moreE0 else if c / 4096 = 13 then .go .moreED else .go .more2 := by
      rw [str_delta, toNat_byte (by omega)]
      iterate 6 rw [ite_eq_right (by omega)]
      by_cases h : c / 4096 = 0
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
        by_cases h : c / 4096 = 13
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_left (by omega)]
    by_cases h : c / 4096 = 0
    · exact last .moreE0 (cont_go (lo := 0xA0) (hi := 0xBF) (by omega) (by omega) (by decide)) (by decide) (by rw [lead, ite_eq_left h])
    · by_cases h' : c / 4096 = 13
      · exact last .moreED (cont_go (lo := 0x80) (hi := 0x9F) (by omega) (by omega) (by decide)) (by decide)
          (by rw [lead, ite_eq_right h, ite_eq_left h'])
      · exact last .more2 (m2 _ (by omega) (by omega)) (by decide) (by rw [lead, ite_eq_right h, ite_eq_right h'])
  · have last : ∀ s, delta s (.ofNat 8 (0x80 + c / 4096 % 64)) = .go .more2 → s ≠ .reject →
        delta .str (.ofNat 8 (0xF0 + c / 262144)) = .go s →
        lexRun .str [.ofNat 8 (0xF0 + c / 262144), .ofNat 8 (0x80 + c / 4096 % 64),
          .ofNat 8 (0x80 + c / 64 % 64), .ofNat 8 (0x80 + c % 64)] = some .str := by
      intro s hd hs hl
      rw [lexRun_go hl hs, lexRun_go hd (by decide), lexRun_go (m2 _ (by omega) (by omega)) (by decide),
        lexRun_go (m1 _ (by omega) (by omega)) (by decide)]
      rfl
    have lead : delta .str (.ofNat 8 (0xF0 + c / 262144)) =
        if c / 262144 = 0 then .go .moreF0 else if c / 262144 < 4 then .go .more3 else .go .moreF4 := by
      rw [str_delta, toNat_byte (by omega)]
      iterate 9 rw [ite_eq_right (by omega)]
      by_cases h : c / 262144 = 0
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
        by_cases h : c / 262144 < 4
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_left (by omega)]
    by_cases h : c / 262144 = 0
    · exact last .moreF0 (cont_go (lo := 0x90) (hi := 0xBF) (by omega) (by omega) (by decide)) (by decide) (by rw [lead, ite_eq_left h])
    · by_cases h' : c / 262144 < 4
      · exact last .more3 (cont_go (lo := 0x80) (hi := 0xBF) (by omega) (by omega) (by decide)) (by decide)
          (by rw [lead, ite_eq_right h, ite_eq_left h'])
      · exact last .moreF4 (cont_go (lo := 0x80) (hi := 0x8F) (by omega) (by omega) (by decide)) (by decide)
          (by rw [lead, ite_eq_right h, ite_eq_right h'])

/-! ### Hex digits -/

/-- Value of a hex digit, or 99. -/
def hv (b : Byte) : Nat := (hexVal b).getD 99

theorem hexVal_eq : ∀ b, hexVal b = if IsHex b then some (hv b) else none := by decide
theorem hv_lt : ∀ b, IsHex b → hv b < 16 := by decide
theorem hv_D : ∀ b, (b = ch 'D' ∨ b = ch 'd') ↔ hv b = 13 := by decide
theorem hv_low : ∀ b, (ch '0' ≤ b ∧ b ≤ ch '7') ↔ hv b < 8 := by decide
theorem hv_mid : ∀ b, (b = ch '8' ∨ b = ch '9' ∨ b = ch 'A' ∨ b = ch 'B' ∨ b = ch 'a' ∨ b = ch 'b') ↔
    8 ≤ hv b ∧ hv b < 12 := by decide
theorem hv_high : ∀ b, (ch 'C' ≤ b ∧ b ≤ ch 'F' ∨ ch 'c' ≤ b ∧ b ≤ ch 'f') ↔ 12 ≤ hv b ∧ hv b < 16 := by decide
theorem isHex_of_hv : ∀ b, hv b < 16 → IsHex b := by decide

theorem hex4_eq {a b c d : Byte} {n : Nat} : hex4 a b c d = some n ↔
    IsHex a ∧ IsHex b ∧ IsHex c ∧ IsHex d ∧ n = 4096 * hv a + 256 * hv b + 16 * hv c + hv d := by
  unfold hex4
  rw [hexVal_eq a, hexVal_eq b, hexVal_eq c, hexVal_eq d]
  by_cases ha : IsHex a <;> by_cases hb : IsHex b <;> by_cases hc : IsHex c <;> by_cases hd : IsHex d <;>
    simp [ha, hb, hc, hd, eq_comm]

theorem goIf_pos {p : Prop} [Decidable p] {s : St} (h : p) : goIf p s = .go s := ite_eq_left h

/-- Step over a byte that satisfies the state's only condition. -/
theorem run_if (s : St) {s' : St} {p : Prop} [Decidable p] {b : Byte} {r : List Byte} (hp : p)
    (h : delta s b = goIf p s') (hs : s' ≠ .reject) : lexRun s (b :: r) = lexRun s' r :=
  lexRun_go (h.trans (goIf_pos hp)) hs

theorem run_unicode {a b c d : Byte} {n : Nat} (h : hex4 a b c d = some n) (hs : IsScalar n)
    (s : List Byte) : lexRun .str (ch '\\' :: ch 'u' :: a :: b :: c :: d :: s) = lexRun .str s := by
  obtain ⟨ha, hb, hc, hd, rfl⟩ := hex4_eq.mp h
  have := hv_lt a ha; have := hv_lt b hb; have := hv_lt c hc; have := hv_lt d hd
  rw [lexRun_go (s' := .esc) (by decide) (by decide), lexRun_go (s' := .hexFirst) (by decide) (by decide)]
  have tail : lexRun .hex2 (c :: d :: s) = lexRun .str s := by
    rw [run_if .hex2 hc rfl (by decide), run_if .hex1 hd rfl (by decide)]
  by_cases h' : hv a = 13
  · have hb' : hv b < 8 := by unfold IsScalar at hs; omega
    rw [lexRun_go (s := .hexFirst) (s' := .hexD) (ite_eq_left ((hv_D a).mpr h')) (by decide),
      lexRun_go (s := .hexD) (s' := .hex2) (ite_eq_left ((hv_low b).mpr hb')) (by decide), tail]
  · rw [lexRun_go (s := .hexFirst) (s' := .hex3) _ (by decide), run_if .hex3 hb rfl (by decide), tail]
    exact (ite_eq_right (fun e => h' ((hv_D a).mp e))).trans (goIf_pos ha)

theorem run_pair {a b c d a' b' c' d' : Byte} {hi lo : Nat} (h : hex4 a b c d = some hi)
    (h1 : 0xD800 ≤ hi) (h2 : hi < 0xDC00) (h' : hex4 a' b' c' d' = some lo) (h3 : 0xDC00 ≤ lo)
    (h4 : lo < 0xE000) (s : List Byte) :
    lexRun .str (ch '\\' :: ch 'u' :: a :: b :: c :: d :: ch '\\' :: ch 'u' :: a' :: b' :: c' :: d' :: s) =
      lexRun .str s := by
  obtain ⟨ha, hb, hc, hd, rfl⟩ := hex4_eq.mp h
  obtain ⟨ha', hb', hc', hd', rfl⟩ := hex4_eq.mp h'
  have := hv_lt a ha; have := hv_lt b hb; have := hv_lt c hc; have := hv_lt d hd
  have := hv_lt a' ha'; have := hv_lt b' hb'; have := hv_lt c' hc'; have := hv_lt d' hd'
  have h5 : hv a = 13 := by omega
  have h6 : 8 ≤ hv b ∧ hv b < 12 := by omega
  have h7 : hv a' = 13 := by omega
  have h8 : 12 ≤ hv b' ∧ hv b' < 16 := by omega
  rw [lexRun_go (s' := .esc) (by decide) (by decide), lexRun_go (s' := .hexFirst) (by decide) (by decide),
    lexRun_go (s := .hexFirst) (s' := .hexD) (ite_eq_left ((hv_D a).mpr h5)) (by decide),
    lexRun_go (s := .hexD) (s' := .high2) _ (by decide), run_if .high2 hc rfl (by decide),
    run_if .high1 hd rfl (by decide), lexRun_go (s := .lowSlash) (s' := .lowU) (by decide) (by decide),
    lexRun_go (s' := .lowD) (by decide) (by decide),
    run_if .lowD ((hv_D a').mpr h7) rfl (by decide), run_if .lowX ((hv_high b').mpr h8) rfl (by decide),
    run_if .hex2 hc' rfl (by decide), run_if .hex1 hd' rfl (by decide)]
  exact (ite_eq_right (fun e => by have := (hv_low b).mp e; omega)).trans (goIf_pos ((hv_mid b).mpr h6))

theorem run_escape : ∀ e, simpleEscape e ≠ none → delta .esc e = .go .str := by decide

/-- Every valid string body returns the automaton to the string state. -/
theorem run_chars {s d : List Byte} (h : Chars s d) : lexRun .str s = some .str := by
  induction h with
  | nil => rfl
  | plain h1 h2 h3 h4 _ ih => rw [lexRun_append, run_utf8 h1 h2 h3 h4]; exact ih
  | escape h _ ih =>
    rw [lexRun_go (s' := .esc) (by decide) (by decide),
      lexRun_go (run_escape _ (by rw [h]; simp)) (by decide), ih]
  | unicode h hs _ ih => rw [run_unicode h hs, ih]
  | pair h h1 h2 h' h3 h4 _ ih => rw [run_pair h h1 h2 h' h3 h4, ih]

/-! ### and back -/

theorem cont_inv {b lo hi : Byte} {s t : St} (h : cont b lo hi s = .go t) (ht : t ≠ .reject) :
    lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat ∧ s = t := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := goIf_inv h ht; exact ⟨h1, h2, h3⟩

theorem byte_eq {b : Byte} {n : Nat} (h : b.toNat = n) : BitVec.ofNat 8 n = b := by
  subst h; simp

theorem next_byte {s : St} {w : List Byte} (h : lexRun s w = some .str) (hs : s ≠ .str) :
    ∃ b r t, w = b :: r ∧ delta s b = .go t ∧ t ≠ .reject ∧ lexRun t r = some .str := by
  cases w with
  | nil => simp only [lexRun, Option.some.injEq] at h; exact absurd h hs
  | cons b r => obtain ⟨t, h⟩ := inv_go h; exact ⟨b, r, t, rfl, h⟩

theorem next_hex {s s' : St} {w : List Byte} (hd : ∀ b, delta s b = goIf (IsHex b) s') (hs : s ≠ .str)
    (h : lexRun s w = some .str) : ∃ b r, w = b :: r ∧ IsHex b ∧ lexRun s' r = some .str := by
  obtain ⟨b, r, t, rfl, h1, h2, h3⟩ := next_byte h hs
  obtain ⟨hb, rfl⟩ := goIf_inv (hd b ▸ h1) h2
  exact ⟨b, r, rfl, hb, h3⟩

private theorem inv_plain {c : Nat} {w r : List Byte} (hw : w = utf8 c ++ r) (hs : IsScalar c)
    (h1 : 0x20 ≤ c) (h2 : c ≠ 0x22) (h3 : c ≠ 0x5C) (hr : ∃ d, Chars r d) : ∃ d, Chars w d := by
  obtain ⟨d, hd⟩ := hr; subst hw; exact ⟨_, Chars.plain hs h1 h2 h3 hd⟩

/-- `P` holds of the next state if the action is a plain step. -/
def Act.OnGo (P : St → Prop) : Act → Prop
  | .go t => P t
  | _ => True

instance {P : St → Prop} [DecidablePred P] : (a : Act) → Decidable (a.OnGo P)
  | .go t => inferInstanceAs (Decidable (P t))
  | .push _ | .stop | .stopBefore | .close | .colon | .comma => isTrue trivial

theorem str_cases {b : Byte} {t : St} (h : delta .str b = .go t) (ht : t ≠ .reject) :
    (b = ch '\\' ∧ t = .esc) ∨
    (0x20 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat ≠ 0x22 ∧ b.toNat ≠ 0x5C ∧ t = .str) ∨
    (0xC2 ≤ b.toNat ∧ b.toNat < 0xE0 ∧ t = .more1) ∨ (b.toNat = 0xE0 ∧ t = .moreE0) ∨
    (b.toNat = 0xED ∧ t = .moreED) ∨
    (0xE0 < b.toNat ∧ b.toNat < 0xF0 ∧ b.toNat ≠ 0xED ∧ t = .more2) ∨ (b.toNat = 0xF0 ∧ t = .moreF0) ∨
    (0xF0 < b.toNat ∧ b.toNat < 0xF4 ∧ t = .more3) ∨ (b.toNat = 0xF4 ∧ t = .moreF4) := by
  have key : ∀ b, (delta .str b).OnGo fun t => t = .reject ∨ ((b = ch '\\' ∧ t = .esc) ∨
    (0x20 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat ≠ 0x22 ∧ b.toNat ≠ 0x5C ∧ t = .str) ∨
    (0xC2 ≤ b.toNat ∧ b.toNat < 0xE0 ∧ t = .more1) ∨ (b.toNat = 0xE0 ∧ t = .moreE0) ∨
    (b.toNat = 0xED ∧ t = .moreED) ∨
    (0xE0 < b.toNat ∧ b.toNat < 0xF0 ∧ b.toNat ≠ 0xED ∧ t = .more2) ∨ (b.toNat = 0xF0 ∧ t = .moreF0) ∨
    (0xF0 < b.toNat ∧ b.toNat < 0xF4 ∧ t = .more3) ∨ (b.toNat = 0xF4 ∧ t = .moreF4)) := by decide
  have := key b
  rw [h] at this
  exact this.resolve_left ht

theorem esc_delta (b : Byte) : delta .esc b =
    if b = ch 'u' then .go .hexFirst else goIf (simpleEscape b ≠ none) .str := rfl
theorem hexFirst_delta (b : Byte) : delta .hexFirst b =
    if b = ch 'D' ∨ b = ch 'd' then .go .hexD else goIf (IsHex b) .hex3 := rfl
theorem hexD_delta (b : Byte) : delta .hexD b =
    if ch '0' ≤ b ∧ b ≤ ch '7' then .go .hex2
    else goIf (b = ch '8' ∨ b = ch '9' ∨ b = ch 'A' ∨ b = ch 'B' ∨ b = ch 'a' ∨ b = ch 'b') .high2 := rfl

theorem inv_chars {w : List Byte} (h : lexRun .str w = some .str) : ∃ d, Chars w d := by
  generalize hn : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨[], .nil⟩
    | cons b₀ r₀ =>
      simp only [List.length_cons] at hn
      obtain ⟨t, h1, h2, h3⟩ := inv_go h
      have lt := b₀.isLt
      -- the last continuation byte
      have m1 : ∀ {r}, lexRun .more1 r = some .str → ∃ b r', r = b :: r' ∧
          0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF ∧ lexRun .str r' = some .str := by
        intro r hr
        obtain ⟨b, r', t, rfl, a, b', c⟩ := next_byte hr (by decide)
        obtain ⟨x, y, rfl⟩ := cont_inv a b'; exact ⟨b, r', rfl, x, y, c⟩
      have m2 : ∀ {r}, lexRun .more2 r = some .str → ∃ b r', r = b :: r' ∧
          0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF ∧ lexRun .more1 r' = some .str := by
        intro r hr
        obtain ⟨b, r', t, rfl, a, b', c⟩ := next_byte hr (by decide)
        obtain ⟨x, y, rfl⟩ := cont_inv a b'; exact ⟨b, r', rfl, x, y, c⟩
      -- three-byte and four-byte sequences, given the range of the second byte
      have three : ∀ s lo hi, (∀ b, delta s b = cont b lo hi .more1) → s ≠ .str → lexRun s r₀ = some .str →
          0xE0 ≤ b₀.toNat → b₀.toNat < 0xF0 → 0x80 ≤ lo.toNat → hi.toNat ≤ 0xBF →
          (b₀.toNat = 0xE0 → 0xA0 ≤ lo.toNat) → (b₀.toNat = 0xED → hi.toNat ≤ 0x9F) →
          ∃ d, Chars (b₀ :: r₀) d := by
        intro s lo hi hd hs hr g1 g2 g3 g4 g5 g6
        obtain ⟨b₁, r₁, t, rfl, a, b, c⟩ := next_byte hr hs
        obtain ⟨x, y, rfl⟩ := cont_inv (hd _ ▸ a) b
        obtain ⟨b₂, r₂, rfl, u, v, e⟩ := m1 c
        simp only [List.length_cons] at hn
        refine inv_plain (c := (b₀.toNat - 0xE0) * 4096 + (b₁.toNat - 0x80) * 64 + (b₂.toNat - 0x80)) (r := r₂)
          ?_ ?_ (by omega) (by omega) (by omega) (ih _ (by omega) e rfl)
        · unfold utf8
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            byte_eq (b := b₀) (by omega), byte_eq (b := b₁) (by omega), byte_eq (b := b₂) (by omega)]
          rfl
        · unfold IsScalar; omega
      have four : ∀ s lo hi, (∀ b, delta s b = cont b lo hi .more2) → s ≠ .str → lexRun s r₀ = some .str →
          0xF0 ≤ b₀.toNat → b₀.toNat ≤ 0xF4 → 0x80 ≤ lo.toNat → hi.toNat ≤ 0xBF →
          (b₀.toNat = 0xF0 → 0x90 ≤ lo.toNat) → (b₀.toNat = 0xF4 → hi.toNat ≤ 0x8F) →
          ∃ d, Chars (b₀ :: r₀) d := by
        intro s lo hi hd hs hr g1 g2 g3 g4 g5 g6
        obtain ⟨b₁, r₁, t, rfl, a, b, c⟩ := next_byte hr hs
        obtain ⟨x, y, rfl⟩ := cont_inv (hd _ ▸ a) b
        obtain ⟨b₂, r₂, rfl, u, v, e⟩ := m2 c
        obtain ⟨b₃, r₃, rfl, u', v', e'⟩ := m1 e
        simp only [List.length_cons] at hn
        refine inv_plain (c := (b₀.toNat - 0xF0) * 262144 + (b₁.toNat - 0x80) * 4096 +
            (b₂.toNat - 0x80) * 64 + (b₃.toNat - 0x80)) (r := r₃)
          ?_ ?_ (by omega) (by omega) (by omega) (ih _ (by omega) e' rfl)
        · unfold utf8
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            byte_eq (b := b₀) (by omega), byte_eq (b := b₁) (by omega), byte_eq (b := b₂) (by omega),
            byte_eq (b := b₃) (by omega)]
          rfl
        · unfold IsScalar; omega
      rcases str_cases h1 h2 with ⟨rfl, rfl⟩ | ⟨g1, g2, g3, g4, rfl⟩ | ⟨g1, g2, rfl⟩ | ⟨g1, rfl⟩ | ⟨g1, rfl⟩ |
        ⟨g1, g2, g3, rfl⟩ | ⟨g1, rfl⟩ | ⟨g1, g2, rfl⟩ | ⟨g1, rfl⟩
      · -- escapes
        obtain ⟨e, r, t, rfl, h1, h2, h4⟩ := next_byte h3 (by decide)
        clear h3; rename lexRun t r = _ => h3
        simp only [List.length_cons] at hn
        rw [esc_delta] at h1; split at h1
        · cases h1; subst e
          obtain ⟨a, r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
          simp only [List.length_cons] at hn
          -- digits three and four, then the rest
          have last2 : ∀ {r}, lexRun .hex2 r = some .str → ∃ c d r', r = c :: d :: r' ∧ IsHex c ∧ IsHex d ∧
              lexRun .str r' = some .str := by
            intro r hr
            obtain ⟨c, r, rfl, hc, hr⟩ := next_hex (fun _ => rfl) (by decide) hr
            obtain ⟨d, r, rfl, hd, hr⟩ := next_hex (fun _ => rfl) (by decide) hr
            exact ⟨c, d, r, rfl, hc, hd, hr⟩
          rw [hexFirst_delta] at h1; split at h1
          · cases h1
            have ha := (hv_D a).mp (by assumption)
            obtain ⟨b, r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
            simp only [List.length_cons] at hn
            rw [hexD_delta] at h1; split at h1
            · cases h1
              have hb := (hv_low b).mp (by assumption)
              obtain ⟨c, d, r, rfl, hc, hd, hr⟩ := last2 h3
              simp only [List.length_cons] at hn
              obtain ⟨x, hx⟩ := ih _ (by omega) hr rfl
              have := hv_lt c hc; have := hv_lt d hd
              exact ⟨_, .unicode (hex4_eq.mpr ⟨isHex_of_hv a (by omega), isHex_of_hv b (by omega), hc, hd, rfl⟩)
                (by unfold IsScalar; omega) hx⟩
            · obtain ⟨hb, rfl⟩ := goIf_inv h1 h2
              have hb := (hv_mid b).mp hb
              obtain ⟨c, r, rfl, hc, h3⟩ := next_hex (fun _ => rfl) (by decide) h3
              obtain ⟨d, r, rfl, hd, h3⟩ := next_hex (fun _ => rfl) (by decide) h3
              obtain ⟨_, r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
              obtain ⟨rfl, rfl⟩ := goIf_inv h1 h2
              obtain ⟨_, r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
              obtain ⟨rfl, rfl⟩ := goIf_inv h1 h2
              obtain ⟨a', r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
              obtain ⟨ha', rfl⟩ := goIf_inv h1 h2
              have ha' := (hv_D a').mp ha'
              obtain ⟨b', r, t, rfl, h1, h2, h3⟩ := next_byte h3 (by decide)
              obtain ⟨hb', rfl⟩ := goIf_inv h1 h2
              have hb' := (hv_high b').mp hb'
              obtain ⟨c', d', r, rfl, hc', hd', hr⟩ := last2 h3
              simp only [List.length_cons] at hn
              obtain ⟨x, hx⟩ := ih _ (by omega) hr rfl
              have := hv_lt c hc; have := hv_lt d hd
              have := hv_lt c' hc'; have := hv_lt d' hd'
              exact ⟨_, .pair (hex4_eq.mpr ⟨isHex_of_hv a (by omega), isHex_of_hv b (by omega), hc, hd, rfl⟩)
                (by omega) (by omega)
                (hex4_eq.mpr ⟨isHex_of_hv a' (by omega), isHex_of_hv b' (by omega), hc', hd', rfl⟩)
                (by omega) (by omega) hx⟩
          · obtain ⟨ha, rfl⟩ := goIf_inv h1 h2
            have ha' : hv a ≠ 13 := fun e => by
              have := (hv_D a).mpr e; contradiction
            obtain ⟨b, r, rfl, hb, h3⟩ := next_hex (fun _ => rfl) (by decide) h3
            obtain ⟨c, d, r, rfl, hc, hd, hr⟩ := last2 h3
            simp only [List.length_cons] at hn
            obtain ⟨x, hx⟩ := ih _ (by omega) hr rfl
            have := hv_lt a ha; have := hv_lt b hb; have := hv_lt c hc; have := hv_lt d hd
            exact ⟨_, .unicode (hex4_eq.mpr ⟨ha, hb, hc, hd, rfl⟩) (by unfold IsScalar; omega) hx⟩
        · obtain ⟨he, rfl⟩ := goIf_inv h1 h2
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp he
          obtain ⟨x, hx⟩ := ih _ (by omega) h3 rfl
          exact ⟨_, .escape hv hx⟩
      · refine inv_plain (c := b₀.toNat) (r := r₀) ?_ (by unfold IsScalar; omega) (by omega) (by omega)
          (by omega) (ih _ (by omega) h3 rfl)
        unfold utf8; rw [ite_eq_left (by omega), byte_eq rfl]; rfl
      · obtain ⟨b₁, r₁, rfl, u, v, e⟩ := m1 h3
        simp only [List.length_cons] at hn
        refine inv_plain (c := (b₀.toNat - 0xC0) * 64 + (b₁.toNat - 0x80)) (r := r₁)
          ?_ ?_ (by omega) (by omega) (by omega) (ih _ (by omega) e rfl)
        · unfold utf8
          rw [ite_eq_right (by omega), ite_eq_left (by omega), byte_eq (b := b₀) (by omega),
            byte_eq (b := b₁) (by omega)]
          rfl
        · unfold IsScalar; omega
      · exact three _ 0xA0 0xBF (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (fun _ => by decide) (by omega)
      · exact three _ 0x80 0x9F (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (by omega) (fun _ => by decide)
      · exact three _ 0x80 0xBF (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (by omega) (by omega)
      · exact four _ 0x90 0xBF (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (fun _ => by decide) (by omega)
      · exact four _ 0x80 0xBF (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (by omega) (by omega)
      · exact four _ 0x80 0x8F (fun _ => rfl) (by decide) h3 (by omega) (by omega) (by decide)
          (by decide) (by omega) (fun _ => by decide)

end VJson
