import VJson.Dup
import VJson.Outcome

/-! Facts about keys (untrusted, proven): how many there can be, how long they
    are together, and how repeats show up in sorted order. -/

namespace VJson

theorem After.unique {src : List Byte} {t : List Entry} {i j j' : Nat} (h : After src t i j) (h' : After src t i j') : j = j' := by
  obtain ⟨e, h1, h2, h3⟩ := h; obtain ⟨e', h1', h2', h3'⟩ := h'
  rw [h1, Option.some.injEq] at h1'; subst h1'
  by_cases hb : IsBox src e
  · rw [h2 hb, h2' hb]
  · rw [h3 hb, h3' hb]

theorem Keys.le {src : List Byte} {t : List Entry} {i j : Nat} {ks : List Nat} (h : Keys src t i j ks) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => omega

theorem Keys.unique {src : List Byte} {t : List Entry} {i j : Nat} {ks ks' : List Nat} (h : Keys src t i j ks) (h' : Keys src t i j ks') : ks = ks' := by
  induction h generalizing ks' with
  | nil => cases h' with
    | nil => rfl
    | cons _ h1 h2 => have := h2.le; omega
  | cons a h1 h2 ih => cases h' with
    | nil => have := h2.le; omega
    | cons a' h1' h2' => cases a.unique a'; rw [ih h2']

theorem Keys.length {src : List Byte} {t : List Entry} {i j : Nat} {ks : List Nat} (h : Keys src t i j ks) : i + 2 * ks.length ≤ j := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp only [List.length_cons]; omega

theorem ObjectKeys.unique {src : List Byte} {t : List Entry} {j : Nat} {ks ks' : List Nat} (h : ObjectKeys src t j ks) (h' : ObjectKeys src t j ks') : ks = ks' := by
  obtain ⟨o, h1, _, h2⟩ := h; obtain ⟨o', h1', _, h2'⟩ := h'
  rw [h1, Option.some.injEq] at h1'; subst h1'; exact h2.unique h2'

theorem Keys.append {src : List Byte} {t : List Entry} {i m j : Nat} {ks ks' : List Nat} (h : Keys src t i m ks) (h' : Keys src t m j ks') :
    Keys src t i j (ks ++ ks') := by
  induction h with
  | nil => exact h'
  | cons a b _ ih => exact .cons a b (ih h')

/-- Keys come in order, inside their object. -/
theorem Keys.sorted {src : List Byte} {t : List Entry} {i j : Nat} {ks : List Nat} (h : Keys src t i j ks) :
    ks.Pairwise (· < ·) ∧ ∀ x ∈ ks, i ≤ x ∧ x < j ∧ x + 1 < t.length := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons i m j ks a b h ih =>
    have hle := h.le
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => by have := (ih.2 x hx).1; omega, ih.1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨e, he, _⟩ := a
      exact ⟨Nat.le_refl _, by omega, (List.getElem?_eq_some_iff.mp he).1⟩
    · have := ih.2 x hx; omega

/-- Entry `i`. -/
def ent (t : List Entry) (i : Nat) : Entry := t[i]?.getD ⟨0, 0⟩

theorem ent_some {t : List Entry} {i : Nat} {e : Entry} (h : t[i]? = some e) : ent t i = e := by simp [ent, h]
theorem ent_get {t : List Entry} {i : Nat} (h : i < t.length) : t[i]? = some (ent t i) := by simp [ent, List.getElem?_eq_getElem h]

theorem Keys.strings {src : List Byte} {t : List Entry} {i j : Nat} {ks : List Nat} (h : Keys src t i j ks) (hp : Pairs src t i j) :
    ∀ x ∈ ks, IsString src (ent t x) := by
  induction h with
  | nil => simp
  | cons a b h ih =>
    cases hp with
    | nil => have := h.le; omega
    | cons h1 h2 a' _ hp =>
      cases a.unique a'
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ent_some h1]; exact h2
      · exact ih hp x hx

/-- The keys of an object in a document's tape are strings the check can handle. -/
theorem ObjectKeys.ok {src : List Byte} {t : List Entry} (w : WellFormed src t) {j : Nat} {ks : List Nat} (h : ObjectKeys src t j ks) :
    ∀ e ∈ ks.map (ent t), KeyOK src e := by
  obtain ⟨o, h1, h2, h3⟩ := h
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hs := h3.strings (w.objects j o h1 h2) x hx
  have hb := h3.sorted.2 x hx
  have hg := ent_get (t := t) (i := x) (by omega)
  have hst := start_ge w _ _ hg
  cases w.entries _ _ hg with
  | box a _ _ => exact absurd a (not_box hs (by decide) (by decide))
  | string _ a b c _ => obtain ⟨d, c⟩ := c; obtain ⟨cs, c, _⟩ := chars_pts c; exact ⟨a, b, by omega, cs, c⟩
  | literal a _ _ _ => simp only [IsString] at hs; rw [hs] at a; simp at a
  | number a _ _ _ =>
    simp only [IsString] at hs; rw [hs] at a
    rcases a with a | ⟨b, a, a'⟩
    · simp at a
    · simp only [Option.some.injEq] at a; subst a; exact absurd a' (by decide)

theorem start_lt {src : List Byte} {t : List Entry} (w : WellFormed src t) {i j : Nat} (h : i < j) (hj : j < t.length) : (ent t i).start < (ent t j).start := by
  have := (List.pairwise_iff_getElem.mp w.ordered i j (by omega) hj h).1
  simpa [ent, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show i < t.length by omega)] using this

theorem start_lt_iff {src : List Byte} {t : List Entry} (w : WellFormed src t) {i j : Nat} (hi : i < t.length) (hj : j < t.length) :
    (ent t i).start < (ent t j).start ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with h' | rfl | h'
    · exact h'
    · omega
    · have := start_lt w h' hi; omega
  · exact fun h => start_lt w h hj

/-- `n` is where a key starts that repeats an earlier one among `es`. -/
def RepeatAt (src : List Byte) (es : List Entry) (n : Nat) : Prop :=
  ∃ x ∈ es, ∃ y ∈ es, pts src x = pts src y ∧ x.start < y.start ∧ n = y.start

theorem repeats_iff {src : List Byte} {t : List Entry} (w : WellFormed src t) {j : Nat} {ks : List Nat} (h : ObjectKeys src t j ks) {i : Nat} (hi : i ∈ ks) :
    Repeats src t j i ↔ RepeatAt src (ks.map (ent t)) (ent t i).start := by
  have ok := h.ok w
  have hs : ∀ x ∈ ks, x < t.length := by obtain ⟨o, _, _, h3⟩ := h; intro x hx; have := h3.sorted.2 x hx; omega
  constructor
  · rintro ⟨ks', i', a, b, h', h1, _, h2, ha, hb, hsame⟩
    cases h.unique h'
    have ea := ent_some ha; have eb := ent_some hb
    subst ea; subst eb
    have m1 : ent t i' ∈ ks.map (ent t) := List.mem_map_of_mem h1
    have m2 : ent t i ∈ ks.map (ent t) := List.mem_map_of_mem hi
    exact ⟨_, m1, _, m2, (sameText_iff (ok _ m1) (ok _ m2)).mp hsame, start_lt w h2 (hs i hi), rfl⟩
  · rintro ⟨x, hx, y, hy, e, hlt, hn⟩
    obtain ⟨i', h1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i'', h2, rfl⟩ := List.mem_map.mp hy
    have : i'' = i := by
      rcases Nat.lt_trichotomy i'' i with h | h | h
      · have := start_lt w h (hs i hi); omega
      · exact h
      · have := start_lt w h (hs i'' h2); omega
    subst this
    exact ⟨ks, i', _, _, h, h1, h2, (start_lt_iff w (hs i' h1) (hs i'' h2)).mp hlt, ent_get (hs i' h1), ent_get (hs i'' h2), (sameText_iff (ok _ hx) (ok _ hy)).mpr e⟩

theorem not_repeats {src : List Byte} {t : List Entry} {j i : Nat} (h : Repeats src t j i) : ∃ ks, ObjectKeys src t j ks ∧ i ∈ ks := by
  obtain ⟨ks, _, _, _, h, _, hi, _⟩ := h; exact ⟨ks, h, hi⟩

/-- The least repeated start in a sorted arrangement of the keys. 0 if there is none. -/
noncomputable def firstRepeat (src : List Byte) : List Entry → Nat
  | [] => 0
  | a :: l => leastRepeat src 0 a l

/-- **Sorting and looking at neighbours finds the first repeat**, or shows that there is none. -/
theorem firstRepeat_spec {src : List Byte} {t : List Entry} (w : WellFormed src t) {j : Nat} {ks : List Nat} (h : ObjectKeys src t j ks) {l : List Entry}
    (hp : l.Perm (ks.map (ent t))) (hs : l.Pairwise (fun a b => keyLe src a b = true)) :
    (firstRepeat src l = 0 ∧ ∀ i, ¬ Repeats src t j i) ∨
    (∃ i, Repeats src t j i ∧ firstRepeat src l = (ent t i).start ∧ i < t.length ∧ ∀ i' < i, ¬ Repeats src t j i') := by
  have ok := h.ok w
  have hk : ∀ x ∈ ks, x < t.length := by obtain ⟨o, _, _, h3⟩ := h; intro x hx; have := h3.sorted.2 x hx; omega
  -- no two keys start at the same place
  have hd : l.Pairwise (fun a b => a.start ≠ b.start) := by
    refine (hp.pairwise_iff (fun {a b} h => Ne.symm h)).mpr ?_
    obtain ⟨o, _, _, h3⟩ := h
    refine List.pairwise_map.mpr (h3.sorted.1.imp_of_mem fun {a b} ha hb hab => ?_)
    have := start_lt w hab (hk b hb); omega
  have least : Least (RepeatAt src (ks.map (ent t))) (firstRepeat src l) := by
    cases l with
    | nil =>
      refine .inl ⟨rfl, ?_⟩
      rintro n ⟨x, hx, _⟩
      have := hp.mem_iff.mpr hx; simp at this
    | cons a l =>
      have base : Least (fun _ => False) 0 := .inl ⟨rfl, fun _ h => h⟩
      refine (leastRepeat_least hs hd (fun e he => (ok e (hp.mem_iff.mp (List.mem_cons_of_mem _ he))).2.2.1) base).congr fun n => ?_
      constructor
      · rintro (h | ⟨x, hx, y, hy, h⟩)
        · exact h.elim
        · exact ⟨x, hp.mem_iff.mp hx, y, hp.mem_iff.mp (List.mem_cons_of_mem _ hy), h⟩
      · rintro ⟨x, hx, y, hy, e, hlt, hn⟩
        have hx := hp.mem_iff.mpr hx; have hy := hp.mem_iff.mpr hy
        refine .inr ⟨x, hx, y, ?_, e, hlt, hn⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · -- nothing equal and earlier can come after the first entry
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rcases keyLe_iff.mp ((List.pairwise_cons.mp hs).1 x hx) with h | ⟨_, h⟩
            · rw [e, lexLt_irrefl] at h; cases h
            · omega
        · exact hy
  rcases least with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · refine .inl ⟨h0, fun i hi => ?_⟩
    obtain ⟨ks', h', hi'⟩ := not_repeats hi
    cases h.unique h'
    exact h1 _ ((repeats_iff w h hi').mp hi)
  · obtain ⟨x, hx, y, hy, e, hlt, hn⟩ := id h1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    refine .inr ⟨i, (repeats_iff w h hi).mpr (hn ▸ h1), hn, hk i hi, fun i' hi' hr => ?_⟩
    obtain ⟨ks', h', hi''⟩ := not_repeats hr
    cases h.unique h'
    have := h2 _ ((repeats_iff w h hi'').mp hr)
    have := start_lt w hi' (hk i hi); omega

/-! ## How much there can be -/

/-- What an object's keys may cost, in bytes of input. -/
def weight (t : List Entry) (ks : List Nat) : Nat := (ks.map fun i => (ent t i).len + 4).sum + 1

/-- The entries from `i` up to `j` include objects that weigh `c` together, none with more than `S / 2` keys. -/
inductive Load (src : List Byte) (t : List Entry) (S : Nat) : Nat → Nat → Nat → Prop
  | nil {i} : Load src t S i i 0
  | object {i j ks c} : ObjectKeys src t i ks → 2 * ks.length ≤ S → Load src t S (i + 1) j c → Load src t S i j (weight t ks + c)
  | other {i j e c} : t[i]? = some e → ¬ IsObject src e → Load src t S (i + 1) j c → Load src t S i j c

theorem Load.mono {src : List Byte} {t : List Entry} {S S' i j c : Nat} (h : Load src t S i j c) (hs : S ≤ S') : Load src t S' i j c := by
  induction h with
  | nil => exact .nil
  | object a b _ ih => exact .object a (by omega) ih
  | other a b _ ih => exact .other a b ih

theorem Load.append {src : List Byte} {t : List Entry} {S i m j c d : Nat} (h : Load src t S i m c) (h' : Load src t S m j d) : Load src t S i j (c + d) := by
  induction h with
  | nil => simpa using h'
  | object a b _ ih => rw [Nat.add_assoc]; exact .object a b (ih h')
  | other a b _ ih => exact .other a b (ih h')

theorem Load.le {src : List Byte} {t : List Entry} {S i j c : Nat} (h : Load src t S i j c) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | object _ _ _ ih => omega
  | other _ _ _ ih => omega

theorem Load.spare {src : List Byte} {t : List Entry} {S i j c : Nat} (h : Load src t S i j c) : ∀ x, i ≤ x → x < j → ∀ ks, ObjectKeys src t x ks → 2 * ks.length ≤ S := by
  induction h with
  | nil => intro x h1 h2; omega
  | @object i j ks c a b _ ih =>
    intro x h1 h2 ks' hk
    by_cases e : x = i
    · subst e; rw [hk.unique a]; exact b
    · exact ih x (by omega) h2 ks' hk
  | @other i j e c a b _ ih =>
    intro x h1 h2 ks' hk
    by_cases e' : x = i
    · subst e'; obtain ⟨o, h3, h4, _⟩ := hk; rw [a, Option.some.injEq] at h3; subst h3; exact absurd h4 b
    · exact ih x (by omega) h2 ks' hk

/-- `s` is found in `l` at `p`. -/
def Found {α : Type} (l : List α) (p : Nat) (s : List α) : Prop := ∀ i < s.length, l[p + i]? = s[i]?

theorem found_append {α : Type} {l : List α} {p : Nat} {a b : List α} (h : Found l p (a ++ b)) : Found l p a ∧ Found l (p + a.length) b := by
  constructor
  · intro i hi; rw [h i (by rw [List.length_append]; omega), List.getElem?_append_left hi]
  · intro i hi
    have := h (a.length + i) (by rw [List.length_append]; omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at this; exact this

theorem found_cons {α : Type} {l : List α} {p : Nat} {c : α} {s : List α} (h : Found l p (c :: s)) : l[p]? = some c ∧ Found l (p + 1) s := by
  have := found_append (a := [c]) (b := s) h
  exact ⟨by simpa using h 0 (by simp), this.2⟩

/-- What each grammar rule adds up to. -/
def Sums (src : List Byte) (T : List Entry) (s : List Byte) (k n : Nat) : Part → Prop
  | .value | .item => 0 < n ∧ After src T k (k + n) ∧ ∃ S c, Load src T S k (k + n) c ∧ n + S ≤ s.length ∧ c ≤ s.length
  | .elements => ∃ S c, Load src T S k (k + n) c ∧ n + S ≤ s.length ∧ c ≤ s.length
  | .member | .members => ∃ S c ks, Load src T S k (k + n) c ∧ Keys src T k (k + n) ks ∧ 2 * ks.length ≤ S ∧ n + S ≤ s.length ∧ c + weight T ks ≤ s.length + 2

theorem scalar_sums {src : List Byte} {T : List Entry} {p k n : Nat} {s : List Byte} {c : Byte} (hs : 0 < s.length) (hc : src[p]? = some c)
    (h1 : c ≠ ch '[') (h2 : c ≠ ch '{') (hT : Found T k [⟨p, n⟩]) : Sums src T s k 1 .value := by
  have e := (found_cons hT).1
  have nb : ¬ IsBox src ⟨p, n⟩ := not_box (e := ⟨p, n⟩) hc h1 h2
  exact ⟨by omega, ⟨_, e, fun h => absurd h nb, fun _ => rfl⟩, 0, 0, .other e (fun h => nb (.inr h)) .nil, by omega, by omega⟩

theorem sums {part p s k t} (h : Parses part p s k t) : ∀ (src : List Byte) (T : List Entry), Found src p s → Found T k t → Sums src T s k t.length part := by
  induction h with
  | @literal p s k h =>
    intro src T hs hT
    have : ∃ c r, s = c :: r ∧ c ≠ ch '[' ∧ c ≠ ch '{' := by
      rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide, by decide⟩
    obtain ⟨c, r, rfl, h1, h2⟩ := this
    exact scalar_sums (by simp) (found_cons hs).1 h1 h2 hT
  | @number p s k h =>
    intro src T hs hT
    obtain ⟨c, r, rfl, hc⟩ := number_start h
    have hb : c ≠ ch '[' ∧ c ≠ ch '{' := by
      rcases hc with rfl | hc
      · decide
      · exact digit_no_bracket c hc
    exact scalar_sums (by simp) (found_cons hs).1 hb.1 hb.2 hT
  | @string p s k h =>
    intro src T hs hT
    obtain ⟨body, d, _, rfl⟩ := h
    exact scalar_sums (by simp) (found_cons (by simpa using hs)).1 (by decide) (by decide) hT
  | @emptyArray p w k _ =>
    intro src T hs hT
    have h1 := (found_cons (by simpa using hs)).1
    have e := (found_cons hT).1
    refine ⟨by simp, ⟨_, e, fun _ => rfl, fun h => absurd (.inl h1) h⟩, 0, 0, .other e (fun h => ?_) .nil, by simp, by omega⟩
    simp only [IsObject] at h; rw [h1] at h; simp at h
  | @emptyObject p w k _ =>
    intro src T hs hT
    have h1 : src[p]? = some (ch '{') := (found_cons (by simpa using hs)).1
    have e := (found_cons hT).1
    exact ⟨by simp, ⟨_, e, fun _ => rfl, fun h => absurd (.inr h1) h⟩, 0, _, .object (ks := []) ⟨_, e, h1, .nil⟩ (by simp) .nil, by simp, by simp [weight]⟩
  | @array p s k t _ ih =>
    intro src T hs hT
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch ']']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    obtain ⟨S, c, l, l1, l2⟩ := ih src T (found_append h2).1 h3
    refine ⟨by simp, ⟨_, e, fun _ => by simp only [List.length_cons]; omega, fun h => absurd (.inl h1) h⟩, S, c, ?_, by simp; omega, by simp; omega⟩
    rw [List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
    refine .other e (fun h => ?_) l
    simp only [IsObject] at h; rw [h1] at h; simp at h
  | @object p s k t _ ih =>
    intro src T hs hT
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch '}']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    obtain ⟨S, c, ks, l, hk, l0, l1, l2⟩ := ih src T (found_append h2).1 h3
    refine ⟨by simp, ⟨_, e, fun _ => by simp only [List.length_cons]; omega, fun h => absurd (.inr h1) h⟩, S, weight T ks + c, ?_, by simp; omega, by simp; omega⟩
    rw [List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
    exact .object ⟨_, e, h1, hk⟩ l0 l
  | @item p a s b k t _ _ _ ih =>
    intro src T hs hT
    obtain ⟨h1, h2, S, c, l, l1, l2⟩ := ih src T (found_append (found_append hs).1).2 hT
    exact ⟨h1, h2, S, c, l, by simp only [List.length_append]; omega, by simp only [List.length_append]; omega⟩
  | lastElement _ ih =>
    intro src T hs hT
    obtain ⟨_, _, h⟩ := ih src T hs hT
    exact h
  | @element p s s' k t t' _ _ ih ih' =>
    intro src T hs hT
    obtain ⟨h1, h2⟩ := found_append hs
    obtain ⟨h3, h4⟩ := found_append hT
    obtain ⟨_, _, S, c, l, l1, l2⟩ := ih src T h1 h3
    obtain ⟨S', c', l', l1', l2'⟩ := ih' src T (found_cons h2).2 h4
    refine ⟨S + S', c + c', ?_, by simp; omega, by simp; omega⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact (l.mono (by omega)).append (l'.mono (by omega))
  | @member p a key b s k t _ hkey _ _ ih =>
    intro src T hs hT
    obtain ⟨h1, h2⟩ := found_append hs
    obtain ⟨e, h3⟩ := found_cons hT
    obtain ⟨hn, haf, S, c, l, l1, l2⟩ := ih src T (by simpa [Nat.add_assoc] using (found_cons h2).2) h3
    obtain ⟨body, d, _, rfl⟩ := hkey
    have hq : src[p + a.length]? = some (ch '"') := (found_cons (s := body ++ [ch '"']) (by simpa using (found_append (found_append h1).1).2)).1
    have nb : ¬ IsObject src ⟨p + a.length, p + a.length + (ch '"' :: body ++ [ch '"']).length⟩ := by
      intro h; simp only [IsObject] at h; rw [hq] at h; simp at h
    have hlen : (ent T k).len = body.length := by rw [ent_some e]; simp [Entry.len]
    refine ⟨S + 2, c, [k], ?_, ?_, by simp, by simp; omega, by simp [weight, hlen]; omega⟩
    · rw [List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
      exact .other e nb (l.mono (by omega))
    · rw [List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]
      exact .cons haf (by omega) .nil
  | lastMember _ ih => intro src T hs hT; exact ih src T hs hT
  | @members p s s' k t t' _ _ ih ih' =>
    intro src T hs hT
    obtain ⟨h1, h2⟩ := found_append hs
    obtain ⟨h3, h4⟩ := found_append hT
    obtain ⟨S, c, ks, l, hk, l0, l1, l2⟩ := ih src T h1 h3
    obtain ⟨S', c', ks', l', hk', l0', l1', l2'⟩ := ih' src T (found_cons h2).2 h4
    refine ⟨S + S', c + c', ks ++ ks', ?_, ?_, by simp; omega, by simp; omega, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      exact (l.mono (by omega)).append (l'.mono (by omega))
    · rw [List.length_append, ← Nat.add_assoc]; exact hk.append hk'
    · simp only [weight, List.map_append, List.sum_append, List.length_append, List.length_cons] at l2 l2' ⊢; omega

/-- All the objects of a document together weigh no more than the document, and a
    tape as long as the document has spare room for the keys of any of them. -/
theorem Document.load {src : List Byte} {t : List Entry} (h : Document src t) :
    ∃ S c, Load src t S 0 t.length c ∧ t.length + S ≤ src.length ∧ c ≤ src.length := by
  obtain ⟨_, _, S, c, l, h1, h2⟩ := sums h src t (fun i _ => by rw [Nat.zero_add]) (fun i _ => by rw [Nat.zero_add])
  exact ⟨S, c, by simpa using l, h1, h2⟩

theorem Document.spare {src : List Byte} {t : List Entry} (h : Document src t) {cap : Nat} (hc : src.length ≤ cap) (j : Nat) : Spare src t cap j := by
  obtain ⟨S, c, l, h1, _⟩ := h.load
  intro ks hk
  obtain ⟨o, h2, _⟩ := id hk
  have := l.spare j (Nat.zero_le _) (List.getElem?_eq_some_iff.mp h2).1 ks hk
  omega

end VJson
