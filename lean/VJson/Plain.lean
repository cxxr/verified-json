import VJson.Strict

/-! What the strict parser accepts, said without a tape, an index or an offset. `Plain part s ds` says that `s` is a
    `part` in which the names of every object, as text, are pairwise different, and that `ds` are the names of its own
    members. `strict_iff` proves this the same as `StrictDocument` for every input, so the two definitions check each
    other. It is not used by the other proofs. -/

namespace VJson

inductive Plain : Part → List Byte → List (List Byte) → Prop
  | literal {s} : Literal s → Plain .value s []
  | number {s} : Number s → Plain .value s []
  | string {s} : Str s → Plain .value s []
  | emptyArray {w} : Ws w → Plain .value (ch '[' :: w ++ [ch ']']) []
  | array {s} : Plain .elements s [] → Plain .value (ch '[' :: s ++ [ch ']']) []
  | emptyObject {w} : Ws w → Plain .value (ch '{' :: w ++ [ch '}']) []
  | object {s ds} : Plain .members s ds → ds.Nodup → Plain .value (ch '{' :: s ++ [ch '}']) []
  | item {a s b} : Ws a → Plain .value s [] → Ws b → Plain .item (a ++ s ++ b) []
  | lastElement {s} : Plain .item s [] → Plain .elements s []
  | element {s s'} : Plain .item s [] → Plain .elements s' [] → Plain .elements (s ++ ch ',' :: s') []
  | member {a body d b s} : Ws a → Chars body d → Ws b → Plain .item s [] →
      Plain .member (a ++ (ch '"' :: body ++ [ch '"']) ++ b ++ ch ':' :: s) [d]
  | lastMember {s ds} : Plain .member s ds → Plain .members s ds
  | members {s s' ds ds'} : Plain .member s ds → Plain .members s' ds' → Plain .members (s ++ ch ',' :: s') (ds ++ ds')

/-- Entry `i` is a string entry whose text is `d`. -/
def Named (src : List Byte) (T : List Entry) (i : Nat) (d : List Byte) : Prop :=
  Chars (slice src ((ent T i).start + 1) ((ent T i).stop - 1)) d

/-- The keys at `ks` have the texts `ds`, in order. -/
inductive Names (src : List Byte) (T : List Entry) : List Nat → List (List Byte) → Prop
  | nil : Names src T [] []
  | cons {i d ks ds} : Named src T i d → Names src T ks ds → Names src T (i :: ks) (d :: ds)

theorem Names.append {src T ks ds ks' ds'} (h : Names src T ks ds) (h' : Names src T ks' ds') : Names src T (ks ++ ks') (ds ++ ds') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact .cons a ih

theorem Names.left {src T ks ds} (h : Names src T ks ds) : ∀ i ∈ ks, ∃ d ∈ ds, Named src T i d := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, by simp, a⟩
    · obtain ⟨d, h1, h2⟩ := ih i hi; exact ⟨d, by simp [h1], h2⟩

theorem Names.right {src T ks ds} (h : Names src T ks ds) : ∀ d ∈ ds, ∃ i ∈ ks, Named src T i d := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, by simp, a⟩
    · obtain ⟨i, h1, h2⟩ := ih d hd; exact ⟨i, by simp [h1], h2⟩

theorem named_unique {src T i d d'} (h : Named src T i d) (h' : Named src T i d') : d = d' := by
  rw [← unesc_chars h, ← unesc_chars h']

/-- Different names, exactly when no two positions carry the same text. -/
theorem Names.nodup {src T ks ds} (h : Names src T ks ds) (hs : ks.Pairwise (· < ·)) :
    ds.Nodup ↔ ∀ i ∈ ks, ∀ i' ∈ ks, i' < i → ¬ ∃ d, Named src T i' d ∧ Named src T i d := by
  induction h with
  | nil => simp
  | @cons x d ks ds a h ih =>
    have hs' := List.pairwise_cons.mp hs
    have ih := ih hs'.2
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi i' hi' hlt ⟨e, n1, n2⟩
      rcases List.mem_cons.mp hi with rfl | g
      · rcases List.mem_cons.mp hi' with rfl | g'
        · omega
        · have := hs'.1 i' g'; omega
      · rcases List.mem_cons.mp hi' with rfl | g'
        · cases named_unique a n1
          obtain ⟨e', m, n3⟩ := h.left i g
          cases named_unique n2 n3; exact h1 m
        · exact h2 i g i' g' hlt ⟨e, n1, n2⟩
    · intro H
      refine ⟨fun hd => ?_, fun i hi i' hi' => H i (by simp [hi]) i' (by simp [hi'])⟩
      obtain ⟨i, hi, hn⟩ := h.right d hd
      exact H i (by simp [hi]) x (by simp) (hs'.1 i hi) ⟨d, a, hn⟩

/-- An object repeats a key exactly when two of its names are equal. -/
theorem object_repeats {src T j ks ds} (h : ObjectKeys src T j ks) (hn : Names src T ks ds) : ds.Nodup ↔ ∀ i, ¬ Repeats src T j i := by
  obtain ⟨o, h1, h2, h3⟩ := id h
  have hs := h3.sorted
  rw [hn.nodup hs.1]
  constructor
  · rintro H i ⟨ks', i', a, b, h', m1, m2, hlt, ha, hb, d, c1, c2⟩
    cases h.unique h'
    exact H i m2 i' m1 hlt ⟨d, by unfold Named; rw [ent_some ha]; exact c1, by unfold Named; rw [ent_some hb]; exact c2⟩
  · rintro H i m2 i' m1 hlt ⟨d, c1, c2⟩
    have l1 := (hs.2 i' m1).2.2; have l2 := (hs.2 i m2).2.2
    exact H i ⟨ks, i', _, _, h, m1, m2, hlt, ent_get (by omega), ent_get (by omega), d, c1, c2⟩

/-- No object among the entries from `i` up to `j` repeats a key. -/
def Clean (src : List Byte) (T : List Entry) (i j : Nat) : Prop := ∀ x, i ≤ x → x < j → ∀ y, ¬ Repeats src T x y

/-- What a piece of the tape gives in context. -/
def Facts (src : List Byte) (T : List Entry) (k n : Nat) (ds : List (List Byte)) : Part → Prop
  | .value | .item => 0 < n ∧ After src T k (k + n)
  | .elements => True
  | .member | .members => ∃ ks, Keys src T k (k + n) ks ∧ Names src T ks ds

theorem found_slice {src : List Byte} {q : Nat} {body rest : List Byte} (h : Found src q (ch '"' :: (body ++ rest))) :
    slice src (q + 1) (q + 1 + body.length) = body := by
  have h := (found_append (found_cons h).2).1
  unfold slice
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_drop]; exact h i (by omega)
  · rw [List.getElem?_eq_none (by omega)]

theorem not_object {src : List Byte} {T : List Entry} {k : Nat} {e : Entry} (h : T[k]? = some e) (h' : ¬ IsObject src e) (y : Nat) : ¬ Repeats src T k y := by
  rintro ⟨ks, _, _, _, ⟨o, h1, h2, _⟩, _⟩
  rw [h, Option.some.injEq] at h1; subst h1; exact h' h2

theorem clean_cons {src T k n} : Clean src T k (k + (n + 1)) ↔ (∀ y, ¬ Repeats src T k y) ∧ Clean src T (k + 1) (k + 1 + n) := by
  constructor
  · intro h; exact ⟨h k (by omega) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ x h3 h4
    by_cases e : x = k
    · subst e; exact h1
    · exact h2 x (by omega) (by omega)

theorem clean_append {src T k n m} : Clean src T k (k + (n + m)) ↔ Clean src T k (k + n) ∧ Clean src T (k + n) (k + n + m) := by
  constructor
  · intro h; exact ⟨fun x h1 h2 => h x h1 (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ x h3 h4
    by_cases e : x < k + n
    · exact h1 x h3 e
    · exact h2 x (by omega) (by omega)

/-! ### Entries in context -/

section
variable {src : List Byte} {T : List Entry} {p k : Nat}

theorem scalar_entry {s : List Byte} {n : Nat} {c : Byte} (hs : ∃ r, s = c :: r) (h1 : c ≠ ch '[') (h2 : c ≠ ch '{') (hF : Found src p s) (hT : Found T k [⟨p, n⟩]) :
    (0 < 1 ∧ After src T k (k + 1)) ∧ Clean src T k (k + 1) := by
  obtain ⟨r, rfl⟩ := hs
  have e := (found_cons hT).1
  have nb : ¬ IsBox src ⟨p, n⟩ := not_box (e := ⟨p, n⟩) (found_cons hF).1 h1 h2
  exact ⟨⟨by omega, _, e, fun h => absurd h nb, fun _ => rfl⟩, clean_cons (n := 0).mpr ⟨not_object e fun h => nb (.inr h), fun x _ _ => by omega⟩⟩

theorem box_after {t : List Entry} (h : T[k]? = some ⟨p, k + 1 + t.length⟩) (hb : IsBox src ⟨p, k + 1 + t.length⟩) : After src T k (k + (t.length + 1)) :=
  ⟨_, h, fun _ => by simp only; omega, fun h => absurd hb h⟩
end

theorem first_char {s : List Byte} (h : Literal s ∨ Number s ∨ Str s) : ∃ c, (∃ r, s = c :: r) ∧ c ≠ ch '[' ∧ c ≠ ch '{' := by
  rcases h with h | h | h
  · rcases h with rfl | rfl | rfl <;> exact ⟨_, ⟨_, rfl⟩, by decide, by decide⟩
  · obtain ⟨c, r, rfl, hc⟩ := number_start h
    refine ⟨c, ⟨r, rfl⟩, ?_⟩
    rcases hc with rfl | hc
    · decide
    · exact digit_no_bracket c hc
  · obtain ⟨_, _, _, rfl⟩ := h; exact ⟨_, ⟨_, rfl⟩, by decide, by decide⟩

/-! ### From the tape to the text -/

theorem to_text {part p s k t} (h : Parses part p s k t) : ∀ (src : List Byte) (T : List Entry), Found src p s → Found T k t → Clean src T k (k + t.length) →
    ∃ ds, Plain part s ds ∧ Facts src T k t.length ds part := by
  induction h with
  | @literal p s k h => intro src T hs hT _; obtain ⟨c, h1, h2, h3⟩ := first_char (.inl h); exact ⟨[], .literal h, (scalar_entry h1 h2 h3 hs hT).1⟩
  | @number p s k h => intro src T hs hT _; obtain ⟨c, h1, h2, h3⟩ := first_char (.inr (.inl h)); exact ⟨[], .number h, (scalar_entry h1 h2 h3 hs hT).1⟩
  | @string p s k h => intro src T hs hT _; obtain ⟨c, h1, h2, h3⟩ := first_char (.inr (.inr h)); exact ⟨[], .string h, (scalar_entry h1 h2 h3 hs hT).1⟩
  | @emptyArray p w k h =>
    intro src T hs hT _
    exact ⟨[], .emptyArray h, by simp, box_after (t := []) (found_cons hT).1 (.inl (found_cons (by simpa using hs)).1)⟩
  | @emptyObject p w k h =>
    intro src T hs hT _
    exact ⟨[], .emptyObject h, by simp, box_after (t := []) (found_cons hT).1 (.inr (found_cons (by simpa using hs)).1)⟩
  | @array p s k t _ ih =>
    intro src T hs hT hc
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch ']']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    rw [List.length_cons] at hc
    obtain ⟨ds, a, _⟩ := ih src T (found_append h2).1 h3 (clean_cons.mp hc).2
    have : ds = [] := by cases a <;> rfl
    subst this
    exact ⟨[], .array a, by simp, box_after e (.inl h1)⟩
  | @object p s k t _ ih =>
    intro src T hs hT hc
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch '}']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    rw [List.length_cons] at hc
    obtain ⟨ds, a, ks, hk, hn⟩ := ih src T (found_append h2).1 h3 (clean_cons.mp hc).2
    exact ⟨[], .object a ((object_repeats ⟨_, e, h1, hk⟩ hn).mpr (clean_cons.mp hc).1), by simp, box_after e (.inr h1)⟩
  | @item p a s b k t ha _ hb ih =>
    intro src T hs hT hc
    obtain ⟨ds, h, f⟩ := ih src T (found_append (found_append hs).1).2 hT hc
    have : ds = [] := by cases h <;> rfl
    subst this
    exact ⟨[], .item ha h hb, f⟩
  | lastElement _ ih =>
    intro src T hs hT hc
    obtain ⟨ds, h, f⟩ := ih src T hs hT hc
    have : ds = [] := by cases h; rfl
    subst this; exact ⟨[], .lastElement h, trivial⟩
  | @element p s s' k t t' _ _ ih ih' =>
    intro src T hs hT hc
    rw [List.length_append] at hc
    obtain ⟨c1, c2⟩ := clean_append.mp hc
    obtain ⟨ds, h, _⟩ := ih src T (found_append hs).1 (found_append hT).1 c1
    obtain ⟨ds', h', _⟩ := ih' src T (found_cons (found_append hs).2).2 (found_append hT).2 c2
    have : ds = [] := by cases h; rfl
    have : ds' = [] := by cases h' <;> rfl
    subst_vars; exact ⟨[], .element h h', trivial⟩
  | @member p a key b s k t ha hkey hb _ ih =>
    intro src T hs hT hc
    obtain ⟨h1, h2⟩ := found_append hs
    obtain ⟨e, h3⟩ := found_cons hT
    rw [List.length_cons] at hc
    obtain ⟨ds, h, hn, haf⟩ := ih src T (by simpa [Nat.add_assoc] using (found_cons h2).2) h3 (clean_cons.mp hc).2
    have : ds = [] := by cases h; rfl
    subst this
    obtain ⟨body, d, hd, rfl⟩ := hkey
    refine ⟨[d], .member ha hd hb h, [k], ?_, .cons ?_ .nil⟩
    · rw [List.length_cons, show k + (t.length + 1) = k + 1 + t.length by omega]; exact .cons haf (by omega) .nil
    · have hq := (found_append (found_append h1).1).2
      have := found_slice (src := src) (q := p + a.length) (body := body) (rest := [ch '"']) (by simpa using hq)
      unfold Named; rw [ent_some e]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show p + a.length + (body.length + 1 + (0 + 1)) - 1 = p + a.length + 1 + body.length by omega, this]; exact hd
  | lastMember _ ih => intro src T hs hT hc; obtain ⟨ds, h, f⟩ := ih src T hs hT hc; exact ⟨ds, .lastMember h, f⟩
  | @members p s s' k t t' _ _ ih ih' =>
    intro src T hs hT hc
    rw [List.length_append] at hc
    obtain ⟨c1, c2⟩ := clean_append.mp hc
    obtain ⟨ds, h, ks, hk, hn⟩ := ih src T (found_append hs).1 (found_append hT).1 c1
    obtain ⟨ds', h', ks', hk', hn'⟩ := ih' src T (found_cons (found_append hs).2).2 (found_append hT).2 c2
    refine ⟨ds ++ ds', .members h h', ks ++ ks', ?_, hn.append hn'⟩
    rw [List.length_append, ← Nat.add_assoc]; exact hk.append hk'

/-! ### From the text to the tape -/

theorem to_tape {part s ds} (h : Plain part s ds) : ∀ p k, ∃ t, Parses part p s k t ∧
    ∀ (src : List Byte) (T : List Entry), Found src p s → Found T k t → Clean src T k (k + t.length) ∧ Facts src T k t.length ds part := by
  induction h with
  | @literal s h => intro p k; refine ⟨_, .literal h, fun src T hs hT => ?_⟩; obtain ⟨c, h1, h2, h3⟩ := first_char (.inl h); exact (scalar_entry h1 h2 h3 hs hT).symm
  | @number s h => intro p k; refine ⟨_, .number h, fun src T hs hT => ?_⟩; obtain ⟨c, h1, h2, h3⟩ := first_char (.inr (.inl h)); exact (scalar_entry h1 h2 h3 hs hT).symm
  | @string s h => intro p k; refine ⟨_, .string h, fun src T hs hT => ?_⟩; obtain ⟨c, h1, h2, h3⟩ := first_char (.inr (.inr h)); exact (scalar_entry h1 h2 h3 hs hT).symm
  | @emptyArray w h =>
    intro p k; refine ⟨_, .emptyArray h, fun src T hs hT => ?_⟩
    have h1 : src[p]? = some (ch '[') := (found_cons (by simpa using hs)).1
    have e := (found_cons hT).1
    refine ⟨clean_cons (n := 0).mpr ⟨not_object e fun h => ?_, fun x _ _ => by omega⟩, by simp, box_after (t := []) e (.inl h1)⟩
    simp only [IsObject] at h; rw [h1] at h; simp at h
  | @emptyObject w h =>
    intro p k; refine ⟨_, .emptyObject h, fun src T hs hT => ?_⟩
    have h1 : src[p]? = some (ch '{') := (found_cons (by simpa using hs)).1
    have e := (found_cons hT).1
    exact ⟨clean_cons (n := 0).mpr ⟨(object_repeats (ds := []) ⟨_, e, h1, .nil⟩ .nil).mp .nil, fun x _ _ => by omega⟩, by simp, box_after (t := []) e (.inr h1)⟩
  | @array s _ ih =>
    intro p k
    obtain ⟨t, P, H⟩ := ih (p + 1) (k + 1)
    refine ⟨_, .array P, fun src T hs hT => ?_⟩
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch ']']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    refine ⟨?_, by simp, box_after e (.inl h1)⟩
    rw [List.length_cons]
    refine clean_cons.mpr ⟨not_object e fun h => ?_, (H src T (found_append h2).1 h3).1⟩
    simp only [IsObject] at h; rw [h1] at h; simp at h
  | @object s ds _ nd ih =>
    intro p k
    obtain ⟨t, P, H⟩ := ih (p + 1) (k + 1)
    refine ⟨_, .object P, fun src T hs hT => ?_⟩
    obtain ⟨h1, h2⟩ := found_cons (s := s ++ [ch '}']) (by simpa using hs)
    obtain ⟨e, h3⟩ := found_cons hT
    obtain ⟨c, ks, hk, hn⟩ := H src T (found_append h2).1 h3
    refine ⟨?_, by simp, box_after e (.inr h1)⟩
    rw [List.length_cons]
    exact clean_cons.mpr ⟨(object_repeats ⟨_, e, h1, hk⟩ hn).mp nd, c⟩
  | @item a s b ha _ hb ih =>
    intro p k
    obtain ⟨t, P, H⟩ := ih (p + a.length) k
    exact ⟨t, .item ha P hb, fun src T hs hT => H src T (found_append (found_append hs).1).2 hT⟩
  | lastElement _ ih =>
    intro p k; obtain ⟨t, P, H⟩ := ih p k
    exact ⟨t, .lastElement P, fun src T hs hT => ⟨(H src T hs hT).1, trivial⟩⟩
  | @element s s' _ _ ih ih' =>
    intro p k
    obtain ⟨t, P, H⟩ := ih p k
    obtain ⟨t', P', H'⟩ := ih' (p + s.length + 1) (k + t.length)
    refine ⟨t ++ t', .element P P', fun src T hs hT => ⟨?_, trivial⟩⟩
    rw [List.length_append]
    exact clean_append.mpr ⟨(H src T (found_append hs).1 (found_append hT).1).1, (H' src T (found_cons (found_append hs).2).2 (found_append hT).2).1⟩
  | @member a body d b s ha hd hb _ ih =>
    intro p k
    obtain ⟨t, P, H⟩ := ih (p + (a ++ (ch '"' :: body ++ [ch '"']) ++ b).length + 1) (k + 1)
    refine ⟨_, .member ha ⟨body, d, hd, rfl⟩ hb P, fun src T hs hT => ?_⟩
    obtain ⟨h1, h2⟩ := found_append hs
    obtain ⟨e, h3⟩ := found_cons hT
    obtain ⟨c, hn, haf⟩ := H src T (by simpa [Nat.add_assoc] using (found_cons h2).2) h3
    have hq := (found_append (found_append h1).1).2
    have hq0 : src[p + a.length]? = some (ch '"') := (found_cons (s := body ++ [ch '"']) (by simpa using hq)).1
    rw [List.length_cons]
    refine ⟨clean_cons.mpr ⟨not_object e fun h => ?_, c⟩, [k], ?_, .cons ?_ .nil⟩
    · simp only [IsObject] at h; rw [hq0] at h; simp at h
    · rw [show k + (t.length + 1) = k + 1 + t.length by omega]; exact .cons haf (by omega) .nil
    · have := found_slice (src := src) (q := p + a.length) (body := body) (rest := [ch '"']) (by simpa using hq)
      unfold Named; rw [ent_some e]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show p + a.length + (body.length + 1 + (0 + 1)) - 1 = p + a.length + 1 + body.length by omega, this]; exact hd
  | lastMember _ ih => intro p k; obtain ⟨t, P, H⟩ := ih p k; exact ⟨t, .lastMember P, H⟩
  | @members s s' ds ds' _ _ ih ih' =>
    intro p k
    obtain ⟨t, P, H⟩ := ih p k
    obtain ⟨t', P', H'⟩ := ih' (p + s.length + 1) (k + t.length)
    refine ⟨t ++ t', .members P P', fun src T hs hT => ?_⟩
    obtain ⟨c, ks, hk, hn⟩ := H src T (found_append hs).1 (found_append hT).1
    obtain ⟨c', ks', hk', hn'⟩ := H' src T (found_cons (found_append hs).2).2 (found_append hT).2
    rw [List.length_append]
    exact ⟨clean_append.mpr ⟨c, c'⟩, ks ++ ks', by rw [← Nat.add_assoc]; exact hk.append hk', hn.append hn'⟩

/-- **`StrictDocument` means what the words say**, for every input: the text is a JSON value in which the names of every
    object, at any depth, are pairwise different as decoded text. -/
theorem strict_iff (src : List Byte) : (∃ t, StrictDocument src t) ↔ ∃ ds, Plain .item src ds := by
  have here : ∀ {α : Type} (l : List α), Found l 0 l := fun l i _ => by rw [Nat.zero_add]
  constructor
  · rintro ⟨t, d, no⟩
    obtain ⟨ds, h, _⟩ := to_text d src t (here _) (here _) (fun x _ _ => no x)
    exact ⟨ds, h⟩
  · rintro ⟨ds, h⟩
    obtain ⟨t, P, H⟩ := to_tape h 0 0
    refine ⟨t, P, fun j i hr => ?_⟩
    have hj : j < t.length := by obtain ⟨_, _, _, _, ⟨o, h1, _⟩, _⟩ := hr; exact (List.getElem?_eq_some_iff.mp h1).1
    exact (H src t (here _) (here _)).1 j (by omega) (by omega) i hr

end VJson
