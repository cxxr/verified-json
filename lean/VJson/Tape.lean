import VJson.Lexical

/-!
  What a reader of a tape may rely on (the definitions are TRUSTED statements;
  the theorem at the end is proven). The language packages build objects by
  following these facts, without checking them again.
-/

namespace VJson

/-- Bytes `i` up to `j` of `src`. -/
def slice (src : List Byte) (i j : Nat) : List Byte := (src.drop i).take (j - i)

def IsArray (src : List Byte) (e : Entry) : Prop := src[e.start]? = some (ch '[')
def IsObject (src : List Byte) (e : Entry) : Prop := src[e.start]? = some (ch '{')
def IsString (src : List Byte) (e : Entry) : Prop := src[e.start]? = some (ch '"')
def IsBox (src : List Byte) (e : Entry) : Prop := IsArray src e ∨ IsObject src e

/-- The byte at `start` tells what the entry is, and `stop` is where the spec says. -/
inductive EntryOK (src : List Byte) (len j : Nat) (e : Entry) : Prop
  | box : IsBox src e → j < e.stop → e.stop ≤ len → EntryOK src len j e
  /-- what lies between the quotes is always text the string decoder is right about -/
  | string : IsString src e → e.start + 2 ≤ e.stop → e.stop ≤ src.length →
      (∃ d, Chars (slice src (e.start + 1) (e.stop - 1)) d) → src[e.stop - 1]? = some (ch '"') → EntryOK src len j e
  | literal : (src[e.start]? = some (ch 't') ∨ src[e.start]? = some (ch 'f') ∨ src[e.start]? = some (ch 'n')) →
      e.start < e.stop → e.stop ≤ src.length → Literal (slice src e.start e.stop) → EntryOK src len j e
  | number : (src[e.start]? = some (ch '-') ∨ ∃ b, src[e.start]? = some b ∧ IsDigit b) →
      e.start < e.stop → e.stop ≤ src.length → Number (slice src e.start e.stop) → EntryOK src len j e

/-- `After src t i j`: the value at index `i` ends just before index `j`. -/
def After (src : List Byte) (t : List Entry) (i j : Nat) : Prop :=
  ∃ e, t[i]? = some e ∧ (IsBox src e → j = e.stop) ∧ (¬ IsBox src e → j = i + 1)

/-- Values one after another from `i` up to exactly `j`: the contents of an array. -/
inductive Values (src : List Byte) (t : List Entry) : Nat → Nat → Prop
  | nil {i} : Values src t i i
  | cons {i m j} : After src t i m → i < m → Values src t m j → Values src t i j

/-- A string, then a value, and so on from `i` up to exactly `j`: the contents of an object. -/
inductive Pairs (src : List Byte) (t : List Entry) : Nat → Nat → Prop
  | nil {i} : Pairs src t i i
  | cons {i m j e} : t[i]? = some e → IsString src e → After src t (i + 1) m → i + 1 < m → Pairs src t m j → Pairs src t i j

structure WellFormed (src : List Byte) (t : List Entry) : Prop where
  /-- the first entry is the document's value and spans the whole tape -/
  root : After src t 0 t.length
  entries : ∀ j e, t[j]? = some e → EntryOK src t.length j e
  arrays : ∀ j e, t[j]? = some e → IsArray src e → Values src t (j + 1) e.stop
  objects : ∀ j e, t[j]? = some e → IsObject src e → Pairs src t (j + 1) e.stop
  /-- entries are in the order of the text and scalars do not overlap -/
  ordered : t.Pairwise fun a b => a.start < b.start ∧ (¬ IsBox src a → a.stop ≤ b.start)

/-! ## Proof -/

theorem at_start (a s b : List Byte) (c : Byte) : (a ++ c :: s ++ b)[a.length]? = some c := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem slice_mid (a s b : List Byte) : slice (a ++ s ++ b) a.length (a.length + s.length) = s := by
  unfold slice
  rw [List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

theorem EntryOK.mono {src len len' j e} (h : EntryOK src len j e) (hl : len ≤ len') : EntryOK src len' j e := by
  cases h with
  | box a b c => exact .box a b (by omega)
  | string a b c d q => exact .string a b c d q
  | literal a b c d => exact .literal a b c d
  | number a b c d => exact .number a b c d

theorem not_box {src : List Byte} {e : Entry} {c : Byte} (h : src[e.start]? = some c) (h1 : c ≠ ch '[') (h2 : c ≠ ch '{') : ¬ IsBox src e := by
  rintro (h' | h') <;> simp only [IsArray, IsObject] at h' <;> rw [h, Option.some.injEq] at h'
  · exact h1 h'
  · exact h2 h'

/-- What one grammar rule says about its piece of the tape, wherever it sits. -/
structure Piece (src : List Byte) (T : List Entry) (p n k : Nat) (t : List Entry) : Prop where
  entries : ∀ i e, t[i]? = some e → EntryOK src (k + t.length) (k + i) e
  arrays : ∀ i e, t[i]? = some e → IsArray src e → Values src T (k + i + 1) e.stop
  objects : ∀ i e, t[i]? = some e → IsObject src e → Pairs src T (k + i + 1) e.stop
  bounds : ∀ e ∈ t, p ≤ e.start ∧ e.start < p + n ∧ (¬ IsBox src e → e.stop ≤ p + n)
  ordered : t.Pairwise fun a b => a.start < b.start ∧ (¬ IsBox src a → a.stop ≤ b.start)

def Shape (src : List Byte) (T : List Entry) (k : Nat) (t : List Entry) : Part → Prop
  | .value | .item => After src T k (k + t.length) ∧ 0 < t.length
  | .elements => Values src T k (k + t.length)
  | .member => (∃ e, T[k]? = some e ∧ IsString src e) ∧ After src T (k + 1) (k + t.length) ∧ 1 < t.length
  | .members => Pairs src T k (k + t.length)

theorem at_index (A : List Entry) (e : Entry) (t B : List Entry) : (A ++ e :: t ++ B)[A.length]? = some e := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem scalar_piece {src : List Byte} {A B : List Entry} {p n : Nat} {e : Entry} (hs : e.start = p) (hn : 0 < n) (he : e.stop = p + n)
    (hb : ¬ IsBox src e) (ok : EntryOK src (A.length + 1) A.length e) :
    Piece src (A ++ [e] ++ B) p n A.length [e] ∧ Shape src (A ++ [e] ++ B) A.length [e] .value := by
  refine ⟨⟨?_, ?_, ?_, ?_, by simp⟩, ⟨e, at_index A e [] B, fun h => absurd h hb, fun _ => rfl⟩, by simp⟩
  all_goals first
    | (intro i f hi
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ f = e := by
         have := (List.getElem?_eq_some_iff.mp hi).1
         simp only [List.length_cons, List.length_nil] at this
         have : i = 0 := by omega
         subst this; exact ⟨rfl, by simpa using hi.symm⟩)
    | skip
  · exact ok
  · intro h; exact absurd (.inl h) hb
  · intro h; exact absurd (.inr h) hb
  · intro f hf; simp only [List.mem_singleton] at hf; subst hf; exact ⟨by omega, by omega, fun _ => by omega⟩

/-- Wrap a list of contents in brackets. -/
theorem box_piece {src : List Byte} {A B t : List Entry} {p n : Nat} (c : Byte) (hc : src[p]? = some c)
    (hbox : c = ch '[' ∨ c = ch '{') (hin : Piece src (A ++ ⟨p, A.length + 1 + t.length⟩ :: t ++ B) (p + 1) n (A.length + 1) t)
    (ha : c = ch '[' → Values src (A ++ ⟨p, A.length + 1 + t.length⟩ :: t ++ B) (A.length + 1) (A.length + 1 + t.length))
    (ho : c = ch '{' → Pairs src (A ++ ⟨p, A.length + 1 + t.length⟩ :: t ++ B) (A.length + 1) (A.length + 1 + t.length)) :
    Piece src (A ++ ⟨p, A.length + 1 + t.length⟩ :: t ++ B) p (n + 2) A.length (⟨p, A.length + 1 + t.length⟩ :: t) ∧
      Shape src (A ++ ⟨p, A.length + 1 + t.length⟩ :: t ++ B) A.length (⟨p, A.length + 1 + t.length⟩ :: t) .value := by
  have hb : IsBox src ⟨p, A.length + 1 + t.length⟩ := by
    rcases hbox with rfl | rfl
    · exact .inl hc
    · exact .inr hc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨_, at_index A _ t B, fun _ => ?_, fun h => absurd hb h⟩, by simp⟩
  · intro i e hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      exact .box hb (by simp only; omega) (by simp only [List.length_cons]; omega)
    | succ i =>
      have := (hin.entries i e (by simpa using hi)).mono (len' := A.length + (t.length + 1)) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
  · intro i e hi h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      simp only [IsArray] at h; rw [hc, Option.some.injEq] at h
      exact ha h
    | succ i =>
      have := hin.arrays i e (by simpa using hi) h
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
  · intro i e hi h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      simp only [IsObject] at h; rw [hc, Option.some.injEq] at h
      exact ho h
    | succ i =>
      have := hin.objects i e (by simpa using hi) h
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Nat.le_refl _, by simp only; omega, fun h => absurd hb h⟩
    · obtain ⟨h1, h2, h3⟩ := hin.bounds e he
      exact ⟨by omega, by omega, fun h => by have := h3 h; omega⟩
  · refine List.pairwise_cons.mpr ⟨fun e he => ⟨?_, fun h => absurd hb h⟩, hin.ordered⟩
    have := (hin.bounds e he).1; simp only; omega
  · simp only [List.length_cons]; omega

/-- Two pieces one after the other, with a separator between them. -/
theorem Piece.append {src : List Byte} {T t t' : List Entry} {p n n' k : Nat} (h : Piece src T p n k t)
    (h' : Piece src T (p + n + 1) n' (k + t.length) t') : Piece src T p (n + 1 + n') k (t ++ t') := by
  have split : ∀ i e, (t ++ t')[i]? = some e → (t[i]? = some e) ∨ (t.length ≤ i ∧ t'[i - t.length]? = some e) := by
    intro i e hi
    by_cases hlt : i < t.length
    · rw [List.getElem?_append_left hlt] at hi; exact .inl hi
    · rw [List.getElem?_append_right (by omega)] at hi; exact .inr ⟨by omega, hi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i e hi
    rw [List.length_append]
    rcases split i e hi with hi | ⟨hl, hi⟩
    · exact (h.entries i e hi).mono (by omega)
    · have := h'.entries _ e hi
      rw [show k + t.length + (i - t.length) = k + i by omega, Nat.add_assoc] at this; exact this
  · intro i e hi ha
    rcases split i e hi with hi | ⟨hl, hi⟩
    · exact h.arrays i e hi ha
    · have := h'.arrays _ e hi ha
      rw [show k + t.length + (i - t.length) = k + i by omega] at this; exact this
  · intro i e hi ha
    rcases split i e hi with hi | ⟨hl, hi⟩
    · exact h.objects i e hi ha
    · have := h'.objects _ e hi ha
      rw [show k + t.length + (i - t.length) = k + i by omega] at this; exact this
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨a, b, c⟩ := h.bounds e he
      exact ⟨a, by omega, fun hb => by have := c hb; omega⟩
    · obtain ⟨a, b, c⟩ := h'.bounds e he
      exact ⟨by omega, by omega, fun hb => by have := c hb; omega⟩
  · refine List.pairwise_append.mpr ⟨h.ordered, h'.ordered, fun a ha b hb => ?_⟩
    obtain ⟨_, a2, a3⟩ := h.bounds a ha
    obtain ⟨b1, _⟩ := h'.bounds b hb
    exact ⟨by omega, fun h => by have := a3 h; omega⟩

/-- White space and punctuation around a piece only widen its bounds. -/
theorem Piece.widen {src : List Byte} {T t : List Entry} {p p' n n' k : Nat} (h : Piece src T p n k t) (h1 : p' ≤ p) (h2 : p + n ≤ p' + n') :
    Piece src T p' n' k t :=
  ⟨h.entries, h.arrays, h.objects, fun e he => by
    obtain ⟨a, b, c⟩ := h.bounds e he; exact ⟨by omega, by omega, fun hb => by have := c hb; omega⟩, h.ordered⟩

theorem number_start {s : List Byte} (h : Number s) : ∃ c r, s = c :: r ∧ (c = ch '-' ∨ IsDigit c) := by
  obtain ⟨m, i, f, x, hm, ⟨⟨hne, hd⟩, _⟩, _, _, rfl⟩ := h
  rcases hm with rfl | rfl
  · obtain ⟨b, i, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨b, i ++ f ++ x, by simp, .inr (hd b (by simp))⟩
  · exact ⟨ch '-', i ++ f ++ x, by simp, .inl rfl⟩

theorem digit_no_bracket : ∀ b, IsDigit b → b ≠ ch '[' ∧ b ≠ ch '{' := by decide

theorem string_ok {a b s : List Byte} {len j : Nat} (h : Str s) :
    EntryOK (a ++ s ++ b) len j ⟨a.length, a.length + s.length⟩ ∧ IsString (a ++ s ++ b) ⟨a.length, a.length + s.length⟩ ∧ 2 ≤ s.length := by
  obtain ⟨body, d, hc, rfl⟩ := h
  have hq : (a ++ (ch '"' :: body ++ [ch '"']) ++ b)[a.length]? = some (ch '"') := by
    rw [List.cons_append]; exact at_start a _ b _
  refine ⟨.string hq (by simp) (by simp) ⟨d, ?_⟩ (by simp [Nat.add_assoc]), hq, by simp⟩
  have e : a ++ (ch '"' :: body ++ [ch '"']) ++ b = (a ++ [ch '"']) ++ body ++ (ch '"' :: b) := by simp
  have := slice_mid (a ++ [ch '"']) body (ch '"' :: b)
  rw [← e] at this
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this ⊢
  rw [show a.length + (body.length + 1 + 1) - 1 = a.length + 1 + body.length by omega, this]
  exact hc

theorem shape {part p s k t} (h : Parses part p s k t) : ∀ (a b : List Byte) (A B : List Entry), a.length = p → A.length = k →
    Piece (a ++ s ++ b) (A ++ t ++ B) p s.length k t ∧ Shape (a ++ s ++ b) (A ++ t ++ B) k t part := by
  induction h with
  | @literal p s k h =>
    intro a b A B ha hA; subst ha; subst hA
    have hs : ∃ c r, s = c :: r ∧ (c = ch 't' ∨ c = ch 'f' ∨ c = ch 'n') := by
      rcases h with rfl | rfl | rfl
      · exact ⟨_, _, rfl, by simp⟩
      · exact ⟨_, _, rfl, by simp⟩
      · exact ⟨_, _, rfl, by simp⟩
    obtain ⟨c, r, hs, hc⟩ := hs
    have hq : (a ++ s ++ b)[a.length]? = some c := by rw [hs]; exact at_start a r b c
    have hpos : 0 < s.length := by rw [hs]; simp
    refine scalar_piece rfl hpos rfl (not_box (e := ⟨a.length, _⟩) hq ?_ ?_) (.literal ?_ (by simp only; omega) (by simp) ?_)
    · rcases hc with rfl | rfl | rfl <;> decide
    · rcases hc with rfl | rfl | rfl <;> decide
    · simp only [hq, Option.some.injEq]; exact hc
    · simp only [slice_mid]; exact h
  | @number p s k h =>
    intro a b A B ha hA; subst ha; subst hA
    obtain ⟨c, r, hs, hc⟩ := number_start h
    have hq : (a ++ s ++ b)[a.length]? = some c := by rw [hs]; exact at_start a r b c
    have hpos : 0 < s.length := by rw [hs]; simp
    have hb : c ≠ ch '[' ∧ c ≠ ch '{' := by
      rcases hc with rfl | hc
      · decide
      · exact digit_no_bracket c hc
    refine scalar_piece rfl hpos rfl (not_box (e := ⟨a.length, _⟩) hq hb.1 hb.2) (.number ?_ (by simp only; omega) (by simp) ?_)
    · rcases hc with rfl | hc
      · exact .inl hq
      · exact .inr ⟨c, hq, hc⟩
    · simp only [slice_mid]; exact h
  | @string p s k h =>
    intro a b A B ha hA; subst ha; subst hA
    obtain ⟨h1, h2, h3⟩ := string_ok (a := a) (b := b) (len := A.length + 1) (j := A.length) h
    exact scalar_piece rfl (by omega) rfl (not_box h2 (by decide) (by decide)) h1
  | @emptyArray p w k _ =>
    intro a b A B ha hA; subst ha; subst hA
    have hq : (a ++ (ch '[' :: w ++ [ch ']']) ++ b)[a.length]? = some (ch '[') := by rw [List.cons_append]; exact at_start a _ b _
    have hp := box_piece (A := A) (B := B) (t := []) (n := w.length) (ch '[') hq (.inl rfl)
      ⟨by simp, by simp, by simp, by simp, by simp⟩ (fun _ => .nil) (fun _ => .nil)
    exact ⟨by simpa using hp.1, hp.2⟩
  | @emptyObject p w k _ =>
    intro a b A B ha hA; subst ha; subst hA
    have hq : (a ++ (ch '{' :: w ++ [ch '}']) ++ b)[a.length]? = some (ch '{') := by rw [List.cons_append]; exact at_start a _ b _
    have hp := box_piece (A := A) (B := B) (t := []) (n := w.length) (ch '{') hq (.inr rfl)
      ⟨by simp, by simp, by simp, by simp, by simp⟩ (fun _ => .nil) (fun _ => .nil)
    exact ⟨by simpa using hp.1, hp.2⟩
  | @array p s k t _ ih =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (ch '[' :: s ++ [ch ']']) ++ b = (a ++ [ch '[']) ++ s ++ (ch ']' :: b) := by simp
    have e2 : A ++ (⟨a.length, A.length + 1 + t.length⟩ :: t) ++ B = (A ++ [⟨a.length, A.length + 1 + t.length⟩]) ++ t ++ B := by simp
    obtain ⟨h1, h2⟩ := ih (a ++ [ch '[']) (ch ']' :: b) (A ++ [⟨a.length, A.length + 1 + t.length⟩]) B (by simp) (by simp)
    rw [← e1, ← e2] at h1 h2
    have hp := box_piece (ch '[') (by rw [List.cons_append]; exact at_start a _ b _) (.inl rfl) h1 (fun _ => h2) (fun h => absurd h (by decide))
    refine ⟨?_, hp.2⟩
    simpa using hp.1
  | @object p s k t _ ih =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (ch '{' :: s ++ [ch '}']) ++ b = (a ++ [ch '{']) ++ s ++ (ch '}' :: b) := by simp
    have e2 : A ++ (⟨a.length, A.length + 1 + t.length⟩ :: t) ++ B = (A ++ [⟨a.length, A.length + 1 + t.length⟩]) ++ t ++ B := by simp
    obtain ⟨h1, h2⟩ := ih (a ++ [ch '{']) (ch '}' :: b) (A ++ [⟨a.length, A.length + 1 + t.length⟩]) B (by simp) (by simp)
    rw [← e1, ← e2] at h1 h2
    have hp := box_piece (ch '{') (by rw [List.cons_append]; exact at_start a _ b _) (.inr rfl) h1 (fun h => absurd h (by decide)) (fun _ => h2)
    refine ⟨?_, hp.2⟩
    simpa using hp.1
  | @item p w s b' k t _ _ _ ih =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (w ++ s ++ b') ++ b = (a ++ w) ++ s ++ (b' ++ b) := by simp
    obtain ⟨h1, h2⟩ := ih (a ++ w) (b' ++ b) A B (by simp) rfl
    rw [← e1] at h1 h2
    exact ⟨h1.widen (by omega) (by simp; omega), h2⟩
  | lastElement _ ih =>
    intro a b A B ha hA
    obtain ⟨h1, h2, h3⟩ := ih a b A B ha hA
    exact ⟨h1, .cons h2 (by omega) .nil⟩
  | @element p s s' k t t' _ _ ih ih' =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (s ++ ch ',' :: s') ++ b = a ++ s ++ (ch ',' :: s' ++ b) := by simp
    have e1' : a ++ (s ++ ch ',' :: s') ++ b = (a ++ s ++ [ch ',']) ++ s' ++ b := by simp
    have e2 : A ++ (t ++ t') ++ B = A ++ t ++ (t' ++ B) := by simp
    have e2' : A ++ (t ++ t') ++ B = (A ++ t) ++ t' ++ B := by simp
    obtain ⟨h1, h2, h3⟩ := ih a (ch ',' :: s' ++ b) A (t' ++ B) rfl rfl
    obtain ⟨h1', h2'⟩ := ih' (a ++ s ++ [ch ',']) b (A ++ t) B (by simp [Nat.add_assoc]) (by simp)
    rw [← e1, ← e2] at h1 h2; rw [← e1', ← e2'] at h1' h2'
    refine ⟨?_, ?_⟩
    · have := h1.append h1'
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · refine .cons h2 (by omega) ?_
      have h2'' : Values _ _ (A.length + t.length) (A.length + t.length + t'.length) := h2'
      rw [List.length_append, ← Nat.add_assoc]; exact h2''
  | @member p w key b' s k t _ hk _ _ ih =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (w ++ key ++ b' ++ ch ':' :: s) ++ b = (a ++ w ++ key ++ b' ++ [ch ':']) ++ s ++ b := by simp
    have e1' : a ++ (w ++ key ++ b' ++ ch ':' :: s) ++ b = (a ++ w) ++ key ++ (b' ++ ch ':' :: s ++ b) := by simp
    have e2 : A ++ (⟨a.length + w.length, a.length + w.length + key.length⟩ :: t) ++ B =
      (A ++ [⟨a.length + w.length, a.length + w.length + key.length⟩]) ++ t ++ B := by simp
    obtain ⟨h1, h2, h3⟩ := ih (a ++ w ++ key ++ b' ++ [ch ':']) b (A ++ [⟨a.length + w.length, a.length + w.length + key.length⟩]) B
      (by simp [Nat.add_assoc]) (by simp)
    rw [← e1, ← e2] at h1 h2
    obtain ⟨k1, k2, k3⟩ := string_ok (a := a ++ w) (b := b' ++ ch ':' :: s ++ b) (len := A.length + 1) (j := A.length) hk
    rw [← e1'] at k1 k2
    simp only [List.length_append] at k1 k2
    have hn : ¬ IsBox (a ++ (w ++ key ++ b' ++ ch ':' :: s) ++ b) ⟨a.length + w.length, a.length + w.length + key.length⟩ := not_box k2 (by decide) (by decide)
    have hkey := (scalar_piece (A := A) (B := t ++ B) (p := a.length + w.length) (n := key.length) rfl (by omega) rfl hn k1).1
    have e3 : A ++ [⟨a.length + w.length, a.length + w.length + key.length⟩] ++ (t ++ B) =
      A ++ (⟨a.length + w.length, a.length + w.length + key.length⟩ :: t) ++ B := by simp
    rw [e3] at hkey
    refine ⟨?_, ⟨_, at_index A _ t B, k2⟩, ?_, by simp; omega⟩
    · have wide : Piece _ _ (a.length + w.length) (key.length + b'.length) A.length _ := hkey.widen (Nat.le_refl _) (by omega)
      have := wide.append (n' := s.length) (t' := t) (by
        have := h1
        simpa [Nat.add_assoc] using this)
      refine Piece.widen (p := a.length + w.length) (n := key.length + b'.length + 1 + s.length) ?_ (by omega) (by simp; omega)
      simpa using this
    · have : After _ _ (A.length + 1) (A.length + 1 + t.length) := h2
      rw [List.length_cons, show A.length + (t.length + 1) = A.length + 1 + t.length by omega]; exact this
  | lastMember _ ih =>
    intro a b A B ha hA
    obtain ⟨h1, ⟨e, h2, h3⟩, h4, h5⟩ := ih a b A B ha hA
    exact ⟨h1, .cons h2 h3 h4 (by omega) .nil⟩
  | @members p s s' k t t' _ _ ih ih' =>
    intro a b A B ha hA; subst ha; subst hA
    have e1 : a ++ (s ++ ch ',' :: s') ++ b = a ++ s ++ (ch ',' :: s' ++ b) := by simp
    have e1' : a ++ (s ++ ch ',' :: s') ++ b = (a ++ s ++ [ch ',']) ++ s' ++ b := by simp
    have e2 : A ++ (t ++ t') ++ B = A ++ t ++ (t' ++ B) := by simp
    have e2' : A ++ (t ++ t') ++ B = (A ++ t) ++ t' ++ B := by simp
    obtain ⟨h1, ⟨e, h2, h3⟩, h4, h5⟩ := ih a (ch ',' :: s' ++ b) A (t' ++ B) rfl rfl
    obtain ⟨h1', h2'⟩ := ih' (a ++ s ++ [ch ',']) b (A ++ t) B (by simp [Nat.add_assoc]) (by simp)
    rw [← e1, ← e2] at h1; rw [← e2] at h2; rw [← e1] at h3; rw [← e1, ← e2] at h4; rw [← e1', ← e2'] at h1' h2'
    refine ⟨?_, ?_⟩
    · have := h1.append h1'
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · refine .cons h2 h3 h4 (by omega) ?_
      have h2'' : Pairs _ _ (A.length + t.length) (A.length + t.length + t'.length) := h2'
      rw [List.length_append, ← Nat.add_assoc]; exact h2''

/-- **Every document's tape is well formed.** -/
theorem Document.wellFormed {src : List Byte} {t : List Entry} (h : Document src t) : WellFormed src t := by
  obtain ⟨p, s, _⟩ := shape h [] [] [] [] rfl rfl
  simp only [List.nil_append, List.append_nil] at p s
  refine ⟨by simpa using s, fun j e he => by simpa using p.entries j e he, fun j e he ha => by simpa using p.arrays j e he ha,
    fun j e he ha => by simpa using p.objects j e he ha, p.ordered⟩

end VJson
