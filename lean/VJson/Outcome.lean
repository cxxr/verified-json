import VJson.Viable
import VJson.Tape

/-! `ParseOK` leaves no choice: the input and the capacity determine the
    result, and the tape when there is one. So nothing else, such as what the
    tape's memory held before, can influence either. -/

namespace VJson

variable {w w' : Nat}

theorem Viable.shorter {src : List Byte} {i j : Nat} (h : Viable (src.take j)) (hij : i ≤ j) : Viable (src.take i) := by
  obtain ⟨rest, t, d⟩ := h
  have e : src.take j = src.take i ++ (src.take j).drop i := by
    have := List.take_append_drop i (src.take j)
    rw [List.take_take, Nat.min_eq_left hij] at this; exact this.symm
  rw [e, List.append_assoc] at d
  exact ⟨_, t, d⟩

/-- Entry number `n` starts at byte `n` or later. -/
theorem start_ge {src : List Byte} {t : List Entry} (h : WellFormed src t) : ∀ (n : Nat) (e : Entry), t[n]? = some e → n ≤ e.start := by
  intro n
  induction n with
  | zero => intro e _; omega
  | succ n ih =>
    intro e he
    have hlt := (List.getElem?_eq_some_iff.mp he)
    obtain ⟨h1, h2⟩ := hlt
    have hp := ih t[n] (List.getElem?_eq_getElem (by omega))
    have := (List.pairwise_iff_getElem.mp h.ordered n (n + 1) (by omega) h1 (by omega)).1
    rw [h2] at this; omega

/-- No document has more entries than bytes. -/
theorem Document.length_le {src : List Byte} {t : List Entry} (h : Document src t) : t.length ≤ src.length := by
  have w := h.wellFormed
  refine Nat.le_of_not_lt fun hlt => ?_
  have h1 : t[src.length]? = some t[src.length] := List.getElem?_eq_getElem hlt
  have h2 := start_ge w _ _ h1
  have h3 : t[src.length].start < src.length := by
    have at_ : ∀ c, src[t[src.length].start]? = some c → t[src.length].start < src.length := fun c e => (List.getElem?_eq_some_iff.mp e).1
    cases w.entries _ _ h1 with
    | box a _ _ => rcases a with a | a <;> exact at_ _ a
    | string a _ _ _ _ => exact at_ _ a
    | literal a _ _ _ => rcases a with a | a | a <;> exact at_ _ a
    | number a _ _ _ => rcases a with a | ⟨_, a, _⟩ <;> exact at_ _ a
  omega

/-- A tape as long as the input is never too short. -/
theorem NeedsMore.short {src : List Byte} {cap i : Nat} (h : NeedsMore src cap i) : cap < src.length := by
  obtain ⟨h1, ⟨rest, t, d⟩, h2⟩ := h
  obtain ⟨e, he, hs⟩ := h2 rest t d
  have := start_ge d.wellFormed cap e he
  omega

/-- If the input is a document after all, its tape does not fit. -/
theorem NeedsMore.too_long {src : List Byte} {cap i : Nat} (h : NeedsMore src cap i) {t : List Entry} (d : Document src t) :
    cap < t.length := by
  rw [← List.take_append_drop i src] at d
  obtain ⟨e, he, _⟩ := h.2.2 _ t d
  exact (List.getElem?_eq_some_iff.mp he).1

theorem ParseOK.enough {src : List Byte} {cap : Nat} {m₀ m : Mem w} {a : BitVec w} {r : BitVec 32} (h : ParseOK src cap m₀ m a r)
    (hc : src.length ≤ cap) : r ≠ 0 := by
  rintro rfl
  rcases h with ⟨h, _⟩ | ⟨_, i, h⟩ | ⟨off, h, _⟩
  · simp at h
  · have := h.short; omega
  · simp at h; omega

theorem StopsAt.unique {src : List Byte} {i j : Nat} (h : StopsAt src i) (h' : StopsAt src j) : i = j := by
  have key : ∀ {i j}, StopsAt src i → StopsAt src j → ¬ i < j := by
    intro i j h h' hij
    exact h.2.2.1 (by have := h'.1; omega) (h'.2.1.shorter (by omega))
  have := key h h'; have := key h' h; omega

/-- **One answer.** Two outcomes for the same input and capacity agree on the
    result, whatever the address, the memory or the target was. -/
theorem ParseOK.unique {src : List Byte} {cap : Nat} {m₀ m : Mem w} {a : BitVec w} {r : BitVec 32} {m₀' m' : Mem w'} {a' : BitVec w'}
    {r' : BitVec 32} (h : ParseOK src cap m₀ m a r) (h' : ParseOK src cap m₀' m' a' r') : r = r' := by
  have sym : ∀ {w w' : Nat} {m₀ m : Mem w} {a : BitVec w} {r : BitVec 32} {m₀' m' : Mem w'} {a' : BitVec w'} {r' : BitVec 32},
      ParseOK src cap m₀ m a r → ParseOK src cap m₀' m' a' r' → 0 < r.toInt → r = r' := by
    intro w w' m₀ m a r m₀' m' a' r' h h' hr
    rcases h with ⟨_, t, d, hl, e, _⟩ | ⟨e, _⟩ | ⟨off, e, _⟩
    · rcases h' with ⟨_, u, d', _, e', _⟩ | ⟨_, i, hi⟩ | ⟨off, _, hs, _⟩
      · rw [e, e', d.unique d']
      · have := hi.too_long d; omega
      · exact absurd d (hs.2.2.2 t)
    · rw [e] at hr; simp at hr
    · omega
  by_cases hr : 0 < r.toInt
  · exact sym h h' hr
  by_cases hr' : 0 < r'.toInt
  · exact (sym h' h hr').symm
  rcases h with ⟨h, _⟩ | ⟨e, i, hi⟩ | ⟨off, e, hs, hf⟩
  · exact absurd h hr
  · rcases h' with ⟨h', _⟩ | ⟨e', _⟩ | ⟨off, _, hs, hf⟩
    · exact absurd h' hr'
    · rw [e, e']
    · exfalso
      by_cases hio : i ≤ off
      · exact hf i hio hi
      · exact hs.2.2.1 (by have := hi.1; omega) (hi.2.1.shorter (by omega))
  · rcases h' with ⟨h', _⟩ | ⟨_, i, hi⟩ | ⟨off', e', hs', _⟩
    · exact absurd h' hr'
    · exfalso
      by_cases hio : i ≤ off
      · exact hf i hio hi
      · exact hs.2.2.1 (by have := hi.1; omega) (hi.2.1.shorter (by omega))
    · have := hs.unique hs'
      subst this
      exact BitVec.eq_of_toInt_eq (by rw [e, e'])

/-- And there always is one: for every input, either it is a document or there is exactly one place where it stops being one. -/
theorem document_or_stops (src : List Byte) : (∃ t, Document src t) ∨ ∃ off, StopsAt src off := by
  -- run the automaton with more room than any tape needs
  obtain ⟨y, h, hy⟩ : ∃ y, Reach (src.length + 1) (.init src) y ∧ y.st.live = false := by
    have go : ∀ n x, Good src (src.length + 1) x → x.fuel ≤ n → ∃ y, Reach (src.length + 1) x y ∧ y.st.live = false := by
      intro n
      induction n with
      | zero =>
        intro x g hf
        cases hl : x.st.live with
        | false => exact ⟨x, .refl, hl⟩
        | true => simp only [Cfg.fuel, hl, ite_true] at hf; split at hf <;> omega
      | succ n ih =>
        intro x g hf
        cases hl : x.st.live with
        | false => exact ⟨x, .refl, hl⟩
        | true =>
          have := fuel_adv g hl
          obtain ⟨y, r, hy⟩ := ih _ (good_adv g hl) (by omega)
          exact ⟨y, .step hl r, hy⟩
    exact go _ _ (good_init _ _) (Nat.le_refl _)
  cases hs : y.st <;> rw [hs] at hy <;> first | (cases hy; done) | skip
  · exact .inl ⟨_, sound h hs⟩
  · obtain ⟨off, _, h', _⟩ := reject_exact h hs; exact .inr ⟨off, h'⟩
  · obtain ⟨i, hi⟩ := full_exact h hs
    have := hi.short; omega

theorem Document.entry_bounds {src : List Byte} {t : List Entry} (d : Document src t) :
    ∀ e ∈ t, e.start < src.length ∧ 1 ≤ e.stop ∧ e.stop ≤ src.length := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have w := d.wellFormed
  have hl := d.length_le
  have at_ : ∀ {i c}, src[i]? = some c → i < src.length := fun e => (List.getElem?_eq_some_iff.mp e).1
  cases w.entries j t[j] (List.getElem?_eq_getElem hj) with
  | box a b h => refine ⟨?_, by omega, by omega⟩; rcases a with a | a <;> (have := at_ a; omega)
  | string a b h _ _ => have := at_ a; omega
  | literal a b h _ => rcases a with a | a | a <;> (have := at_ a; omega)
  | number a b h _ => rcases a with a | ⟨_, a, _⟩ <;> (have := at_ a; omega)

/-- No offset on the tape is cut short by storing it in 32 bits. -/
theorem Document.fits {src : List Byte} {t : List Entry} (d : Document src t) (hn : src.length ≤ maxInput) : ∀ e ∈ t, e.start < 2 ^ 31 ∧ e.stop < 2 ^ 31 := by
  unfold maxInput at hn
  intro e he
  have := d.entry_bounds e he
  omega

end VJson
