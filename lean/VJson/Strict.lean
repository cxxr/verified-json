import VJson.Contract
import VJson.KeyFacts

/-! `StrictOK` leaves no choice either, and with a tape as long as the input the
    answer is simply whether the input is a document that repeats no key. -/

namespace VJson

variable {w w' : Nat} {src : List Byte} {cap : Nat} {m : Mem w} {a : BitVec w} {r : BitVec 32} {m' : Mem w'} {a' : BitVec w'} {r' : BitVec 32}

/-! ## The definitions say what they should

`Repeats` and `Spare` speak about the key list of an object. They would say
nothing about an object without one, so it matters that there is none. -/

theorem Pairs.keys {t : List Entry} {i j : Nat} (h : Pairs src t i j) : ∃ ks, Keys src t i j ks := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | cons _ _ a b _ ih => obtain ⟨ks, h⟩ := ih; exact ⟨_, .cons a b h⟩

/-- **Every object of a document has exactly one list of keys**, and they are strings. -/
theorem Document.keys {t : List Entry} (d : Document src t) {j : Nat} {o : Entry} (h : t[j]? = some o) (ho : IsObject src o) :
    ∃ ks, ObjectKeys src t j ks ∧ (∀ ks', ObjectKeys src t j ks' → ks' = ks) ∧ ∀ i ∈ ks, IsString src (ent t i) := by
  have p := d.wellFormed.objects j o h ho
  obtain ⟨ks, hk⟩ := p.keys
  exact ⟨ks, ⟨o, h, ho, hk⟩, fun ks' h' => h'.unique ⟨o, h, ho, hk⟩, hk.strings p⟩

/-- Two keys are the same exactly when the string decoder gives the same bytes for both. -/
theorem Document.sameText {t : List Entry} (d : Document src t) {j : Nat} {ks : List Nat} (h : ObjectKeys src t j ks) {x y : Nat} (hx : x ∈ ks) (hy : y ∈ ks) :
    SameText src (ent t x) (ent t y) ↔
      unesc (slice src ((ent t x).start + 1) ((ent t x).stop - 1)) = unesc (slice src ((ent t y).start + 1) ((ent t y).stop - 1)) := by
  have ok := h.ok d.wellFormed
  have ax := (pts_spec (ok _ (List.mem_map_of_mem hx))).chars.1
  have ay := (pts_spec (ok _ (List.mem_map_of_mem hy))).chars.1
  constructor
  · rintro ⟨d, h1, h2⟩; rw [unesc_chars h1, unesc_chars h2]
  · intro e; rw [unesc_chars ax, unesc_chars ay] at e; exact ⟨_, ax, e ▸ ay⟩

/-! ## One answer -/

/-- `src` is a document in which no object repeats a key. -/
def StrictDocument (src : List Byte) (t : List Entry) : Prop := Document src t ∧ ∀ j i, ¬ Repeats src t j i

theorem StrictOK.enough (h : StrictOK src cap m a r) (hc : src.length ≤ cap) : r ≠ 0 := by
  rintro rfl
  rcases h with ⟨h, _⟩ | ⟨_, ⟨i, h⟩ | ⟨t, j, d, h, _⟩⟩ | ⟨off, h, _⟩
  · simp at h
  · have := h.short; omega
  · exact h (d.spare hc j)
  · simp at h; omega

/-- **Yes or no.** With enough room, the result is positive exactly for the documents that repeat no key. -/
theorem StrictOK.iff (h : StrictOK src cap m a r) (hc : src.length ≤ cap) : 0 < r.toInt ↔ ∃ t, StrictDocument src t := by
  constructor
  · intro hr
    rcases h with ⟨_, t, d, _, _, _, h⟩ | ⟨e, _⟩ | ⟨off, e, _⟩
    · exact ⟨t, d, fun j i => (h j).2 i⟩
    · rw [e] at hr; simp at hr
    · omega
  · rintro ⟨t, d, no⟩
    have h0 := h.enough hc
    rcases h with ⟨h, _⟩ | ⟨e, _⟩ | ⟨off, _, ⟨h, _⟩ | ⟨u, j, i, _, d', h, _⟩⟩
    · exact h
    · exact absurd e h0
    · exact absurd d (h.2.2.2 t)
    · cases d.unique d'; exact absurd h.1 (no j i)

theorem FirstRepeat.unique {t : List Entry} {j i j' i' : Nat} (h : FirstRepeat src t j i) (h' : FirstRepeat src t j' i') : j = j' ∧ i = i' := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h1', h2', h3'⟩ := h'
  have hj : j = j' := by
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact absurd h1 (h3' j h i)
    · exact h
    · exact absurd h1' (h3 j' h i')
  subst hj
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact absurd h1 (h2' i h)
  · exact h
  · exact absurd h1' (h2 i' h)

/-- **One answer.** Two outcomes for the same input and capacity agree on the result. -/
theorem StrictOK.unique (h : StrictOK src cap m a r) (h' : StrictOK src cap m' a' r') : r = r' := by
  -- which of the five outcomes it is, without the memory
  have cases_ : ∀ {w : Nat} {m : Mem w} {a : BitVec w} {r : BitVec 32}, StrictOK src cap m a r →
      (∃ t, Document src t ∧ t.length ≤ cap ∧ r = .ofNat 32 t.length ∧ ∀ j, Spare src t cap j ∧ ∀ i, ¬ Repeats src t j i) ∨
      (r = 0 ∧ ∃ i, NeedsMore src cap i) ∨
      (r = 0 ∧ ∃ t j, Document src t ∧ ¬ Spare src t cap j ∧ ∀ j' < j, ∀ i, ¬ Repeats src t j' i) ∨
      (∃ off : Nat, r.toInt = -((off : Int) + 1) ∧ StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i) ∨
      (∃ t j i e, r.toInt = -((e.start : Int) + 1) ∧ Document src t ∧ FirstRepeat src t j i ∧ (∀ j' ≤ j, Spare src t cap j') ∧ t[i]? = some e ∧ t.length ≤ cap) := by
    intro w m a r h
    rcases h with ⟨_, t, d, h1, h2, _, h3⟩ | ⟨e, h | h⟩ | ⟨off, e, h | ⟨t, j, i, e', d, h1, h2, h3, rfl⟩⟩
    · exact .inl ⟨t, d, h1, h2, h3⟩
    · exact .inr (.inl ⟨e, h⟩)
    · exact .inr (.inr (.inl ⟨e, h⟩))
    · exact .inr (.inr (.inr (.inl ⟨off, e, h⟩)))
    · obtain ⟨ks, _, _, _, hk, _⟩ := id h1.1
      have := h2 j (Nat.le_refl _) ks hk
      exact .inr (.inr (.inr (.inr ⟨t, j, i, e', e, d, h1, h2, h3, by omega⟩)))
  have more : ∀ {i t}, NeedsMore src cap i → Document src t → t.length ≤ cap → False := fun h d hl => by have := h.too_long d; omega
  have ends : ∀ {i off}, NeedsMore src cap i → StopsAt src off → (∀ i ≤ off, ¬ NeedsMore src cap i) → False := by
    intro i off hi hs hf
    by_cases hio : i ≤ off
    · exact hf i hio hi
    · exact hs.2.2.1 (by have := hi.1; omega) (hi.2.1.shorter (by omega))
  rcases cases_ h with ⟨t, d, l, e, g⟩ | ⟨e, i, g⟩ | ⟨e, t, j, d, g1, g2⟩ | ⟨off, e, g1, g2⟩ | ⟨t, j, i, x, e, d, g1, g2, g3, l⟩ <;>
    rcases cases_ h' with ⟨t', d', l', e', g'⟩ | ⟨e', i', g'⟩ | ⟨e', t', j', d', g1', g2'⟩ | ⟨off', e', g1', g2'⟩ | ⟨t', j', i', x', e', d', g1', g2', g3', l'⟩
  · rw [e, e', d.unique d']
  · exact (more g' d l).elim
  · cases d.unique d'; exact absurd (g j').1 g1'
  · exact absurd d (g1'.2.2.2 t)
  · cases d.unique d'; exact absurd g1'.1 ((g j').2 i')
  · exact (more g d' l').elim
  · rw [e, e']
  · rw [e, e']
  · exact (ends g g1' g2').elim
  · exact (more g d' l').elim
  · cases d.unique d'; exact absurd (g' j).1 g1
  · rw [e, e']
  · rw [e, e']
  · exact absurd d (g1'.2.2.2 t)
  · cases d.unique d'
    rcases Nat.lt_or_ge j' j with hj | hj
    · exact absurd g1'.1 (g2 j' hj i')
    · exact absurd (g2' j hj) g1
  · exact absurd d' (g1.2.2.2 t')
  · exact (ends g' g1 g2).elim
  · exact absurd d' (g1.2.2.2 t')
  · cases g1.unique g1'; exact BitVec.eq_of_toInt_eq (by rw [e, e'])
  · exact absurd d' (g1.2.2.2 t')
  · cases d.unique d'; exact absurd g1.1 ((g' j).2 i)
  · exact (more g' d l).elim
  · cases d.unique d'
    rcases Nat.lt_or_ge j j' with hj | hj
    · exact absurd g1.1 (g2' j hj i)
    · exact absurd (g2 j' hj) g1'
  · exact absurd d (g1'.2.2.2 t)
  · cases d.unique d'
    obtain ⟨rfl, rfl⟩ := g1.unique g1'
    rw [g3, Option.some.injEq] at g3'; subst g3'
    exact BitVec.eq_of_toInt_eq (by rw [e, e'])

/-- And the same tape: same input and capacity, any two targets, memories and addresses. -/
theorem StrictOK.same_tape (h : StrictOK src cap m a r) (h' : StrictOK src cap m' a' r') (hr : 0 < r.toInt) : ∀ j < r.toNat,
    m.load32 (a + .ofNat w (8 * j)) = m'.load32 (a' + .ofNat w' (8 * j)) ∧ m.load32 (a + .ofNat w (8 * j + 4)) = m'.load32 (a' + .ofNat w' (8 * j + 4)) := by
  intro j hj
  cases h.unique h'
  rcases h with ⟨_, t, d, _, l, ti, _⟩ | ⟨z, _⟩ | ⟨off, z, _⟩
  · rcases h' with ⟨_, t', d', _, _, ti', _⟩ | ⟨z, _⟩ | ⟨off, z, _⟩
    · cases d.unique d'
      have hj' : j < t.length := by rw [l, BitVec.toNat_ofNat] at hj; exact Nat.lt_of_lt_of_le hj (Nat.mod_le _ _)
      have g := List.getElem?_eq_getElem hj'
      exact ⟨(ti j _ g).1.trans (ti' j _ g).1.symm, (ti j _ g).2.trans (ti' j _ g).2.symm⟩
    · rw [z] at hr; simp at hr
    · omega
  · rw [z] at hr; simp at hr
  · omega

/-- When the strict parser rejects, the other one accepts exactly if the input is a document, so exactly if a key was repeated. -/
theorem StrictOK.tells {m : Mem w} {a : BitVec w} {m₀' m' : Mem w'} {a' : BitVec w'} {r r' : BitVec 32} (h : StrictOK src cap m a r) (h' : ParseOK src cap m₀' m' a' r')
    (hr : r.toInt < 0) : 0 < r'.toInt ↔ ∃ t, Document src t := by
  refine ⟨fun hp => ?_, fun ⟨t, d⟩ => ?_⟩
  · rcases h' with ⟨_, t, d, _⟩ | ⟨e, _⟩ | ⟨_, e, _⟩
    · exact ⟨t, d⟩
    · rw [e] at hp; simp at hp
    · omega
  · rcases h' with ⟨h', _⟩ | ⟨_, _, hi⟩ | ⟨_, _, hs, _⟩
    · exact h'
    · rcases h with ⟨h, _⟩ | ⟨e, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨u, j, _, _, d', f, sp, _⟩⟩
      · omega
      · rw [e] at hr; simp at hr
      · exact absurd d (h.2.2.2 t)
      · obtain ⟨ks, _, _, _, hk, _⟩ := id f.1
        have := sp j (Nat.le_refl _) ks hk; have := hi.too_long d'; omega
    · exact absurd d (hs.2.2.2 t)

end VJson
