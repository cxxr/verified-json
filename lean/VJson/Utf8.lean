import VJson.Lexical

/-! Accepted input is well-formed UTF-8, and so is the text of every string in it. -/

namespace VJson

/-- `s` is the UTF-8 encoding of some sequence of scalar values. -/
def IsUtf8 (s : List Byte) : Prop := ∃ cs : List Nat, (∀ c ∈ cs, IsScalar c) ∧ s = cs.flatMap utf8

theorem wf_nil : IsUtf8 [] := ⟨[], by simp, rfl⟩
theorem wf_app {a b} (h : IsUtf8 a) (h' : IsUtf8 b) : IsUtf8 (a ++ b) := by
  obtain ⟨c, h1, rfl⟩ := h; obtain ⟨d, h2, rfl⟩ := h'
  exact ⟨c ++ d, fun x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x), by simp⟩
theorem wf_scalar {c} (h : IsScalar c) : IsUtf8 (utf8 c) := ⟨[c], by simpa using h, by simp⟩
theorem wf_ascii1 {b : Byte} (h : b < 0x80) : IsUtf8 [b] := by
  have hb : b.toNat < 128 := by simpa [BitVec.lt_def] using h
  refine ⟨[b.toNat], by simp [IsScalar]; omega, ?_⟩
  simp [utf8, hb]
theorem wf_ascii {s : List Byte} (h : ∀ b ∈ s, b < 0x80) : IsUtf8 s := by
  induction s with
  | nil => exact wf_nil
  | cons b s ih => exact wf_app (a := [b]) (wf_ascii1 (h b (by simp))) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem wf_cons {b : Byte} {s} (h : b < 0x80) (h' : IsUtf8 s) : IsUtf8 (b :: s) := wf_app (a := [b]) (wf_ascii1 h) h'

theorem ws_ascii : ∀ b, IsWs b → b < 0x80 := by decide
theorem digit_ascii : ∀ b, IsDigit b → b < 0x80 := by decide
theorem hex_ascii : ∀ b, IsHex b → b < 0x80 := by decide
theorem esc_ascii : ∀ e, simpleEscape e ≠ none → e < 0x80 := by decide
theorem esc_out (e : Byte) : ∀ v ∈ simpleEscape e, v < 0x80 := by
  have key : ∀ e, (match simpleEscape e with | some v => decide (v < 0x80) | none => true) = true := by decide
  intro v hv
  have := key e
  rw [show simpleEscape e = some v from hv] at this
  simpa using this

/-- Both the raw inside of a string and the text it stands for are well-formed UTF-8. -/
theorem wf_chars {s d} (h : Chars s d) : IsUtf8 s ∧ IsUtf8 d := by
  induction h with
  | nil => exact ⟨wf_nil, wf_nil⟩
  | plain h _ _ _ _ ih => exact ⟨wf_app (wf_scalar h) ih.1, wf_app (wf_scalar h) ih.2⟩
  | @escape e v s d h _ ih => exact ⟨wf_cons (by decide) (wf_cons (esc_ascii e (by rw [h]; simp)) ih.1), wf_cons (esc_out e v h) ih.2⟩
  | unicode h hs _ ih =>
    obtain ⟨a, b, c, d, _⟩ := hex4_eq.mp h
    exact ⟨wf_cons (by decide) <| wf_cons (by decide) <| wf_cons (hex_ascii _ a) <| wf_cons (hex_ascii _ b) <| wf_cons (hex_ascii _ c) <|
      wf_cons (hex_ascii _ d) ih.1, wf_app (wf_scalar hs) ih.2⟩
  | pair h h1 h2 h' h3 h4 _ ih =>
    obtain ⟨a, b, c, d, _⟩ := hex4_eq.mp h
    obtain ⟨a', b', c', d', _⟩ := hex4_eq.mp h'
    exact ⟨wf_cons (by decide) <| wf_cons (by decide) <| wf_cons (hex_ascii _ a) <| wf_cons (hex_ascii _ b) <| wf_cons (hex_ascii _ c) <|
      wf_cons (hex_ascii _ d) <| wf_cons (by decide) <| wf_cons (by decide) <| wf_cons (hex_ascii _ a') <| wf_cons (hex_ascii _ b') <|
      wf_cons (hex_ascii _ c') <| wf_cons (hex_ascii _ d') ih.1, wf_app (wf_scalar (.inr (by omega))) ih.2⟩

theorem wf_number {s} (h : Number s) : IsUtf8 s := by
  obtain ⟨m, i, f, e, hm, ⟨⟨_, hi⟩, _⟩, hf, he, rfl⟩ := h
  refine wf_ascii ?_
  have h1 : ∀ b ∈ m, b < 0x80 := by rcases hm with rfl | rfl <;> simp
  have h2 : ∀ b ∈ f, b < 0x80 := by
    rcases hf with rfl | ⟨d, ⟨_, hd⟩, rfl⟩
    · simp
    · intro b hb; simp only [List.mem_cons] at hb; rcases hb with rfl | hb; decide; exact digit_ascii b (hd b hb)
  have h3 : ∀ b ∈ e, b < 0x80 := by
    rcases he with rfl | ⟨c, g, d, hc, hg, ⟨_, hd⟩, rfl⟩
    · simp
    · intro b hb; simp only [List.cons_append, List.mem_cons, List.mem_append] at hb
      rcases hb with rfl | hb | hb
      · rcases hc with rfl | rfl <;> decide
      · rcases hg with rfl | rfl | rfl <;> simp at hb <;> subst hb <;> decide
      · exact digit_ascii b (hd b hb)
  intro b hb
  simp only [List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact h1 b hb
  · exact digit_ascii b (hi b hb)
  · exact h2 b hb
  · exact h3 b hb

theorem wf_str {s} (h : Str s) : IsUtf8 s := by
  obtain ⟨b, d, h, rfl⟩ := h
  exact wf_cons (by decide) (wf_app (wf_chars h).1 (wf_ascii1 (by decide)))

theorem wf_ws {s} (h : Ws s) : IsUtf8 s := wf_ascii fun b hb => ws_ascii b (h b hb)

theorem wf_parses {part p s k t} (h : Parses part p s k t) : IsUtf8 s := by
  induction h with
  | literal h => rcases h with rfl | rfl | rfl <;> exact wf_ascii (by decide)
  | number h => exact wf_number h
  | string h => exact wf_str h
  | emptyArray h | emptyObject h => exact wf_cons (by decide) (wf_app (wf_ws h) (wf_ascii1 (by decide)))
  | array _ ih | object _ ih => exact wf_cons (by decide) (wf_app ih (wf_ascii1 (by decide)))
  | item h _ h' ih => exact wf_app (wf_app (wf_ws h) ih) (wf_ws h')
  | lastElement _ ih | lastMember _ ih => exact ih
  | element _ _ ih ih' | members _ _ ih ih' => exact wf_app ih (wf_cons (by decide) ih')
  | member h hk h' _ ih => exact wf_app (wf_app (wf_app (wf_ws h) (wf_str hk)) (wf_ws h')) (wf_cons (by decide) ih)

/-- **An accepted document is well-formed UTF-8.** -/
theorem Document.utf8 {src t} (d : Document src t) : IsUtf8 src := wf_parses d

end VJson
