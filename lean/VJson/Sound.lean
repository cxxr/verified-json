import VJson.Complete

/-! Anything the automaton accepts is a document in the grammar. -/

namespace VJson

def Accepts (cap : Nat) (x : Cfg) : Prop := ∃ y, Reach cap x y ∧ y.st = .accept

theorem Accepts.resume {cap x y} (h : Accepts cap x) (h' : Reach cap x y) : Accepts cap y := by
  obtain ⟨z, a, b⟩ := h; exact ⟨z, h'.resume a (by rw [b]; rfl), b⟩

theorem Accepts.adv {cap x} (h : Accepts cap x) (hl : x.st.live = true) : Accepts cap (x.adv cap) :=
  h.resume (.one hl rfl)

theorem Accepts.eq_of_dead {cap x} (h : Accepts cap x) (hl : x.st.live = false) : x.st = .accept := by
  obtain ⟨z, a, b⟩ := h
  cases a with
  | refl => exact b
  | step l _ => rw [l] at hl; cases hl

theorem not_accepts_full {cap x} (hs : x.st = .full) : ¬ Accepts cap x := by
  intro h; have := h.eq_of_dead (by rw [hs]; rfl); rw [hs] at this; cases this

/-- An accepting run never takes a step into `reject`. -/
theorem Accepts.next_ne {cap x} (h : Accepts cap x) (hl : x.st.live = true) : x.next ≠ .go .reject := by
  intro e
  have h' := h.adv hl
  have hs : (x.adv cap).st = .reject := by simp [Cfg.adv, e, Cfg.act]
  have := h'.eq_of_dead (by rw [hs]; rfl); rw [hs] at this; cases this

theorem Accepts.room {cap x s} (h : Accepts cap x) (hl : x.st.live = true) (hp : x.next = .push s) :
    x.tape.length < cap := by
  refine Nat.lt_of_not_le fun hk => not_accepts_full ?_ (h.adv hl)
  simp [Cfg.adv, hp, Cfg.act, show ¬ x.tape.length < cap by omega]

/-! ## Token by token -/

/-- States inside a token. Plain steps stay inside. -/
def St.inside : St → Bool
  | .str | .esc | .hexFirst | .hexD | .hex3 | .hex2 | .hex1 | .high2 | .high1 | .lowSlash | .lowU | .lowD
  | .lowX | .more1 | .more2 | .more3 | .moreE0 | .moreED | .moreF0 | .moreF4 => true
  | _ => false

def St.inNumber : St → Bool
  | .minus | .zero | .int | .dot | .frac | .exp | .expSign | .expDigits => true
  | _ => false

def St.inLiteral : St → Bool
  | .rue | .ue | .e | .alse | .lse | .se | .ull | .ll | .l => true
  | _ => false

/-- One of the three token families, which no plain step leaves. -/
def Family (f : St → Bool) : Prop :=
  ∀ s, f s = true → s.live = true ∧ (deltaEnd s = .go .reject ∨ deltaEnd s = .stopBefore) ∧ ∀ b, (delta s b).OnGo (fun t => t = .reject ∨ f t = true) ∧
    (delta s b = .stop ∨ delta s b = .stopBefore ∨ ∃ t, delta s b = .go t)

instance (a : Act) : Decidable (∃ t, a = .go t) := match a with
  | .go t => isTrue ⟨t, rfl⟩
  | .push _ | .stop | .stopBefore | .close | .colon | .comma => isFalse (by rintro ⟨_, h⟩; cases h)

theorem family_string : Family St.inside := by
  intro s h; cases s <;> first | (cases h; done) | exact ⟨rfl, by decide, by decide⟩
theorem family_number : Family St.inNumber := by
  intro s h; cases s <;> first | (cases h; done) | exact ⟨rfl, by decide, by decide⟩
theorem family_literal : Family St.inLiteral := by
  intro s h; cases s <;> first | (cases h; done) | exact ⟨rfl, by decide, by decide⟩

/-- An accepting run from inside a token gets to the end of that token. -/
theorem token_end {cap : Nat} {f : St → Bool} (hf : Family f) {x : Cfg} (hx : f x.st = true)
    (h : Accepts cap x) : ∃ w r s', x.rest = w ++ r ∧ lexRun x.st w = some s' ∧ f s' = true ∧
      ((∃ b r', r = b :: r' ∧ (delta s' b = .stop ∨ delta s' b = .stopBefore)) ∨
       r = [] ∧ deltaEnd s' = .stopBefore) := by
  generalize hn : x.rest.length = n
  induction n generalizing x with
  | zero =>
    have hr : x.rest = [] := List.length_eq_zero_iff.mp hn
    refine ⟨[], [], x.st, by simp [hr], rfl, hx, .inr ⟨rfl, ?_⟩⟩
    have := h.next_ne (hf _ hx).1
    simp only [Cfg.next, hr] at this
    exact (hf _ hx).2.1.resolve_left this
  | succ n ih =>
    obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil (l := x.rest) (by intro e; simp [e] at hn)
    obtain ⟨hl, _, hb⟩ := hf _ hx
    obtain ⟨h1, h2 | h2 | ⟨t, h2⟩⟩ := hb b
    · exact ⟨[], b :: r, x.st, by simp [hr], rfl, hx, .inl ⟨b, r, rfl, .inl h2⟩⟩
    · exact ⟨[], b :: r, x.st, by simp [hr], rfl, hx, .inl ⟨b, r, rfl, .inr h2⟩⟩
    · have hne := h.next_ne hl
      simp only [Cfg.next, hr, h2] at hne
      have ht : t ≠ .reject := fun e => hne (by rw [e])
      rw [h2] at h1
      have ht' : f t = true := h1.resolve_left ht
      have ha : x.adv cap = { x with st := t, pos := x.pos + 1, rest := r } := by
        simp [Cfg.adv, Cfg.next, hr, h2, Cfg.act]
      obtain ⟨w, r', s', e, h3, h4, h5⟩ := ih (x := x.adv cap) (by rw [ha]; exact ht') (h.adv hl)
        (by rw [ha]; simpa [hr] using hn)
      rw [ha] at e h3
      exact ⟨b :: w, r', s', by simp only [hr, List.cons_append]; exact congrArg _ e, by rw [lexRun_go h2 ht]; exact h3, h4, h5⟩

/-- What is left of a literal. -/
def St.left : St → List Byte
  | .rue => [ch 'r', ch 'u', ch 'e'] | .ue => [ch 'u', ch 'e'] | .e => [ch 'e']
  | .alse => [ch 'a', ch 'l', ch 's', ch 'e'] | .lse => [ch 'l', ch 's', ch 'e'] | .se => [ch 's', ch 'e']
  | .ull => [ch 'u', ch 'l', ch 'l'] | .ll => [ch 'l', ch 'l'] | .l => [ch 'l']
  | _ => []

theorem inv_literal {s s' : St} {w : List Byte} {c : Byte} (hs : s.inLiteral = true)
    (h : lexRun s w = some s') (hc : delta s' c = .stop) : w ++ [c] = s.left := by
  induction w generalizing s with
  | nil =>
    simp only [lexRun, Option.some.injEq] at h; subst h
    have key : ∀ c, delta s c = .stop → [c] = s.left := by
      cases s <;> first | (cases hs; done) | decide
    exact key c hc
  | cons b w ih =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    have key : ∀ b, (delta s b).OnGo fun t => t = .reject ∨ s.left = b :: t.left ∧ t.inLiteral = true := by
      cases s <;> first | (cases hs; done) | decide
    have := key b; rw [h1] at this
    obtain ⟨h4, h5⟩ := this.resolve_left h2
    rw [h4, List.cons_append, ih h5 h3]

/-- The scalar tokens a byte can open. -/
theorem startValue_cases (b : Byte) : startValue b = .go .reject ∨ b = ch '[' ∨ b = ch '{' ∨
    (b = ch '"' ∧ startValue b = .push .str) ∨
    (∃ s, startValue b = .push s ∧ s.numStart = true ∧ s.inNumber = true ∧ s ≠ .arrayStart ∧ s ≠ .objectStart) ∨
    (∃ s, startValue b = .push s ∧ s.inLiteral = true ∧ Literal (b :: s.left) ∧ s ≠ .arrayStart ∧ s ≠ .objectStart) := by
  unfold startValue
  split; · simp [*]
  split; · right; right; right; right; left; exact ⟨_, rfl, by decide⟩
  split; · right; right; right; right; left; exact ⟨_, rfl, by decide⟩
  split; · right; right; right; right; left; exact ⟨_, rfl, by decide⟩
  split; · right; right; right; right; right; subst b; exact ⟨_, rfl, rfl, by simp [Literal, St.left], by decide⟩
  split; · right; right; right; right; right; subst b; exact ⟨_, rfl, rfl, by simp [Literal, St.left], by decide⟩
  split; · right; right; right; right; right; subst b; exact ⟨_, rfl, rfl, by simp [Literal, St.left], by decide⟩
  split; · simp [*]
  split; · simp [*]
  · simp

/-- After a value only white space, a comma, a closing bracket or the end can follow. -/
theorem delim_after {cap : Nat} {x : Cfg} {c : Nat} (hs : x.st = endOf c) (h : Accepts cap x) : Delim x.rest := by
  intro b hb
  have hl : x.st.live = true := by rw [hs]; unfold endOf; repeat' split
                                   all_goals rfl
  have := h.next_ne hl
  obtain ⟨r, hr⟩ : ∃ r, x.rest = b :: r := by
    cases h : x.rest with
    | nil => simp [h] at hb
    | cons a r => simp only [h, List.head?_cons, Option.some.injEq] at hb; exact ⟨r, by rw [hb]⟩
  simp only [Cfg.next, hr, hs] at this
  have key : ∀ b, (delta .afterTop b = .go .reject ∨ IsDelim b) ∧ (delta .afterElement b = .go .reject ∨ IsDelim b) ∧
      (delta .afterMember b = .go .reject ∨ IsDelim b) := by decide
  obtain ⟨k1, k2, k3⟩ := key b
  revert this; unfold endOf; repeat' split
  all_goals intro this
  · exact k1.resolve_left this
  · exact k2.resolve_left this
  · exact k3.resolve_left this

/-- Every list splits into leading white space and the rest. -/
theorem split_ws (l : List Byte) : ∃ w r, l = w ++ r ∧ Ws w ∧ ∀ b, r.head? = some b → ¬ IsWs b := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp [Ws], by simp⟩
  | cons b l ih =>
    by_cases h : IsWs b
    · obtain ⟨w, r, rfl, hw, hr⟩ := ih
      exact ⟨b :: w, r, rfl, by simpa [Ws] using ⟨h, hw⟩, hr⟩
    · exact ⟨[], b :: l, rfl, by simp [Ws], by simpa using h⟩

/-- An accepting run that starts a string finishes one. -/
theorem string_of_accepts {cap : Nat} {x : Cfg} {r : List Byte} (hd : delta x.st (ch '"') = .push .str)
    (hr : x.rest = ch '"' :: r) (hl : x.st.live = true) (h : Accepts cap x) :
    ∃ s r', x.rest = s ++ r' ∧ Str s ∧
      Reach cap x (x.done s.length [⟨x.pos, x.pos + s.length⟩] r') := by
  have hk := h.room hl (s := .str) (by simp [Cfg.next, hr, hd])
  have ha : x.adv cap = x.inside .str x.after x.ctx r := by
    simp [Cfg.adv, Cfg.next, hr, hd, Cfg.act, hk, Cfg.inside]
  obtain ⟨w, r', s', e, h1, h2, h3⟩ := token_end family_string (x := x.adv cap) (by rw [ha]; rfl) (h.adv hl)
  rw [ha] at e h1; simp only [Cfg.inside] at e h1
  have key : (∀ b, (delta s' b = .stop → s' = .str ∧ b = ch '"') ∧ delta s' b ≠ .stopBefore) ∧ deltaEnd s' ≠ .stopBefore := by
    clear h1 h3; cases s' <;> first | (cases h2; done) | decide
  rcases h3 with ⟨b, r'', rfl, h3 | h3⟩ | ⟨_, h3⟩
  · obtain ⟨rfl, rfl⟩ := (key.1 b).1 h3
    obtain ⟨d, hd'⟩ := inv_chars h1
    refine ⟨ch '"' :: w ++ [ch '"'], r'', by simp [hr, e], ⟨w, d, hd', rfl⟩, ?_⟩
    simpa using reach_stop (cap := cap) (c := ch '"') (r := r'') hd (by decide) (by decide) h1 h3 (by simp [hr, e]) hk
  · exact absurd h3 (key.1 b).2
  · exact absurd h3 key.2

/-- What an accepting run says about the text ahead, for each part of the grammar. -/
def ValueGoal (cap n : Nat) : Prop := ∀ x : Cfg, x.rest.length = n → x.st = .value ∨ x.st = .arrayStart →
  x.after = endOf x.ctx → (∀ b, x.rest.head? = some b → ¬ IsWs b) →
  (x.st = .arrayStart → x.rest.head? ≠ some (ch ']')) → Accepts cap x →
  ∃ s r t, x.rest = s ++ r ∧ s ≠ [] ∧ Parses .value x.pos s x.tape.length t ∧ Reach cap x (x.done s.length t r)

/-- Leading white space, a value, and trailing white space. -/
def ItemGoal (cap n : Nat) : Prop := ∀ x : Cfg, x.rest.length = n → x.st = .value ∨ x.st = .arrayStart →
  x.after = endOf x.ctx → (x.st = .arrayStart → ∀ w r, Ws w → x.rest ≠ w ++ ch ']' :: r) → Accepts cap x →
  ∃ s r t, x.rest = s ++ r ∧ s ≠ [] ∧ (∀ b, r.head? = some b → ¬ IsWs b) ∧ Parses .item x.pos s x.tape.length t ∧
    Reach cap x (x.done s.length t r)

def ElementsGoal (cap n : Nat) : Prop := ∀ x : Cfg, x.rest.length = n → x.st = .value ∨ x.st = .arrayStart →
  x.after = endOf x.ctx → x.after = .afterElement →
  (x.st = .arrayStart → ∀ w r, Ws w → x.rest ≠ w ++ ch ']' :: r) → Accepts cap x →
  ∃ s r t, x.rest = s ++ ch ']' :: r ∧ Parses .elements x.pos s x.tape.length t ∧
    Reach cap x (x.done s.length t (ch ']' :: r))

def MembersGoal (cap n : Nat) : Prop := ∀ x : Cfg, x.rest.length = n → x.st = .key ∨ x.st = .objectStart →
  x.after = .afterKey → endOf x.ctx = .afterMember →
  (x.st = .objectStart → ∀ w r, Ws w → x.rest ≠ w ++ ch '}' :: r) → Accepts cap x →
  ∃ s r t, x.rest = s ++ ch '}' :: r ∧ Parses .members x.pos s x.tape.length t ∧
    Reach cap x { x.done s.length t (ch '}' :: r) with st := .afterMember, after := .afterMember }

theorem item_of_value {cap n : Nat} (ih : ∀ m ≤ n, ValueGoal cap m) : ItemGoal cap n := by
  intro x hn hs ha hne h
  obtain ⟨a, r, e, hw, hr⟩ := split_ws x.rest
  have h1 := ws_reach (cap := cap) (x := x) (by rcases hs with h | h <;> rw [h] <;> rfl) hw e
  obtain ⟨s, r₁, t, e₁, hs', hp, h2⟩ := ih r.length (by rw [← hn, e]; simp)
    { x with pos := x.pos + a.length, rest := r } rfl hs ha hr
    (fun hs hb => by
      cases r with
      | nil => simp at hb
      | cons b r => simp only [List.head?_cons, Option.some.injEq] at hb; subst hb; exact hne hs a r hw e)
    (h.resume h1)
  obtain ⟨b, r₂, e₂, hw₂, hr₂⟩ := split_ws r₁
  have h3 := ws_reach (cap := cap) (w := b) (r := r₂)
    (x := Cfg.done { x with pos := x.pos + a.length, rest := r } s.length t r₁)
    (by simp only [Cfg.done, ha]; exact skips_endOf _) hw₂ (by simp [Cfg.done, e₂])
  simp only at e₁
  refine ⟨a ++ s ++ b, r₂, t, by rw [e, e₁, e₂]; simp, by simp [hs'], hr₂, .item hw hp hw₂, ?_⟩
  have := (h1.trans h2).trans h3
  simpa [Cfg.done, Nat.add_assoc] using this

theorem elements_of_value {cap n : Nat} (ih : ∀ m ≤ n, ValueGoal cap m) : ElementsGoal cap n := by
  induction n using Nat.strongRecOn with
  | ind n rec =>
  intro x hn hs ha he hne h
  obtain ⟨s, r, t, e, hs', hr, hp, h1⟩ := item_of_value ih x hn hs ha hne h
  have h' := h.resume h1
  have hl : (x.done s.length t r).st.live = true := by simp [Cfg.done, he, St.live]
  have hnext := h'.next_ne hl
  cases r with
  | nil => simp [Cfg.next, Cfg.done, he, deltaEnd] at hnext
  | cons b r =>
    simp only [Cfg.next, Cfg.done, he, delta, hr b rfl, ite_false] at hnext
    by_cases hc : b = ch ','
    · subst hc
      have hd : delta .afterElement (ch ',') = .go .value := by decide
      have h2 : Reach cap (x.done s.length t (ch ',' :: r))
          { x with st := .value, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := r } := by
        refine .one hl ?_
        simp [Cfg.done, he, Cfg.adv, Cfg.next, hd, Cfg.act]
      have hlt : r.length < n := by rw [← hn, e]; simp; omega
      obtain ⟨s', r', t', e', hp', h3⟩ := rec r.length hlt (fun m hm => ih m (by omega))
        { x with st := .value, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := r } rfl (.inl rfl) ha he
        (by intro h; cases h) (h'.resume h2)
      simp only at e'
      refine ⟨s ++ ch ',' :: s', r', t ++ t', by rw [e, e']; simp, .element hp (by simpa using hp'), ?_⟩
      have := (h1.trans h2).trans h3
      simpa [Cfg.done, Nat.add_assoc, Nat.add_comm 1] using this
    · by_cases hc' : b = ch ']'
      · subst hc'; exact ⟨s, r, t, e, .lastElement hp, h1⟩
      · simp [hc, hc'] at hnext

theorem members_of_value {cap n : Nat} (ih : ∀ m ≤ n, ValueGoal cap m) : MembersGoal cap n := by
  induction n using Nat.strongRecOn with
  | ind n rec =>
  intro x hn hs ha he hne h
  have hskip : x.st.skips = true := by rcases hs with h | h <;> rw [h] <;> rfl
  have hl : x.st.live = true := by rcases hs with h | h <;> rw [h] <;> rfl
  -- white space, then the key
  obtain ⟨a, r, e, hw, hr⟩ := split_ws x.rest
  have h1 := ws_reach (cap := cap) (x := x) hskip hw e
  have a1 := h.resume h1
  have hq : ∃ r', r = ch '"' :: r' := by
    have hnext := a1.next_ne hl
    cases r with
    | nil => simp only [Cfg.next] at hnext; rcases hs with h | h <;> rw [h] at hnext <;> exact absurd rfl hnext
    | cons b r =>
      by_cases hb : b = ch '"'
      · exact ⟨r, by rw [hb]⟩
      · simp only [Cfg.next] at hnext
        rcases hs with h | h <;> rw [h] at hnext <;> simp only [delta, hr b rfl, hb, ite_false] at hnext
        · exact absurd rfl hnext
        · by_cases hb' : b = ch '}'
          · subst hb'; exact absurd e (hne h a r hw)
          · simp [hb'] at hnext
  obtain ⟨r', rfl⟩ := hq
  have hd : delta x.st (ch '"') = .push .str := by rcases hs with h | h <;> rw [h] <;> decide
  obtain ⟨key, r₁, e₁, hkey, h2⟩ := string_of_accepts (cap := cap)
    (x := { x with pos := x.pos + a.length, rest := ch '"' :: r' }) hd rfl hl a1
  -- white space and the colon
  obtain ⟨b, r₂, e₂, hw₂, hr₂⟩ := split_ws r₁
  have h3 := ws_reach (cap := cap) (w := b) (r := r₂)
    (x := Cfg.done { x with pos := x.pos + a.length, rest := ch '"' :: r' } key.length
      [⟨x.pos + a.length, x.pos + a.length + key.length⟩] r₁)
    (by simp [Cfg.done, ha, St.skips]) hw₂ (by simp [Cfg.done, e₂])
  have a3 := (a1.resume h2).resume h3
  have hc : ∃ r₃, r₂ = ch ':' :: r₃ := by
    have hnext := a3.next_ne (by simp [Cfg.done, ha, St.live])
    cases r₂ with
    | nil => simp [Cfg.next, Cfg.done, ha, deltaEnd] at hnext
    | cons c r₂ =>
      by_cases hc : c = ch ':'
      · exact ⟨r₂, by rw [hc]⟩
      · simp [Cfg.next, Cfg.done, ha, delta, hr₂ c rfl, hc] at hnext
  obtain ⟨r₃, rfl⟩ := hc
  let y : Cfg := { st := .value, after := .afterMember, ctx := x.ctx, pos := x.pos + a.length + key.length + b.length + 1,
                   tape := x.tape ++ [⟨x.pos + a.length, x.pos + a.length + key.length⟩], rest := r₃ }
  have h4 : Reach cap { Cfg.done { x with pos := x.pos + a.length, rest := ch '"' :: r' } key.length
      [⟨x.pos + a.length, x.pos + a.length + key.length⟩] r₁ with
        pos := x.pos + a.length + key.length + b.length, rest := ch ':' :: r₃ } y := by
    have hn : delta .afterKey (ch ':') = .colon := by decide
    refine .one (by simp [Cfg.done, ha, St.live]) ?_
    simp [Cfg.done, ha, Cfg.adv, Cfg.next, hn, Cfg.act, y]
  -- the value
  simp only at e₁
  have hlen : r₃.length < n := by
    have : key ≠ [] := by obtain ⟨_, _, _, rfl⟩ := hkey; simp
    have := List.length_pos_iff.mpr this
    rw [← hn, e, e₁, e₂]; simp; omega
  obtain ⟨s, r₄, t, e₄, hs', hr₄, hp, h5⟩ := item_of_value (fun m hm => ih m (by have : m ≤ r₃.length := hm; omega)) y rfl (.inl rfl) he.symm
    (by intro h; cases h) (a3.resume h4)
  have hm : Parses .member x.pos (a ++ key ++ b ++ ch ':' :: s) x.tape.length
      (⟨x.pos + a.length, x.pos + a.length + key.length⟩ :: t) := by
    refine .member hw hkey hw₂ ?_
    have : x.pos + (a ++ key ++ b).length + 1 = y.pos := by simp [y]; omega
    rw [this]; simpa [y] using hp
  have all := ((((h1.trans h2).trans h3).trans h4).trans h5)
  have a5 := h.resume all
  -- a comma and more members, or the end of the object
  have hnext := a5.next_ne rfl
  simp only [y] at e₄
  cases r₄ with
  | nil => simp [Cfg.next, Cfg.done, y, deltaEnd] at hnext
  | cons c r₄ =>
    simp only [Cfg.next, Cfg.done, y, delta, hr₄ c rfl, ite_false] at hnext
    by_cases hc : c = ch ','
    · subst hc
      let z : Cfg := { st := .key, after := .afterKey, ctx := x.ctx, pos := y.pos + s.length + 1,
                       tape := x.tape ++ ⟨x.pos + a.length, x.pos + a.length + key.length⟩ :: t, rest := r₄ }
      have h6 : Reach cap (y.done s.length t (ch ',' :: r₄)) z := by
        have hd : delta .afterMember (ch ',') = .comma := by decide
        refine .one rfl ?_
        simp [Cfg.done, Cfg.adv, Cfg.next, hd, Cfg.act, y, z]
      have hlt : r₄.length < n := by rw [e₄] at hlen; simp at hlen; omega
      obtain ⟨s', r₅, t', e₅, hp', h7⟩ := rec r₄.length hlt (fun m hm => ih m (by omega)) z rfl (.inl rfl) rfl he
        (by intro h; cases h) (a5.resume h6)
      simp only [z] at e₅
      refine ⟨a ++ key ++ b ++ ch ':' :: s ++ ch ',' :: s', r₅,
        ⟨x.pos + a.length, x.pos + a.length + key.length⟩ :: t ++ t', by rw [e, e₁, e₂, e₄, e₅]; simp, .members hm ?_, ?_⟩
      · have : x.pos + (a ++ key ++ b ++ ch ':' :: s).length + 1 = z.pos := by simp [y, z]; omega
        rw [this]; simpa [z] using hp'
      · have := (all.trans h6).trans h7
        have e : s.length + (2 + s'.length) = s.length + (s'.length + 2) := by omega
        simpa [Cfg.done, y, z, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1, e] using this
    · by_cases hc' : c = ch '}'
      · subst hc'
        refine ⟨a ++ key ++ b ++ ch ':' :: s, r₄, _, by rw [e, e₁, e₂, e₄]; simp, .lastMember hm, ?_⟩
        simpa [Cfg.done, y, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1] using all
      · simp [hc, hc'] at hnext

/-- Finish off a scalar or an empty container: a delimiter or the end follows. -/
theorem finish {cap : Nat} {x : Cfg} {s r : List Byte} {t : List Entry} (ha : x.after = endOf x.ctx)
    (h : Accepts cap x) (hr : Reach cap x (x.done s.length t r)) : Delim r :=
  delim_after (x := x.done s.length t r) (c := x.ctx) ha (h.resume hr)

theorem value_sound (cap n : Nat) : ValueGoal cap n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x hn hs ha hw hne h
  have hl : x.st.live = true := by rcases hs with h | h <;> rw [h] <;> rfl
  have hnext := h.next_ne hl
  cases hr : x.rest with
  | nil => simp only [Cfg.next, hr] at hnext; rcases hs with h | h <;> rw [h] at hnext <;> exact absurd rfl hnext
  | cons b r =>
  rw [hr] at hw hne
  have hd : delta x.st b = startValue b := by
    rcases hs with h | h <;> simp only [h, delta, hw b rfl, ite_false]
    have : b ≠ ch ']' := fun e => hne h (by rw [e]; rfl)
    simp [this]
  simp only [Cfg.next, hr, hd] at hnext
  have hrl : r.length < n := by rw [← hn, hr]; simp
  rcases startValue_cases b with h0 | rfl | rfl | ⟨rfl, h0⟩ | ⟨s₀, h0, h1, h2, h3, h4⟩ | ⟨s₀, h0, h1, h2, h3, h4⟩
  · exact absurd h0 hnext
  · -- array
    have hk := h.room hl (s := .arrayStart) (by simp only [Cfg.next, hr, hd]; decide)
    have p := push_array (cap := cap) hs hr hk
    have a1 := h.resume p
    by_cases hempty : ∃ w r', Ws w ∧ r = w ++ ch ']' :: r'
    · obtain ⟨w, r', hw', rfl⟩ := hempty
      refine ⟨ch '[' :: w ++ [ch ']'], r', _, by simp, by simp, .emptyArray hw', ?_⟩
      refine p.trans ((ws_reach (r := ch ']' :: r') rfl hw' rfl).trans ?_)
      exact close_reach (t := []) ha (c := ch ']') (by simp only [Cfg.inside]; decide) rfl
        (by simp only [Cfg.inside]; omega) (by simp [Cfg.inside]) (by simp [Cfg.inside]; omega)
    · obtain ⟨s, r', t, e, hp, q⟩ := elements_of_value (n := r.length) (fun m hm => ih m (by omega))
        (x.inside .arrayStart .afterElement (2 * (x.tape.length + 1)) r) rfl (.inr rfl) (endOf_array _).symm rfl
        (fun _ w r' hw' e => hempty ⟨w, r', hw', e⟩) a1
      simp only [Cfg.inside] at e
      refine ⟨ch '[' :: s ++ [ch ']'], r', _, by simp [e], by simp,
        .array (t := t) (by simpa [Cfg.inside] using hp), ?_⟩
      exact (p.trans q).trans (close_reach (t := t) ha (c := ch ']') (by simp only [Cfg.done, Cfg.inside]; decide) rfl
        (by simp only [Cfg.inside, Cfg.done]; omega) (by simp [Cfg.inside, Cfg.done]) (by simp [Cfg.inside, Cfg.done]; omega))
  · -- object
    have hk := h.room hl (s := .objectStart) (by simp only [Cfg.next, hr, hd]; decide)
    have p := push_object (cap := cap) hs hr hk
    have a1 := h.resume p
    by_cases hempty : ∃ w r', Ws w ∧ r = w ++ ch '}' :: r'
    · obtain ⟨w, r', hw', rfl⟩ := hempty
      refine ⟨ch '{' :: w ++ [ch '}'], r', _, by simp, by simp, .emptyObject hw', ?_⟩
      refine p.trans ((ws_reach (r := ch '}' :: r') rfl hw' rfl).trans ?_)
      exact close_reach (t := []) ha (c := ch '}') (by simp only [Cfg.inside]; decide) rfl
        (by simp only [Cfg.inside]; omega) (by simp [Cfg.inside]) (by simp [Cfg.inside]; omega)
    · obtain ⟨s, r', t, e, hp, q⟩ := members_of_value (n := r.length) (fun m hm => ih m (by omega))
        (x.inside .objectStart .afterKey (2 * (x.tape.length + 1) + 1) r) rfl (.inr rfl) rfl (endOf_object _)
        (fun _ w r' hw' e => hempty ⟨w, r', hw', e⟩) a1
      simp only [Cfg.inside] at e
      refine ⟨ch '{' :: s ++ [ch '}'], r', _, by simp [e], by simp,
        .object (t := t) (by simpa [Cfg.inside] using hp), ?_⟩
      exact (p.trans q).trans (close_reach (t := t) ha (c := ch '}') (by simp only [Cfg.done, Cfg.inside]; decide) rfl
        (by simp only [Cfg.inside, Cfg.done]; omega) (by simp [Cfg.inside, Cfg.done]) (by simp [Cfg.inside, Cfg.done]; omega))
  · -- string
    obtain ⟨s, r', e, hs', p⟩ := string_of_accepts (cap := cap) (x := x) (by rw [hd]; exact h0) hr hl h
    exact ⟨s, r', _, by rw [← hr, e], by obtain ⟨_, _, _, rfl⟩ := hs'; simp, .string hs', p⟩
  · -- number
    have hk := h.room hl (s := s₀) (by simp only [Cfg.next, hr, hd, h0])
    have hpush : x.adv cap = x.inside s₀ x.after x.ctx r := by
      simp [Cfg.adv, Cfg.next, hr, hd, h0, Cfg.act, hk, h3, h4, Cfg.inside]
    obtain ⟨w, r', s', e, g1, g2, g3⟩ := token_end family_number (x := x.adv cap) (by rw [hpush]; exact h2) (h.adv hl)
    rw [hpush] at e g1; simp only [Cfg.inside] at e g1
    have key : (∀ b, delta s' b ≠ .stop ∧ (delta s' b = .stopBefore → s'.numEnd = true ∧ IsDelim b)) ∧
        (deltaEnd s' = .stopBefore → s'.numEnd = true) := by
      clear g1 g3; cases s' <;> first | (cases g2; done) | decide
    have : s'.numEnd = true ∧ Delim r' := by
      rcases g3 with ⟨b, r'', rfl, g3 | g3⟩ | ⟨rfl, g3⟩
      · exact absurd g3 (key.1 b).1
      · exact ⟨((key.1 b).2 g3).1, delim_cons ((key.1 b).2 g3).2⟩
      · exact ⟨key.2 g3, by simp [Delim]⟩
    refine ⟨b :: w, r', _, by simp [e], by simp, .number (inv_number h0 h1 g1 this.1), ?_⟩
    simpa using reach_number (cap := cap) (hd.trans h0) h3 h4 g1 this.1 this.2 (by simp [hr, e]) hk
  · -- literal
    have hk := h.room hl (s := s₀) (by simp only [Cfg.next, hr, hd, h0])
    have hpush : x.adv cap = x.inside s₀ x.after x.ctx r := by
      simp [Cfg.adv, Cfg.next, hr, hd, h0, Cfg.act, hk, h3, h4, Cfg.inside]
    obtain ⟨w, r', s', e, g1, g2, g3⟩ := token_end family_literal (x := x.adv cap) (by rw [hpush]; exact h1) (h.adv hl)
    rw [hpush] at e g1; simp only [Cfg.inside] at e g1
    have key : (∀ b, delta s' b ≠ .stopBefore) ∧ deltaEnd s' ≠ .stopBefore := by
      clear g1 g3; cases s' <;> first | (cases g2; done) | decide
    rcases g3 with ⟨c, r'', rfl, g3 | g3⟩ | ⟨rfl, g3⟩
    · have hw := inv_literal h1 g1 g3
      refine ⟨b :: w ++ [c], r'', _, by simp [e], by simp, .literal (by rw [List.cons_append, hw]; exact h2), ?_⟩
      simpa using reach_stop (cap := cap) (hd.trans h0) h3 h4 g1 g3 (by simp [hr, e]) hk
    · exact absurd g3 (key.1 c)
    · exact absurd g3 key.2

/-! ## The parser as a whole -/

/-- An accepted input is a document, and the tape is the one the spec gives it. -/
theorem sound {cap : Nat} {src : List Byte} {y : Cfg} (h : Reach cap (.init src) y) (hy : y.st = .accept) :
    Document src y.tape := by
  have ha : Accepts cap (.init src) := ⟨y, h, hy⟩
  obtain ⟨s, r, t, e, _, hw, hp, p⟩ := item_of_value (fun m _ => value_sound cap m) (.init src) rfl (.inl rfl) rfl
    (by intro h; cases h) ha
  have a := ha.resume p
  have hnext := a.next_ne rfl
  cases r with
  | cons b r => simp [Cfg.next, Cfg.done, Cfg.init, delta, goIf, hw b rfl] at hnext
  | nil =>
    have q := h.unique (p.trans (.one rfl rfl)) (by rw [hy]; rfl) rfl
    simp only [Cfg.init, List.append_nil] at e
    rw [q, e]
    simpa [Cfg.done, Cfg.init, Cfg.adv, Cfg.next, deltaEnd, Cfg.act, Document] using hp

/-- A document is accepted, or its tape does not fit. -/
theorem complete_run {cap : Nat} {src : List Byte} {t : List Entry} (h : Document src t) :
    (t.length ≤ cap → ∃ y, Reach cap (.init src) y ∧ y.st = .accept ∧ y.tape = t) ∧
    (cap < t.length → ∃ y, Reach cap (.init src) y ∧ y.st = .full) := by
  have o := complete (cap := cap) h (.init src) [] (.inl rfl) rfl rfl (by simp [Cfg.init]) rfl (by simp [Delim])
  constructor
  · intro hk
    refine ⟨_, (o.1 (by simpa [Cfg.init] using hk)).trans (.one rfl rfl), ?_, ?_⟩
    · simp [Cfg.done, Cfg.init, Cfg.adv, Cfg.next, deltaEnd, Cfg.act]
    · simp [Cfg.done, Cfg.init, Cfg.adv, Cfg.next, deltaEnd, Cfg.act]
  · intro hk; exact o.2 (by simpa [Cfg.init] using hk)

/-- A document has exactly one tape. -/
theorem Document.unique {src : List Byte} {t u : List Entry} (h : Document src t) (h' : Document src u) : t = u := by
  obtain ⟨y, a, b, e⟩ := (complete_run (cap := t.length + u.length) h).1 (by omega)
  obtain ⟨z, c, d, e'⟩ := (complete_run (cap := t.length + u.length) h').1 (by omega)
  rw [← e, ← e', a.unique c (by rw [b]; rfl) (by rw [d]; rfl)]

end VJson
