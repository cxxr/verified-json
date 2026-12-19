import VJson.Lexical

/-! Every document in the grammar is accepted with the tape the spec gives it,
    or reported as too large for the tape. -/

namespace VJson

theorem setStop_mid (t u : List Entry) (e : Entry) (v : Nat) :
    setStop (t ++ e :: u) t.length v = t ++ ⟨e.start, v⟩ :: u := by
  induction t with
  | nil => rfl
  | cons a t ih => simpa [setStop] using ih

theorem setStop_last (t : List Entry) (e : Entry) (v : Nat) :
    setStop (t ++ [e]) t.length v = t ++ [⟨e.start, v⟩] := setStop_mid t [] e v

theorem live_of_go {s t : St} {b : Byte} (h : delta s b = .go t) (ht : t ≠ .reject) : s.live = true := by
  cases s <;> first | rfl | (cases h; exact absurd rfl ht)

/-- A run inside a token moves the automaton along without touching the tape. -/
theorem lex_reach {cap : Nat} {w r : List Byte} {x : Cfg} {s' : St}
    (h : lexRun x.st w = some s') (hr : x.rest = w ++ r) :
    Reach cap x { x with st := s', pos := x.pos + w.length, rest := r } := by
  induction w generalizing x with
  | nil =>
    simp only [lexRun, Option.some.injEq] at h
    simp only [List.nil_append] at hr
    subst h; subst hr; exact .refl
  | cons b w ih =>
    obtain ⟨t, h1, h2, h3⟩ := inv_go h
    refine .step (live_of_go h1 h2) ?_
    have : x.adv cap = { x with st := t, pos := x.pos + 1, rest := w ++ r } := by
      simp [Cfg.adv, Cfg.next, hr, h1, Cfg.act]
    rw [this]
    have := ih (x := { x with st := t, pos := x.pos + 1, rest := w ++ r }) h3 rfl
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- States that skip white space. -/
def St.skips : St → Bool
  | .value | .arrayStart | .objectStart | .key | .afterKey | .afterElement | .afterMember | .afterTop => true
  | _ => false

theorem run_ws {s : St} (hs : s.skips) {w : List Byte} (h : Ws w) : lexRun s w = some s := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb : IsWs b := h b (by simp)
    rw [lexRun_go (s' := s) _ (by rintro rfl; cases hs), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    cases s <;> first | (cases hs; done) | simp [delta, goIf, hb]

theorem ws_reach {cap : Nat} {w r : List Byte} {x : Cfg} (hs : x.st.skips) (h : Ws w)
    (hr : x.rest = w ++ r) : Reach cap x { x with pos := x.pos + w.length, rest := r } :=
  lex_reach (run_ws hs h) hr

/-- What follows a value must be able to end a number. -/
def Delim (r : List Byte) : Prop := ∀ b, r.head? = some b → IsDelim b

/-- The state just after a value that added `t` to the tape. -/
def Cfg.done (x : Cfg) (n : Nat) (t : List Entry) (r : List Byte) : Cfg :=
  { x with st := x.after, pos := x.pos + n, tape := x.tape ++ t, rest := r }

/-- What the automaton holds after a byte that opens a tape entry. -/
def Cfg.inside (x : Cfg) (s a : St) (c : Nat) (r : List Byte) : Cfg :=
  { st := s, after := a, ctx := c, pos := x.pos + 1, tape := x.tape ++ [⟨x.pos, x.ctx⟩], rest := r }

/-- Open a scalar's entry, run through it, and end it on its last byte. -/
theorem reach_stop {cap : Nat} {x : Cfg} {s₀ s' : St} {b c : Byte} {w r : List Byte}
    (h₀ : delta x.st b = .push s₀) (ha : s₀ ≠ .arrayStart) (ho : s₀ ≠ .objectStart)
    (hw : lexRun s₀ w = some s') (hc : delta s' c = .stop) (hr : x.rest = b :: w ++ c :: r)
    (hk : x.tape.length < cap) :
    Reach cap x (x.done (w.length + 2) [⟨x.pos, x.pos + (w.length + 2)⟩] r) := by
  refine .step (by cases h : x.st <;> first | rfl | (rw [h] at h₀; cases h₀)) ?_
  have e : x.adv cap = x.inside s₀ x.after x.ctx (w ++ c :: r) := by
    simp [Cfg.adv, Cfg.next, hr, h₀, Cfg.act, hk, ha, ho, Cfg.inside]
  rw [e]
  refine (lex_reach hw rfl).trans (.one (by cases s' <;> first | rfl | cases hc) ?_)
  simp only [Cfg.adv, Cfg.next, hc, Cfg.act, Cfg.inside, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_sub_cancel, List.tail_cons, Cfg.done, setStop_last]
  rw [show x.pos + 1 + w.length + 1 = x.pos + (w.length + 2) by omega]

theorem delim_not : ∀ c, IsDelim c → ¬ IsDigit c ∧ c ≠ ch '.' ∧ ¬ isExp c := by decide

/-- Open a number's entry, run through it, and end it before the next byte. -/
theorem reach_number {cap : Nat} {x : Cfg} {s₀ s' : St} {b : Byte} {w r : List Byte}
    (h₀ : delta x.st b = .push s₀) (ha : s₀ ≠ .arrayStart) (ho : s₀ ≠ .objectStart)
    (hw : lexRun s₀ w = some s') (hs : s'.numEnd) (hd : Delim r) (hr : x.rest = b :: w ++ r)
    (hk : x.tape.length < cap) :
    Reach cap x (x.done (w.length + 1) [⟨x.pos, x.pos + (w.length + 1)⟩] r) := by
  refine .step (by cases h : x.st <;> first | rfl | (rw [h] at h₀; cases h₀)) ?_
  have e : x.adv cap = x.inside s₀ x.after x.ctx (w ++ r) := by
    simp [Cfg.adv, Cfg.next, hr, h₀, Cfg.act, hk, ha, ho, Cfg.inside]
  rw [e]
  refine (lex_reach hw rfl).trans (.one (by cases s' <;> first | rfl | cases hs) ?_)
  have hn : ∀ y : Cfg, y.st = s' → y.rest = r → y.next = .stopBefore := by
    intro y hy hy'
    unfold Cfg.next; rw [hy, hy']
    cases r with
    | nil => cases s' <;> first | rfl | cases hs
    | cons c r =>
      have hc : IsDelim c := hd c rfl
      have h1 := delim_not c hc
      cases s' <;> first | (cases hs; done) | simp [delta, endIf, hc, h1]
  simp only [Cfg.adv, hn, Cfg.act, Cfg.inside, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_sub_cancel, Cfg.done, setStop_last]
  rw [show x.pos + 1 + w.length = x.pos + (w.length + 1) by omega]

/-- `x` reaches `y`, having added `t`, unless the tape is too short. -/
def Out (cap : Nat) (x : Cfg) (t : List Entry) (y : Cfg) : Prop :=
  (x.tape.length + t.length ≤ cap → Reach cap x y) ∧
  (cap < x.tape.length + t.length → ∃ z, Reach cap x z ∧ z.st = .full)

theorem Out.after {cap x y t z} (h : Reach cap x y) (hl : y.tape.length = x.tape.length)
    (h' : Out cap y t z) : Out cap x t z := by
  rw [Out, ← hl]
  exact ⟨fun k => h.trans (h'.1 k), fun k => let ⟨z, a, b⟩ := h'.2 k; ⟨z, h.trans a, b⟩⟩

theorem Out.then {cap x y t t' z} (h : Out cap x t y) (hl : y.tape.length = x.tape.length + t.length)
    (h' : Out cap y t' z) : Out cap x (t ++ t') z := by
  simp only [Out, List.length_append, ← Nat.add_assoc, ← hl] at *
  refine ⟨fun k => (h.1 (by omega)).trans (h'.1 k), fun k => ?_⟩
  by_cases hk : y.tape.length ≤ cap
  · obtain ⟨z, a, b⟩ := h'.2 k; exact ⟨z, (h.1 hk).trans a, b⟩
  · exact h.2 (by omega)

theorem Out.before {cap x y t z} (h : Out cap x t y) (h' : Reach cap y z) : Out cap x t z :=
  ⟨fun k => (h.1 k).trans h', h.2⟩

/-- One push followed by a run that needs no more tape. -/
theorem Out.scalar {cap : Nat} {x y : Cfg} {e : Entry} {s₀ : St} {b : Byte} {r : List Byte}
    (h₀ : delta x.st b = .push s₀) (hr : x.rest = b :: r) (h : x.tape.length < cap → Reach cap x y) :
    Out cap x [e] y := by
  refine ⟨h, fun k => ⟨{ x with st := .full }, .one ?_ ?_, rfl⟩⟩
  · cases h : x.st <;> first | rfl | (rw [h] at h₀; cases h₀)
  · simp only [List.length_cons, List.length_nil] at k
    simp [Cfg.adv, Cfg.next, hr, h₀, Cfg.act, show ¬ x.tape.length < cap by omega]

/-- In both states that expect a value, a byte that can start one does. -/
theorem delta_start {s : St} (hs : s = .value ∨ s = .arrayStart) {b : Byte} {t : St}
    (h : startValue b = .push t) : delta s b = .push t := by
  have : ∀ b, (∃ t, startValue b = .push t) → ¬ IsWs b ∧ b ≠ ch ']' := by
    intro b ⟨t, h⟩
    have key : ∀ b, startValue b = .go .reject ∨ ¬ IsWs b ∧ b ≠ ch ']' := by decide
    exact (key b).resolve_left (by rw [h]; simp)
  obtain ⟨h1, h2⟩ := this b ⟨t, h⟩
  rcases hs with rfl | rfl <;> simp [delta, h1, h2, h]

theorem startValue_scalar {b : Byte} {s₀ : St} (h : startValue b = .push s₀) (h1 : b ≠ ch '[')
    (h2 : b ≠ ch '{') : s₀ ≠ .arrayStart ∧ s₀ ≠ .objectStart := by
  constructor <;> rintro rfl <;> unfold startValue at h <;> repeat' split at h
  all_goals first | contradiction | cases h

theorem digit_no_open : ∀ b, IsDigit b →
    startValue b ≠ .push .arrayStart ∧ startValue b ≠ .push .objectStart := by decide

theorem endOf_array (k : Nat) : endOf (2 * (k + 1)) = .afterElement := by
  unfold endOf; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
theorem endOf_object (k : Nat) : endOf (2 * (k + 1) + 1) = .afterMember := by
  unfold endOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem push_array {cap : Nat} {x : Cfg} {r : List Byte} (hs : x.st = .value ∨ x.st = .arrayStart)
    (hr : x.rest = ch '[' :: r) (hk : x.tape.length < cap) :
    Reach cap x (x.inside .arrayStart .afterElement (2 * (x.tape.length + 1)) r) := by
  refine .one (by rcases hs with h | h <;> rw [h] <;> rfl) ?_
  have h : delta x.st (ch '[') = .push .arrayStart := delta_start hs (by decide)
  simp [Cfg.adv, Cfg.next, hr, h, Cfg.act, hk, Cfg.inside]

theorem push_object {cap : Nat} {x : Cfg} {r : List Byte} (hs : x.st = .value ∨ x.st = .arrayStart)
    (hr : x.rest = ch '{' :: r) (hk : x.tape.length < cap) :
    Reach cap x (x.inside .objectStart .afterKey (2 * (x.tape.length + 1) + 1) r) := by
  refine .one (by rcases hs with h | h <;> rw [h] <;> rfl) ?_
  have h : delta x.st (ch '{') = .push .objectStart := delta_start hs (by decide)
  simp [Cfg.adv, Cfg.next, hr, h, Cfg.act, hk, Cfg.inside]

/-- Closing a container finds its own entry through the context word, writes
    the end there, and restores the parent from the same entry. -/
theorem close_reach {cap : Nat} {x y : Cfg} {c : Byte} {t : List Entry} {n : Nat} {r : List Byte}
    (hx : x.after = endOf x.ctx) (hc : delta y.st c = .close) (hr : y.rest = c :: r)
    (hctx : y.ctx / 2 = x.tape.length + 1) (htape : y.tape = x.tape ++ ⟨x.pos, x.ctx⟩ :: t)
    (hpos : y.pos + 1 = x.pos + n) :
    Reach cap y (x.done n (⟨x.pos, x.tape.length + 1 + t.length⟩ :: t) r) := by
  refine .one (by cases h : y.st <;> first | rfl | (rw [h] at hc; cases hc)) ?_
  have hj : y.ctx / 2 - 1 = x.tape.length := by omega
  simp only [Cfg.adv, Cfg.next, hr, hc, Cfg.act, hj, htape, Cfg.done, setStop_mid, List.tail_cons, hpos,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    ← hx, List.length_append, List.length_cons]
  congr 4
  omega

def Goal (cap : Nat) : Part → Nat → List Byte → Nat → List Entry → Prop
  | .value, p, s, k, t | .item, p, s, k, t => ∀ x r, x.st = .value ∨ x.st = .arrayStart →
      x.after = endOf x.ctx → x.pos = p → x.rest = s ++ r → x.tape.length = k → Delim r →
      Out cap x t (x.done s.length t r)
  | .elements, p, s, k, t => ∀ x r, x.st = .value ∨ x.st = .arrayStart →
      x.after = endOf x.ctx → x.after = .afterElement → x.pos = p → x.rest = s ++ r →
      x.tape.length = k → Delim r → Out cap x t (x.done s.length t r)
  | .member, p, s, k, t | .members, p, s, k, t => ∀ x r, x.st = .key ∨ x.st = .objectStart →
      x.after = .afterKey → endOf x.ctx = .afterMember → x.pos = p → x.rest = s ++ r →
      x.tape.length = k → Delim r → Out cap x t { x.done s.length t r with st := .afterMember, after := .afterMember }

theorem delim_cons {b : Byte} {r : List Byte} (h : IsDelim b) : Delim (b :: r) := by
  intro c hc; simp only [List.head?_cons, Option.some.injEq] at hc; exact hc ▸ h

theorem skips_endOf (c : Nat) : (endOf c).skips = true := by
  unfold endOf; repeat' split
  all_goals rfl

theorem str_scalar {s : List Byte} (h : Str s) : ∃ w, s = ch '"' :: w ++ [ch '"'] ∧ lexRun .str w = some .str := by
  obtain ⟨body, d, h, rfl⟩ := h; exact ⟨body, rfl, run_chars h⟩

theorem complete {cap : Nat} {part p s k t} (h : Parses part p s k t) : Goal cap part p s k t := by
  induction h with
  | @literal p s k h =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have : ∃ b w c s₀ s', s = b :: w ++ [c] ∧ startValue b = .push s₀ ∧ b ≠ ch '[' ∧ b ≠ ch '{' ∧
        lexRun s₀ w = some s' ∧ delta s' c = .stop := by
      rcases h with rfl | rfl | rfl
      · exact ⟨_, [ch 'u', ch 'l'], _, .ull, .l, rfl, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨_, [ch 'r', ch 'u'], _, .rue, .e, rfl, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨_, [ch 'a', ch 'l', ch 's'], _, .alse, .e, rfl, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨b, w, c, s₀, s', rfl, h1, h2, h3, h4, h5⟩ := this
    have h1' := delta_start hs h1
    obtain ⟨h6, h7⟩ := startValue_scalar h1 h2 h3
    refine .scalar h1' (by simpa using hr) fun hk => ?_
    simpa using reach_stop h1' h6 h7 h4 h5 (by simpa using hr) hk
  | @number p s k h =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    obtain ⟨b, w, s₀, s', rfl, h1, h2, h3⟩ := run_number h
    have h1' := delta_start hs h1
    have h6 : s₀ ≠ .arrayStart ∧ s₀ ≠ .objectStart := by
      have key : startValue b ≠ .push .arrayStart ∧ startValue b ≠ .push .objectStart := by
        obtain ⟨m, i, f, y, hm, ⟨⟨hi, hi'⟩, _⟩, _, _, e⟩ := h
        obtain ⟨d, i, rfl⟩ := List.exists_cons_of_ne_nil hi
        have hd := hi' d (by simp)
        rcases hm with rfl | rfl <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
        · rw [e.1]; exact digit_no_open d hd
        · rw [e.1]; decide
      rw [h1] at key
      exact ⟨fun e => key.1 (by rw [e]), fun e => key.2 (by rw [e])⟩
    refine .scalar h1' (by simpa using hr) fun hk => ?_
    simpa using reach_number h1' h6.1 h6.2 h2 h3 hd (by simpa using hr) hk
  | @string p s k h =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    obtain ⟨w, rfl, hw⟩ := str_scalar h
    have h1' := delta_start hs (b := ch '"') (t := .str) (by decide)
    refine .scalar h1' (by simpa using hr) fun hk => ?_
    simpa using reach_stop (c := ch '"') h1' (by decide) (by decide) hw (by decide) (by simpa using hr) hk
  | @emptyArray p w k h =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have h1' := delta_start hs (b := ch '[') (t := .arrayStart) (by decide)
    refine .scalar h1' (by simpa using hr) fun hk => ?_
    refine (push_array hs (r := w ++ ch ']' :: r) (by simpa using hr) hk).trans
      ((ws_reach (r := ch ']' :: r) rfl h rfl).trans ?_)
    exact close_reach (t := []) ha (c := ch ']') (by simp only [Cfg.inside]; decide) rfl
      (by simp only [Cfg.inside]; omega) (by simp [Cfg.inside]) (by simp [Cfg.inside]; omega)
  | @array p s k t h ih =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have h1' := delta_start hs (b := ch '[') (t := .arrayStart) (by decide)
    have hp := Out.scalar (cap := cap) (e := ⟨x.pos, x.ctx⟩) (y := x.inside .arrayStart .afterElement (2 * (x.tape.length + 1)) (s ++ ch ']' :: r))
      h1' (by simpa using hr) fun hk => push_array hs (by simpa using hr) hk
    have hi := ih (x.inside .arrayStart .afterElement (2 * (x.tape.length + 1)) (s ++ ch ']' :: r)) (ch ']' :: r)
      (.inr rfl) (endOf_array _).symm rfl rfl rfl (by simp [Cfg.inside]) (delim_cons (by decide))
    have := (hp.then (by simp [Cfg.inside]) hi).before (close_reach (t := t) ha (c := ch ']') (n := (ch '[' :: s ++ [ch ']']).length)
      (r := r) (by simp only [Cfg.done, Cfg.inside]; decide) rfl
      (by simp only [Cfg.inside, Cfg.done]; omega) (by simp [Cfg.inside, Cfg.done]) (by simp [Cfg.inside, Cfg.done]; omega))
    simpa [Out] using this
  | @emptyObject p w k h =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have h1' := delta_start hs (b := ch '{') (t := .objectStart) (by decide)
    refine .scalar h1' (by simpa using hr) fun hk => ?_
    refine (push_object hs (r := w ++ ch '}' :: r) (by simpa using hr) hk).trans
      ((ws_reach (r := ch '}' :: r) rfl h rfl).trans ?_)
    exact close_reach (t := []) ha (c := ch '}') (by simp only [Cfg.inside]; decide) rfl
      (by simp only [Cfg.inside]; omega) (by simp [Cfg.inside]) (by simp [Cfg.inside]; omega)
  | @object p s k t h ih =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have h1' := delta_start hs (b := ch '{') (t := .objectStart) (by decide)
    have hp := Out.scalar (cap := cap) (e := ⟨x.pos, x.ctx⟩) (y := x.inside .objectStart .afterKey (2 * (x.tape.length + 1) + 1) (s ++ ch '}' :: r))
      h1' (by simpa using hr) fun hk => push_object hs (by simpa using hr) hk
    have hi := ih (x.inside .objectStart .afterKey (2 * (x.tape.length + 1) + 1) (s ++ ch '}' :: r)) (ch '}' :: r)
      (.inr rfl) rfl (endOf_object _) rfl rfl (by simp [Cfg.inside]) (delim_cons (by decide))
    have := (hp.then (by simp [Cfg.inside]) hi).before (close_reach (t := t) ha (c := ch '}') (n := (ch '{' :: s ++ [ch '}']).length)
      (r := r) (by simp only [Cfg.done, Cfg.inside]; decide) rfl
      (by simp only [Cfg.inside, Cfg.done]; omega) (by simp [Cfg.inside, Cfg.done]) (by simp [Cfg.inside, Cfg.done]; omega))
    simpa [Out] using this
  | @item p a s b k t ha' h hb ih =>
    intro x r hs ha hp hr hk hd
    subst hp; subst hk
    have w := ws_reach (cap := cap) (x := x) (r := s ++ b ++ r) (by rcases hs with h | h <;> rw [h] <;> rfl) ha'
      (by simpa using hr)
    have hd' : Delim (b ++ r) := by
      cases b with
      | nil => exact hd
      | cons c b => exact delim_cons (.inl (hb c (by simp)))
    have hi := ih { x with pos := x.pos + a.length, rest := s ++ b ++ r } (b ++ r) hs ha rfl (by simp) rfl hd'
    refine Out.after w rfl (hi.before ?_)
    have := ws_reach (cap := cap) (w := b) (r := r)
      (x := Cfg.done { x with pos := x.pos + a.length, rest := s ++ b ++ r } s.length t (b ++ r))
      (by simp only [Cfg.done, ha]; exact skips_endOf _) hb rfl
    simpa [Cfg.done, Nat.add_assoc] using this
  | lastElement _ ih => exact fun x r hs ha _ => ih x r hs ha
  | @element p s s' k t t' _ _ ih ih' =>
    intro x r hs ha he hp hr hk hd
    subst hp; subst hk
    have h1 := ih x (ch ',' :: s' ++ r) hs ha rfl (by simpa using hr) rfl (delim_cons (by decide))
    have h2 : Reach cap (x.done s.length t (ch ',' :: s' ++ r))
        { x with st := .value, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := s' ++ r } := by
      have hn : delta .afterElement (ch ',') = .go .value := by decide
      refine .one (by simp [Cfg.done, he, St.live]) ?_
      simp [Cfg.done, he, Cfg.adv, Cfg.next, hn, Cfg.act]
    have h3 := ih' { x with st := .value, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := s' ++ r }
      r (.inl rfl) ha he rfl rfl (by simp) hd
    have := (h1.before h2).then (by simp) h3
    simpa [Cfg.done, Nat.add_assoc, Nat.add_comm 1] using this
  | @member p a key b s k t ha' hkey hb _ ih =>
    intro x r hs ha he hp hr hk hd
    subst hp; subst hk
    obtain ⟨w, rfl, hw⟩ := str_scalar hkey
    have h1 := ws_reach (cap := cap) (x := x) (r := ch '"' :: w ++ [ch '"'] ++ b ++ ch ':' :: s ++ r)
      (by rcases hs with h | h <;> rw [h] <;> rfl) ha' (by simpa using hr)
    have hq : delta x.st (ch '"') = .push .str := by rcases hs with h | h <;> rw [h] <;> decide
    have h2 := Out.scalar (cap := cap)
      (x := { x with pos := x.pos + a.length, rest := ch '"' :: w ++ [ch '"'] ++ b ++ ch ':' :: s ++ r })
      (e := ⟨x.pos + a.length, x.pos + a.length + (w.length + 2)⟩) hq rfl
      fun hk => reach_stop (w := w) (r := b ++ ch ':' :: s ++ r) (c := ch '"') hq (by decide) (by decide) hw (by decide)
        (by simp) hk
    have h3 := ws_reach (cap := cap) (w := b) (r := ch ':' :: s ++ r)
      (x := Cfg.done { x with pos := x.pos + a.length, rest := ch '"' :: w ++ [ch '"'] ++ b ++ ch ':' :: s ++ r }
        (w.length + 2) [⟨x.pos + a.length, x.pos + a.length + (w.length + 2)⟩] (b ++ ch ':' :: s ++ r))
      (by simp [Cfg.done, ha, St.skips]) hb (by simp [Cfg.done])
    let y : Cfg := { x with st := .value, after := .afterMember, pos := x.pos + a.length + (w.length + 2) + b.length + 1,
                            tape := x.tape ++ [⟨x.pos + a.length, x.pos + a.length + (w.length + 2)⟩], rest := s ++ r }
    have h4 : Reach cap { Cfg.done { x with pos := x.pos + a.length, rest := ch '"' :: w ++ [ch '"'] ++ b ++ ch ':' :: s ++ r }
        (w.length + 2) [⟨x.pos + a.length, x.pos + a.length + (w.length + 2)⟩] (b ++ ch ':' :: s ++ r) with
          pos := x.pos + a.length + (w.length + 2) + b.length, rest := ch ':' :: s ++ r } y := by
      have hn : delta .afterKey (ch ':') = .colon := by decide
      refine .one (by simp [Cfg.done, ha, St.live]) ?_
      simp [Cfg.done, ha, Cfg.adv, Cfg.next, hn, Cfg.act, y]
    have h5 := ih y r (.inl rfl) he.symm (by simp [y]; omega) rfl (by simp [y]) hd
    have := Out.after h1 rfl (((h2.before h3).before h4).then (by simp [y]) h5)
    have e : w.length + (2 + (b.length + (s.length + 1))) = w.length + (b.length + (s.length + 3)) := by omega
    simpa [Cfg.done, y, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1, e] using this
  | lastMember _ ih => exact ih
  | @members p s s' k t t' _ _ ih ih' =>
    intro x r hs ha he hp hr hk hd
    subst hp; subst hk
    have h1 := ih x (ch ',' :: s' ++ r) hs ha he rfl (by simpa using hr) rfl (delim_cons (by decide))
    have h2 : Reach cap { x.done s.length t (ch ',' :: s' ++ r) with st := .afterMember, after := .afterMember }
        { x with st := .key, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := s' ++ r } := by
      have hn : delta .afterMember (ch ',') = .comma := by decide
      refine .one rfl ?_
      simp [Cfg.done, ha, Cfg.adv, Cfg.next, hn, Cfg.act]
    have h3 := ih' { x with st := .key, pos := x.pos + s.length + 1, tape := x.tape ++ t, rest := s' ++ r }
      r (.inl rfl) ha he rfl rfl (by simp) hd
    have := (h1.before h2).then (by simp) h3
    simpa [Cfg.done, Nat.add_assoc, Nat.add_comm 1] using this

end VJson
