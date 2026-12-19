import VJson.Sound

/-! What stays true of the automaton on every input, valid or not. In
    particular the parent links kept in the tape are always intact, so closing
    a container never reads or writes outside the tape. -/

namespace VJson

def St.token (s : St) : Bool := s.inside || s.inNumber || s.inLiteral

/-- `c` is 0, or names an entry below the end of `t` whose own link names an earlier one, and so on. -/
inductive Chain (t : List Entry) : Nat → Prop
  | top : Chain t 0
  | link {c : Nat} {e : Entry} : 2 ≤ c → t[c / 2 - 1]? = some e → e.stop < 2 * (c / 2) → Chain t e.stop → Chain t c

theorem Chain.lt {t c} (h : Chain t c) : c < 2 * t.length + 2 := by
  cases h with
  | top => omega
  | link h1 h2 _ _ => have := (List.getElem?_eq_some_iff.mp h2).1; omega

theorem Chain.congr {t u c} (h : Chain t c) (hu : ∀ i < c / 2, u[i]? = t[i]?) : Chain u c := by
  induction h with
  | top => exact .top
  | @link c e h1 h2 h3 _ ih =>
    exact .link h1 ((hu _ (by omega)).trans h2) h3 (ih fun i hi => hu i (by omega))

theorem Chain.append {t c} (h : Chain t c) (u : List Entry) : Chain (t ++ u) c :=
  h.congr fun i hi => List.getElem?_append_left (by have := h.lt; omega)

theorem setStop_getElem? (t : List Entry) (j v i : Nat) :
    (setStop t j v)[i]? = if i = j then (t[i]?).map (fun e => ⟨e.start, v⟩) else t[i]? := by
  unfold setStop
  rw [List.getElem?_modify]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem setStop_length (t : List Entry) (j v : Nat) : (setStop t j v).length = t.length := by
  simp [setStop]

/-- The state a value or key returns to agrees with the context. -/
def AfterOK (a : St) (c : Nat) : Prop := a = endOf c ∨ a = .afterKey ∧ endOf c = .afterMember

/-- The state agrees with the context. -/
def KindOK (s : St) (c : Nat) : Prop := match s with
  | .arrayStart | .afterElement => endOf c = .afterElement
  | .objectStart | .key | .afterKey | .afterMember => endOf c = .afterMember
  | .afterTop => endOf c = .afterTop
  | _ => True

def St.isAfter : St → Bool
  | .afterKey | .afterElement | .afterMember | .afterTop => true
  | _ => false

/-- States on the way to a value, not a key. -/
def St.wantsValue (s : St) : Bool := s == .value || s == .arrayStart || s.inNumber

structure Good (src : List Byte) (cap : Nat) (x : Cfg) : Prop where
  rest : x.rest = src.drop x.pos
  pos : x.pos ≤ src.length + 1
  live_pos : x.st.live = true → x.pos ≤ src.length
  len : x.tape.length ≤ x.pos
  fits : x.tape.length ≤ cap
  open_token : x.st.token = true → ∃ t e, x.tape = t ++ [e] ∧ Chain t x.ctx
  chain : x.st.live = true → x.st.token = false → Chain x.tape x.ctx
  after : x.st.live = true → AfterOK x.after x.ctx
  kind : x.st.live = true → KindOK x.st x.ctx
  full : x.st = .full → cap < src.length
  rejected : x.st = .reject → 0 < x.pos
  same : x.st.isAfter = true → x.st = x.after
  value : x.st.wantsValue = true → x.after = endOf x.ctx

theorem good_init (src : List Byte) (cap : Nat) : Good src cap (.init src) :=
  { rest := rfl, pos := Nat.zero_le _, live_pos := fun _ => Nat.zero_le _, len := Nat.le_refl _
    fits := Nat.zero_le _, open_token := (by intro h; cases h), chain := fun _ _ => .top
    after := fun _ => .inl rfl, kind := fun _ => trivial, full := (by intro h; cases h), rejected := (by intro h; cases h), same := (by intro h; cases h), value := fun _ => rfl }

/-! ### Which states take which actions -/

def St.closes : St → Bool
  | .arrayStart | .objectStart | .afterElement | .afterMember => true
  | _ => false

/-- Everything the invariant needs to know about one transition. -/
def Allowed (s : St) : Act → Bool
  | .go t => !t.live || (t.live && (t == s || s.token && t.token || t == .value && s == .afterElement))
  | .push t => !s.token && s.live && (t.token || t == .arrayStart || t == .objectStart)
  | .stop | .stopBefore => s.token
  | .close => s.closes
  | .colon => s == .afterKey
  | .comma => s == .afterMember

theorem allowed_delta (s : St) (hs : s.live = true) : ∀ b, Allowed s (delta s b) = true := by
  cases s <;> first | (cases hs; done) | decide

theorem allowed_end (s : St) (hs : s.live = true) : Allowed s (deltaEnd s) = true := by
  cases s <;> first | (cases hs; done) | rfl

theorem allowed_next {x : Cfg} (hs : x.st.live = true) : Allowed x.st x.next = true := by
  unfold Cfg.next; split
  · exact allowed_end _ hs
  · exact allowed_delta _ hs _

/-- How the next state relates to the one before. -/
def Follows (s : St) : Act → Bool
  | .go t => (!t.isAfter || t == s) && (!t.wantsValue || s.wantsValue || s == .afterElement)
  | .push t => !t.isAfter && (!t.wantsValue || t == .arrayStart || s.wantsValue)
  | _ => true

theorem follows_next (x : Cfg) : Follows x.st x.next = true := by
  have key : ∀ s : St, ∀ b, Follows s (delta s b) = true := by intro s; cases s <;> decide
  unfold Cfg.next; split
  · cases x.st <;> rfl
  · exact key _ _

/-- Only a dead end or the end of a number leaves the input alone. -/
theorem next_end {x : Cfg} (hr : x.rest = []) :
    x.next = .stopBefore ∨ x.next = .go .accept ∨ x.next = .go .reject := by
  simp only [Cfg.next, hr]; cases x.st <;> simp [deltaEnd]

theorem not_full_delta (s : St) : ∀ b, delta s b ≠ .go .full ∧ delta s b ≠ .go .accept ∧ delta s b ≠ .push .full := by
  cases s <;> decide

theorem next_ne_full (x : Cfg) : x.next ≠ .go .full := by
  unfold Cfg.next; split
  · cases x.st <;> simp [deltaEnd]
  · exact (not_full_delta _ _).1

theorem token_live {s : St} (h : s.token = true) : s.live = true := by cases s <;> first | rfl | cases h

theorem endOf_cases (c : Nat) : endOf c = .afterTop ∧ c = 0 ∨ endOf c = .afterElement ∧ c ≠ 0 ∧ c % 2 = 0 ∨
    endOf c = .afterMember ∧ c ≠ 0 ∧ c % 2 = 1 := by
  unfold endOf; by_cases h : c = 0
  · simp [h]
  · by_cases h' : c % 2 = 0
    · simp [h, h']
    · simp [h, h']; omega

theorem kind_after {a : St} {c : Nat} (h : AfterOK a c) : KindOK a c ∧ a.live = true ∧ a.token = false ∧ a.isAfter = true := by
  rcases h with rfl | ⟨rfl, h⟩
  · rcases endOf_cases c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp [KindOK, h, St.live, St.token, St.inside, St.inNumber, St.inLiteral, St.isAfter]
  · simp [KindOK, h, St.live, St.token, St.inside, St.inNumber, St.inLiteral, St.isAfter]

theorem not_token_live {s : St} (h : s.live = false) : s.token = false := by
  cases s <;> first | rfl | cases h

theorem not_wants {s : St} (h : s.isAfter = true) : s.wantsValue = false := by
  cases s <;> first | rfl | cases h

/-- The open entry a closing bracket refers to. -/
theorem Good.link {src cap x} (g : Good src cap x) (hs : x.st.closes = true) : ∃ e,
    2 ≤ x.ctx ∧ x.tape[x.ctx / 2 - 1]? = some e ∧ e.stop < 2 * (x.ctx / 2) ∧ Chain x.tape e.stop := by
  have hl : x.st.live = true := by cases h : x.st <;> rw [h] at hs <;> first | rfl | cases hs
  have ht : x.st.token = false := by cases h : x.st <;> rw [h] at hs <;> first | rfl | cases hs
  have hk := g.kind hl
  have hc := g.chain hl ht
  have h0 : x.ctx ≠ 0 := by
    intro h0
    have : endOf x.ctx = .afterTop := by rw [h0]; rfl
    cases h : x.st <;> rw [h] at hs hk <;> first | (cases hs; done) | (simp only [KindOK, this] at hk; cases hk)
  generalize hctx : x.ctx = c at *
  cases hc with
  | top => exact absurd rfl h0
  | link h1 h2 h3 h4 => exact ⟨_, h1, h2, h3, h4⟩

theorem good_adv {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hl : x.st.live = true) :
    Good src cap (x.adv cap) := by
  have hlp := g.live_pos hl
  have ha := allowed_next hl
  have hf := follows_next x
  -- every action but `stopBefore` moves on by one byte
  have tail : x.rest.tail = src.drop (x.pos + 1) := by rw [g.rest, List.tail_drop]
  have hnonempty : (∀ t, x.next = .go t → t.live = true) → x.next ≠ .stopBefore → x.pos + 1 ≤ src.length := by
    intro h1 h2
    by_cases hr : x.rest = []
    · rcases next_end hr with h | h | h
      · exact absurd h h2
      · exact absurd (h1 _ h) (by decide)
      · exact absurd (h1 _ h) (by decide)
    · rw [g.rest] at hr
      have := List.length_pos_iff.mpr hr
      rw [List.length_drop] at this; omega
  have hlen := g.len
  have hfits := g.fits
  unfold Cfg.adv
  cases hn : x.next with
  | go t =>
    rw [hn] at ha
    have hlive : t.live = true → x.pos + 1 ≤ src.length := fun ht =>
      hnonempty (by rw [hn]; rintro _ ⟨⟩; exact ht) (by rw [hn]; simp)
    refine ⟨tail, by simp only [Cfg.act]; omega, hlive, by simp only [Cfg.act]; omega, hfits, ?_, ?_, fun _ => g.after hl, ?_, ?_, fun _ => Nat.succ_pos _, ?_, ?_⟩
    all_goals simp only [Cfg.act]
    · intro ht
      have h2 := token_live ht
      have h3 : t ≠ .value := by rintro rfl; cases ht
      simp only [Allowed, h2, Bool.not_true, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with (rfl | ⟨h, _⟩) | ⟨h, _⟩
      · exact g.open_token ht
      · exact g.open_token h
      · exact absurd h h3
    · intro h2 ht
      simp only [Allowed, h2, Bool.not_true, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with (rfl | ⟨_, h⟩) | ⟨_, h⟩
      · exact g.chain h2 ht
      · rw [ht] at h; cases h
      · exact g.chain hl (by rw [h]; rfl)
    · intro h2
      simp only [Allowed, h2, Bool.not_true, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with (rfl | ⟨_, h⟩) | ⟨rfl, _⟩
      · exact g.kind h2
      · cases t <;> first | trivial | cases h
      · trivial
    · rintro rfl; exact absurd hn (next_ne_full x)
    · intro h
      rw [hn] at hf
      simp only [Follows, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hf
      rw [hf.1]; exact g.same (hf.1 ▸ h)
    · intro h
      rw [hn] at hf
      simp only [Follows, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf.2 with h' | h'
      · exact g.value h'
      · have hk := g.kind hl
        rw [h'] at hk
        rw [← g.same (by rw [h']; rfl), h']; exact hk.symm
  | push t =>
    rw [hn] at ha
    have hp : x.pos + 1 ≤ src.length := hnonempty (by rw [hn]; rintro _ ⟨⟩) (by rw [hn]; simp)
    simp only [Allowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ha
    obtain ⟨⟨hnt, _⟩, ht⟩ := ha
    have hc := g.chain hl hnt
    simp only [Cfg.act]
    split
    · rename_i hk
      have open' : ∀ c, c = 2 * (x.tape.length + 1) ∨ c = 2 * (x.tape.length + 1) + 1 →
          Chain (x.tape ++ [⟨x.pos, x.ctx⟩]) c := by
        intro c hc'
        have hc2 : c / 2 = x.tape.length + 1 := by omega
        refine .link (e := ⟨x.pos, x.ctx⟩) (by omega) ?_ ?_ (hc.append _)
        · rw [hc2, Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · have := hc.lt; simp only [hc2]; omega
      refine ⟨tail, by simp only; omega, fun _ => hp, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, ?_, fun _ => Nat.succ_pos _, ?_, ?_⟩
      all_goals simp only
      · intro htok
        have h1 : t ≠ .arrayStart := by rintro rfl; cases htok
        have h2 : t ≠ .objectStart := by rintro rfl; cases htok
        exact ⟨_, _, rfl, by simpa [h1, h2] using hc⟩
      · intro _ htok
        rcases ht with (ht | rfl) | rfl
        · rw [htok] at ht; cases ht
        · exact open' _ (.inl (by simp))
        · exact open' _ (.inr (by simp))
      · intro _
        rcases ht with (ht | rfl) | rfl
        · have h1 : t ≠ .arrayStart := by rintro rfl; cases ht
          have h2 : t ≠ .objectStart := by rintro rfl; cases ht
          simpa [h1, h2] using g.after hl
        · left; simp [endOf_array]
        · right; simp [endOf_object]
      · intro _
        rcases ht with (ht | rfl) | rfl
        · cases t <;> first | trivial | cases ht
        · simp [KindOK, endOf_array]
        · simp [KindOK, endOf_object]
      · rintro rfl; rcases ht with (ht | ht) | ht <;> cases ht
      · intro h
        rw [hn] at hf
        simp only [Follows, h, Bool.not_true, Bool.false_and] at hf; cases hf
      · intro h
        rw [hn] at hf
        simp only [Follows, h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
        rcases hf.2 with rfl | h'
        · simp [endOf_array]
        · have h1 : t ≠ .objectStart := by rintro rfl; cases h
          by_cases h2 : t = .arrayStart
          · subst h2; simp [endOf_array]
          · simp only [h1, h2, ite_false]; exact g.value h'
    · rename_i hk
      refine ⟨g.rest, g.pos, (by intro h; cases h), hlen, hfits, (by intro h; cases h), (by intro h; cases h),
        (by intro h; cases h), (by intro h; cases h), fun _ => by omega, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
  | stop =>
    rw [hn] at ha
    have hp : x.pos + 1 ≤ src.length := hnonempty (by rw [hn]; rintro _ ⟨⟩) (by rw [hn]; simp)
    obtain ⟨t, e, h1, h2⟩ := g.open_token ha
    obtain ⟨k1, k2, k3, k4⟩ := kind_after (g.after hl)
    refine ⟨tail, by simp only [Cfg.act]; omega, fun _ => hp, by simp only [Cfg.act, setStop_length]; omega,
      by simpa only [Cfg.act, setStop_length] using hfits, ?_, ?_, fun _ => g.after hl, fun _ => k1, ?_, ?_, fun _ => rfl, ?_⟩
    all_goals simp only [Cfg.act]
    · intro h; rw [k3] at h; cases h
    · intro _ _; simpa [h1, setStop_last] using h2.append _
    · intro h; rw [h] at k2; cases k2
    · intro h; rw [h] at k2; cases k2
    · intro h; rw [not_wants k4] at h; cases h
  | stopBefore =>
    rw [hn] at ha
    obtain ⟨t, e, h1, h2⟩ := g.open_token ha
    obtain ⟨k1, k2, k3, k4⟩ := kind_after (g.after hl)
    refine ⟨g.rest, g.pos, fun _ => hlp, by simpa only [Cfg.act, setStop_length] using hlen,
      by simpa only [Cfg.act, setStop_length] using hfits, ?_, ?_, fun _ => g.after hl, fun _ => k1, ?_, ?_, fun _ => rfl, ?_⟩
    all_goals simp only [Cfg.act]
    · intro h; rw [k3] at h; cases h
    · intro _ _; simpa [h1, setStop_last] using h2.append _
    · intro h; rw [h] at k2; cases k2
    · intro h; rw [h] at k2; cases k2
    · intro h; rw [not_wants k4] at h; cases h
  | close =>
    rw [hn] at ha
    have hp : x.pos + 1 ≤ src.length := hnonempty (by rw [hn]; rintro _ ⟨⟩) (by rw [hn]; simp)
    obtain ⟨e, h1, h2, h3, h4⟩ := g.link ha
    have he : (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop = e.stop := by rw [h2]; rfl
    obtain ⟨k1, k2, k3, _⟩ := kind_after (a := endOf e.stop) (.inl rfl)
    refine ⟨tail, by simp only [Cfg.act]; omega, fun _ => hp, by simp only [Cfg.act, setStop_length]; omega,
      by simpa only [Cfg.act, setStop_length] using hfits, ?_, ?_, ?_, ?_, ?_, fun _ => Nat.succ_pos _, fun _ => rfl, fun _ => rfl⟩
    all_goals simp only [Cfg.act, he]
    · intro h; rw [k3] at h; cases h
    · intro _ _
      refine h4.congr fun i hi => ?_
      rw [setStop_getElem?, ite_eq_right (by omega)]
    · exact fun _ => .inl rfl
    · exact fun _ => k1
    · intro h; rw [h] at k2; cases k2
  | colon =>
    rw [hn] at ha
    have hp : x.pos + 1 ≤ src.length := hnonempty (by rw [hn]; rintro _ ⟨⟩) (by rw [hn]; simp)
    have hs : x.st = .afterKey := by simpa [Allowed] using ha
    have hk := g.kind hl; rw [hs] at hk
    exact ⟨tail, by simp only [Cfg.act]; omega, fun _ => hp, by simp only [Cfg.act]; omega, hfits,
      (by intro h; cases h), fun _ _ => g.chain hl (by rw [hs]; rfl), fun _ => .inl hk.symm, fun _ => trivial, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), fun _ => hk.symm⟩
  | comma =>
    rw [hn] at ha
    have hp : x.pos + 1 ≤ src.length := hnonempty (by rw [hn]; rintro _ ⟨⟩) (by rw [hn]; simp)
    have hs : x.st = .afterMember := by simpa [Allowed] using ha
    have hk := g.kind hl; rw [hs] at hk
    exact ⟨tail, by simp only [Cfg.act]; omega, fun _ => hp, by simp only [Cfg.act]; omega, hfits,
      (by intro h; cases h), fun _ _ => g.chain hl (by rw [hs]; rfl), fun _ => .inr ⟨rfl, hk⟩, fun _ => hk, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

/-! ### Progress -/

/-- Steps left, at most: two per input byte, because the byte after a number is seen twice. -/
def Cfg.fuel (x : Cfg) : Nat :=
  if x.st.live then 2 * x.rest.length + (if x.st.isAfter then 1 else 2) else 0

theorem fuel_adv {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hl : x.st.live = true) :
    (x.adv cap).fuel < x.fuel := by
  have ha := allowed_next hl
  have h1 : ∀ s : St, (if s.isAfter then 1 else 2 : Nat) ≤ 2 := by intro s; split <;> omega
  have h2 : (if x.st.isAfter then 1 else 2 : Nat) ≥ 1 := by split <;> omega
  -- whatever consumes a byte pays for itself
  have eat : ∀ y : Cfg, y.rest = x.rest.tail → x.rest ≠ [] ∨ y.st.live = false → y.fuel < x.fuel := by
    intro y hy hx
    simp only [Cfg.fuel, hl, ite_true, hy]
    split
    · rcases hx with hx | hx
      · have := List.length_pos_iff.mpr hx
        have := h1 y.st
        rw [List.length_tail]; omega
      · simp_all
    · omega
  have ne : x.next ≠ .stopBefore → (∀ t, x.next ≠ .go t) → x.rest ≠ [] := by
    intro a b hr; rcases next_end hr with h | h | h
    · exact a h
    · exact b _ h
    · exact b _ h
  unfold Cfg.adv
  cases hn : x.next with
  | go t =>
    refine eat _ rfl ?_
    by_cases hr : x.rest = []
    · right; rcases next_end hr with h | h | h <;> rw [hn] at h <;> cases h <;> rfl
    · exact .inl hr
  | push t =>
    have := ne (by rw [hn]; simp) (by rw [hn]; simp)
    simp only [Cfg.act]; split
    · exact eat _ rfl (.inl this)
    · show 0 < x.fuel
      simp only [Cfg.fuel, hl, ite_true]; omega
  | stopBefore =>
    rw [hn] at ha
    obtain ⟨_, k2, _, k4⟩ := kind_after (g.after hl)
    have : x.st.isAfter = false := by
      have ha' : x.st.token = true := ha
      cases h : x.st <;> rw [h] at ha' <;> first | rfl | cases ha'
    simp [Cfg.fuel, Cfg.act, hl, k2, k4, this]
  | stop | close | colon | comma => exact eat _ rfl (.inl (ne (by rw [hn]; simp) (by rw [hn]; simp)))

end VJson
