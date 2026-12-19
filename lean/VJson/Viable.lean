import VJson.Invariant
import VJson.Contract

/-!
  Why the error offset is exact. While the automaton is live, what it has read
  is always the beginning of some document, and we can say how to finish it.
  When it rejects a byte, no document starts that way.
-/

namespace VJson

/-- The same configuration with different input ahead. -/
def Cfg.ahead (x : Cfg) (z : List Byte) : Cfg := { x with rest := z }

/-- After a number has ended, the text ahead may only change to something that would also have ended it. -/
def Soft (x : Cfg) (z : List Byte) : Prop := x.st.isAfter = true → x.st ≠ .afterKey → z.head? = x.rest.head? ∨ Delim z

theorem num_of_stopBefore {x : Cfg} (h : x.next = .stopBefore) : x.st.numEnd = true := by
  have key : ∀ s : St, ∀ b, delta s b = .stopBefore → s.numEnd = true := by intro s; cases s <;> decide
  unfold Cfg.next at h; split at h
  · cases hs : x.st <;> rw [hs] at h <;> first | rfl | cases h
  · exact key _ _ h

theorem stopBefore_of_delim {x : Cfg} (h : x.st.numEnd = true) (hd : Delim x.rest) : x.next = .stopBefore := by
  unfold Cfg.next; split
  · cases hs : x.st <;> rw [hs] at h <;> first | rfl | cases h
  · rename_i b r hr
    have hb : IsDelim b := hd b (by rw [hr]; rfl)
    have h1 := delim_not b hb
    cases hs : x.st <;> rw [hs] at h <;> first | (cases h; done) | simp [delta, endIf, hb, h1]

theorem number_not_after {s : St} (h : s.numEnd = true) : s.isAfter = false := by
  cases s <;> first | rfl | cases h

theorem number_wants {s : St} (h : s.numEnd = true) : s.wantsValue = true ∧ s.live = true := by
  cases s <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- A step that consumes a byte looks at that byte only. -/
theorem adv_ahead {cap : Nat} {x : Cfg} {b : Byte} {r z : List Byte} (h : x.rest = b :: r) (hn : x.next ≠ .stopBefore)
    (hl : (x.adv cap).st ≠ .full) : (x.ahead (b :: z)).adv cap = (x.adv cap).ahead z := by
  have hn' : (x.ahead (b :: z)).next = x.next := by simp only [Cfg.next, Cfg.ahead, h]
  unfold Cfg.adv at hl ⊢
  rw [hn']
  cases he : x.next with
  | stopBefore => exact absurd he hn
  | push t =>
    rw [he] at hl
    by_cases hk : x.tape.length < cap
    · simp only [Cfg.act, Cfg.ahead, hk, ite_true, List.tail_cons]
    · simp only [Cfg.act, hk, ite_false] at hl; exact absurd rfl hl
  | _ => rfl

theorem adv_ahead_stop {cap : Nat} {x : Cfg} {z : List Byte} (h : x.next = .stopBefore) (hz : (x.ahead z).next = .stopBefore) :
    (x.ahead z).adv cap = (x.adv cap).ahead z := by
  unfold Cfg.adv; rw [h, hz]; rfl

theorem good_reach {src cap x y} (g : Good src cap x) (h : Reach cap x y) : Good src cap y := by
  induction h with
  | refl => exact g
  | step l _ ih => exact ih (good_adv g l)

theorem Reach.dead {cap x y} (h : Reach cap x y) (hx : x.st.live = false) : y = x := by
  cases h with
  | refl => rfl
  | step l _ => rw [l] at hx; cases hx

/-- A live step that is not the end of a number uses up exactly one byte. -/
theorem consumed {cap : Nat} {x : Cfg} (hn : x.next ≠ .stopBefore) (hl : (x.adv cap).st.live = true) :
    ∃ b r, x.rest = b :: r ∧ (x.adv cap).rest = r := by
  cases hr : x.rest with
  | nil =>
    rcases next_end hr with h | h | h
    · exact absurd h hn
    · simp [Cfg.adv, h, Cfg.act, St.live] at hl
    · simp [Cfg.adv, h, Cfg.act, St.live] at hl
  | cons b r =>
    refine ⟨b, r, rfl, ?_⟩
    unfold Cfg.adv at hl ⊢
    cases he : x.next with
    | stopBefore => exact absurd he hn
    | push t =>
      rw [he] at hl
      by_cases hk : x.tape.length < cap
      · simp only [Cfg.act, hk, ite_true, hr, List.tail_cons]
      · simp only [Cfg.act, hk, ite_false] at hl; cases hl
    | _ => simp only [Cfg.act, hr, List.tail_cons]

theorem rest_le {src cap x y} (g : Good src cap x) (h : Reach cap x y) (hy : y.st.live = true) : ∃ w, x.rest = w ++ y.rest := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @step x y l h ih =>
    obtain ⟨w, hw⟩ := ih (good_adv g l) hy
    have hl : (x.adv cap).st.live = true := by
      cases hd : (x.adv cap).st.live with
      | true => rfl
      | false => rw [h.dead hd, hd] at hy; cases hy
    by_cases hn : x.next = .stopBefore
    · exact ⟨w, by rw [← hw]; simp [Cfg.adv, hn, Cfg.act]⟩
    · obtain ⟨b, r, h1, h2⟩ := consumed hn hl
      exact ⟨b :: w, by rw [h1, List.cons_append, ← hw, h2]⟩

/-- **Prefixes.** A run depends only on the bytes it has read. -/
theorem prefix_run {src : List Byte} {cap : Nat} {x y : Cfg} (g : Good src cap x) (h : Reach cap x y) (hy : y.st.live = true)
    {w : List Byte} (hw : x.rest = w ++ y.rest) {z : List Byte} (hz : Soft y z) : Reach cap (x.ahead (w ++ z)) (y.ahead z) := by
  induction h generalizing w with
  | @refl x =>
    have : w = [] := by
      have := congrArg List.length hw
      rw [List.length_append] at this; exact List.length_eq_zero_iff.mp (by omega)
    subst this; exact .refl
  | @step x y l h ih =>
    have g' := good_adv g l
    have hl : (x.adv cap).st.live = true := by
      cases hd : (x.adv cap).st.live with
      | true => rfl
      | false => rw [h.dead hd, hd] at hy; cases hy
    by_cases hn : x.next = .stopBefore
    · have hr : (x.adv cap).rest = x.rest := by simp [Cfg.adv, hn, Cfg.act]
      have hnum := num_of_stopBefore hn
      have hsoft : (x.ahead (w ++ z)).next = .stopBefore := by
        cases w with
        | cons b w =>
          have : x.rest = b :: (w ++ y.rest) := hw
          rw [← hn]; simp only [Cfg.next, Cfg.ahead, this, List.cons_append]
        | nil =>
          -- nothing was read after the number, so `y` is the state just after it
          have e : y = x.adv cap := by
            cases h with
            | refl => rfl
            | step l' h' =>
              exfalso
              have ha : ((x.adv cap).adv cap).st.live = true := by
                cases hd : ((x.adv cap).adv cap).st.live with
                | true => rfl
                | false => rw [h'.dead hd, hd] at hy; cases hy
              have hn' : (x.adv cap).next ≠ .stopBefore := by
                intro e
                have h1 := num_of_stopBefore e
                have h2 : (x.adv cap).st = x.after := by simp [Cfg.adv, hn, Cfg.act]
                have h3 := (kind_after (g.after l)).2.2.2
                rw [h2] at h1; rw [number_not_after h1] at h3; cases h3
              obtain ⟨b, r, h1, h2⟩ := consumed hn' ha
              obtain ⟨v, hv⟩ := rest_le (good_adv g' l') h' hy
              have := congrArg List.length hw
              rw [List.nil_append, ← hr, h1, List.length_cons, ← h2, hv, List.length_append] at this
              omega
          have hafter : y.st.isAfter = true := by
            rw [e]; simp only [Cfg.adv, hn, Cfg.act]; exact (kind_after (g.after l)).2.2.2
          have hkey : y.st ≠ .afterKey := by
            rw [e]; simp only [Cfg.adv, hn, Cfg.act]
            rw [g.value (number_wants hnum).1]
            rcases endOf_cases x.ctx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
          rcases hz hafter hkey with hh | hd
          · rw [e, hr] at hh
            rw [← hn, List.nil_append]
            simp only [Cfg.next, Cfg.ahead]
            cases z with
            | nil => cases hx : x.rest with
              | nil => rfl
              | cons b r => rw [hx] at hh; cases hh
            | cons c z => cases hx : x.rest with
              | nil => rw [hx] at hh; cases hh
              | cons b r =>
                rw [hx] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
          · exact stopBefore_of_delim (x := x.ahead z) hnum hd
      refine .step l ?_
      rw [adv_ahead_stop hn hsoft]
      exact ih g' hy (by rw [hr]; exact hw) hz
    · obtain ⟨b, r, h1, h2⟩ := consumed hn hl
      obtain ⟨v, hv⟩ := rest_le g' h hy
      have : w = b :: v := by
        rw [h1, ← h2, hv, ← List.cons_append] at hw
        exact (List.append_cancel_right hw).symm
      subst this
      refine .step l ?_
      rw [List.cons_append, adv_ahead h1 hn (by intro e; rw [e] at hl; cases hl)]
      exact ih g' hy hv hz

/-! ## Every live state can be completed -/

theorem Good.ahead {src cap x} (g : Good src cap x) (hl : x.st.live = true) (z : List Byte) :
    Good (src.take x.pos ++ z) cap (x.ahead z) := by
  have hp := g.live_pos hl
  have ht : (src.take x.pos).length = x.pos := by rw [List.length_take]; omega
  refine ⟨?_, ?_, fun _ => ?_, g.len, g.fits, g.open_token, g.chain, g.after, g.kind, ?_, g.rejected, g.same, g.value⟩
  · show z = (src.take x.pos ++ z).drop x.pos; rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  · show x.pos ≤ (src.take x.pos ++ z).length + 1; rw [List.length_append]; omega
  · show x.pos ≤ (src.take x.pos ++ z).length; rw [List.length_append]; omega
  · intro h; have : x.st = .full := h; rw [this] at hl; cases hl

/-- The brackets that close everything that is open. -/
theorem close_all {cap : Nat} : ∀ (c : Nat) {src : List Byte} {x : Cfg}, Good src cap x → x.st = endOf c → x.ctx = c →
    ∃ z, Delim z ∧ Accepts cap (x.ahead z) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro src x g hs hc
    have hl : x.st.live = true := by
      rw [hs]; rcases endOf_cases c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl
    by_cases h0 : c = 0
    · refine ⟨[], by simp [Delim], ((x.ahead []).adv cap), .one hl rfl, ?_⟩
      have : x.st = .afterTop := by rw [hs, h0]; rfl
      simp [Cfg.adv, Cfg.next, Cfg.ahead, this, deltaEnd, Cfg.act]
    · obtain ⟨b, hb, hd⟩ : ∃ b, delta x.st b = .close ∧ IsDelim b := by
        rcases endOf_cases c with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h0
        · exact ⟨ch ']', by rw [hs, h]; decide, by decide⟩
        · exact ⟨ch '}', by rw [hs, h]; decide, by decide⟩
      have hcl : x.st.closes = true := by
        rcases endOf_cases c with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h0
        · rw [hs, h]; rfl
        · rw [hs, h]; rfl
      obtain ⟨e, h1, h2, h3, _⟩ := g.link hcl
      have he : (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop = e.stop := by rw [h2]; rfl
      -- the state just after the bracket
      have hnext : ∀ z, (x.ahead (b :: z)).next = .close := fun z => by simp only [Cfg.next, Cfg.ahead, hb]
      let y := (x.ahead [b]).adv cap
      have gy : Good _ cap y := good_adv (g.ahead hl [b]) hl
      have hy : y.st = endOf e.stop ∧ y.ctx = e.stop := by
        constructor <;> simp only [y, Cfg.adv, hnext, Cfg.act] <;> simp only [Cfg.ahead, he]
      obtain ⟨z, _, hz⟩ := ih e.stop (by omega) gy hy.1 hy.2
      refine ⟨b :: z, delim_cons hd, ?_⟩
      obtain ⟨v, r, hv⟩ := hz
      refine ⟨v, .step hl ?_, hv⟩
      have : (x.ahead (b :: z)).adv cap = y.ahead z := by
        simp only [y, Cfg.adv, hnext, Cfg.act]; rfl
      rw [this]; exact r

/-- If some text leads to a state that can be completed, so can the state it started from. -/
theorem Accepts.via {src : List Byte} {cap : Nat} {x y : Cfg} (g : Good src cap x) (hl : x.st.live = true) {w z : List Byte}
    (h : Reach cap (x.ahead w) y) (hy : y.st.live = true) (hr : y.rest = []) (hd : Delim z)
    (ha : Accepts cap (y.ahead z)) : Accepts cap (x.ahead (w ++ z)) := by
  have p := prefix_run (g.ahead hl w) h hy (w := w) (by rw [hr, List.append_nil]; rfl) (z := z) (fun _ _ => .inr hd)
  obtain ⟨v, r, hv⟩ := ha
  exact ⟨v, p.trans r, hv⟩

/-- A way to finish each kind of token. -/
def St.finish : St → List Byte
  | .str => [ch '"']
  | .esc => [ch 'n', ch '"']
  | .hexFirst => [ch '0', ch '0', ch '0', ch '0', ch '"'] | .hexD | .hex3 => [ch '0', ch '0', ch '0', ch '"']
  | .hex2 => [ch '0', ch '0', ch '"'] | .hex1 => [ch '0', ch '"']
  | .high2 => [ch '0', ch '0', ch '\\', ch 'u', ch 'D', ch 'C', ch '0', ch '0', ch '"']
  | .high1 => [ch '0', ch '\\', ch 'u', ch 'D', ch 'C', ch '0', ch '0', ch '"']
  | .lowSlash => [ch '\\', ch 'u', ch 'D', ch 'C', ch '0', ch '0', ch '"']
  | .lowU => [ch 'u', ch 'D', ch 'C', ch '0', ch '0', ch '"'] | .lowD => [ch 'D', ch 'C', ch '0', ch '0', ch '"']
  | .lowX => [ch 'C', ch '0', ch '0', ch '"']
  | .more1 => [0x80, ch '"'] | .more2 | .moreED => [0x80, 0x80, ch '"'] | .more3 | .moreF4 => [0x80, 0x80, 0x80, ch '"']
  | .moreE0 => [0xA0, 0x80, ch '"'] | .moreF0 => [0x90, 0x80, 0x80, ch '"']
  | .minus | .dot | .exp | .expSign => [ch '0']
  | s => s.left

/-- Each of those ends in the last byte of a token, or in a finished number. -/
theorem finish_ok {s : St} (h : s.token = true) :
    (∃ w c s', s.finish = w ++ [c] ∧ lexRun s w = some s' ∧ delta s' c = .stop) ∨
    (∃ s', lexRun s s.finish = some s' ∧ s'.numEnd = true) := by
  have key : (match lexRun s s.finish.dropLast, s.finish.getLast? with
      | some s', some c => decide (delta s' c = .stop)
      | _, _ => false) = true ∨
      (match lexRun s s.finish with | some s' => s'.numEnd | none => false) = true := by
    cases s <;> first | (cases h; done) | (left; decide) | (right; decide)
  rcases key with k | k
  · left
    split at k
    · rename_i s' c h1 h2
      have hne : s.finish ≠ [] := by intro e; rw [e] at h2; cases h2
      refine ⟨_, c, s', ?_, h1, by simpa using k⟩
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h2
      rw [← h2, List.dropLast_concat_getLast]
    · cases k
  · right
    split at k
    · exact ⟨_, by assumption, k⟩
    · cases k

/-- Finish the current token. -/
theorem token_finish {cap : Nat} {x : Cfg} (h : x.st.token = true) :
    ∃ y, Reach cap (x.ahead x.st.finish) y ∧ y.st = x.after ∧ y.after = x.after ∧ y.ctx = x.ctx ∧ y.rest = [] ∧
      y.tape.length = x.tape.length := by
  rcases finish_ok h with ⟨w, c, s', e, h1, h2⟩ | ⟨s', h1, h2⟩
  · have r := lex_reach (cap := cap) (x := x.ahead x.st.finish) (r := [c]) h1 e
    refine ⟨_, r.trans (.one (by cases s' <;> first | rfl | cases h2) rfl), ?_⟩
    simp only [Cfg.adv, Cfg.next, h2, Cfg.act, Cfg.ahead, setStop_length, List.tail_cons, and_self]
  · have r := lex_reach (cap := cap) (x := x.ahead x.st.finish) (r := []) h1 (by simp [Cfg.ahead])
    refine ⟨_, r.trans (.one (by exact (number_wants h2).2) rfl), ?_⟩
    have hn : ∀ v : Cfg, v.st = s' → v.rest = [] → v.next = .stopBefore := fun v a b =>
      stopBefore_of_delim (by rw [a]; exact h2) (by rw [b]; simp [Delim])
    unfold Cfg.adv
    rw [hn _ rfl rfl]
    simp only [Cfg.act, Cfg.ahead, setStop_length, and_self]

theorem Good.of_reach {src cap x y w} (g : Good src cap x) (hl : x.st.live = true) (h : Reach cap (x.ahead w) y) :
    Good (src.take x.pos ++ w) cap y := good_reach (g.ahead hl w) h

/-- One byte that opens a scalar where a value is expected, and the rest of that scalar. -/
theorem open_zero {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hs : x.st = .value) (hk : x.tape.length < cap) :
    ∃ z, Accepts cap (x.ahead z) := by
  have hl : x.st.live = true := by rw [hs]; rfl
  have ha : x.after = endOf x.ctx := g.value (by rw [hs]; rfl)
  have hd : delta x.st (ch '0') = .push .zero := by rw [hs]; decide
  have r := reach_number (cap := cap) (x := x.ahead [ch '0']) (s' := .zero) (w := []) (r := []) hd (by decide) (by decide) rfl rfl
    (by simp [Delim]) rfl hk
  have gy := g.of_reach hl r
  obtain ⟨z, h1, h2⟩ := close_all x.ctx gy ha rfl
  refine ⟨[ch '0'] ++ z, .via g hl r ?_ rfl h1 h2⟩
  show x.after.live = true
  exact (kind_after (g.after hl)).2.1

/-- After a value or a key. -/
theorem after_all {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hs : x.st = x.after) (hl : x.st.live = true)
    (hk : x.tape.length < cap) : ∃ z, (x.st ≠ .afterKey → Delim z) ∧ Accepts cap (x.ahead z) := by
  rcases g.after hl with h | ⟨h, hc⟩
  · obtain ⟨z, a, b⟩ := close_all x.ctx g (hs.trans h) rfl
    exact ⟨z, fun _ => a, b⟩
  · -- a colon and any value
    have hst : x.st = .afterKey := hs.trans h
    let y := (x.ahead [ch ':']).adv cap
    have hn : ∀ z, (x.ahead (ch ':' :: z)).next = .colon := fun z => by simp only [Cfg.next, Cfg.ahead, hst]; decide
    have gy : Good _ cap y := good_adv (g.ahead hl [ch ':']) hl
    have hy : y.st = .value ∧ y.tape.length = x.tape.length := by
      constructor <;> simp only [y, Cfg.adv, hn, Cfg.act] <;> rfl
    obtain ⟨z, v, r, hv⟩ := open_zero gy hy.1 (by rw [hy.2]; exact hk)
    refine ⟨ch ':' :: z, fun h => absurd hst h, v, .step hl ?_, hv⟩
    have : (x.ahead (ch ':' :: z)).adv cap = y.ahead z := by simp only [y, Cfg.adv, hn, Cfg.act]; rfl
    rw [this]; exact r

/-- **Completion.** Whatever has been read by a live automaton is the beginning of a document. -/
theorem complete_live {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hl : x.st.live = true)
    (hk : x.tape.length + 1 < cap) : ∃ z, Soft x z ∧ Accepts cap (x.ahead z) := by
  -- a token first, then whatever follows it
  have token : ∀ {src : List Byte} {x : Cfg}, Good src cap x → x.st.token = true → x.tape.length < cap →
      ∃ z, Accepts cap (x.ahead z) := by
    intro src x g ht hk
    have hl := token_live ht
    obtain ⟨y, r, h1, h2, h3, h4, h5⟩ := token_finish (cap := cap) ht
    have gy := g.of_reach hl r
    have hy : y.st.live = true := by rw [h1]; exact (kind_after (g.after hl)).2.1
    obtain ⟨z, hz, ha⟩ := after_all gy (h1.trans h2.symm) hy (by omega)
    refine ⟨x.st.finish ++ z, ?_⟩
    have p := prefix_run (g.ahead hl x.st.finish) r hy (w := x.st.finish) (by rw [h4, List.append_nil]; rfl) (z := z) ?_
    · obtain ⟨v, r', hv⟩ := ha
      exact ⟨v, p.trans r', hv⟩
    · exact fun _ hak => .inr (hz hak)
  have hk' : x.tape.length < cap := by omega
  -- a step on one chosen byte, then a completion of where it leads
  have byStep : ∀ b, (x.ahead [b]).next ≠ .stopBefore → ((x.ahead [b]).adv cap).st ≠ .full →
      (∃ z, Accepts cap (((x.ahead [b]).adv cap).ahead z)) → ∃ z, Accepts cap (x.ahead z) := by
    intro b h1 h2 ⟨z, v, r, hv⟩
    refine ⟨b :: z, v, .step hl ?_, hv⟩
    have := adv_ahead (cap := cap) (x := x.ahead [b]) (z := z) rfl h1 h2
    have e : (x.ahead [b]).ahead (b :: z) = x.ahead (b :: z) := rfl
    rw [← e, this]; exact r
  -- a bracket that closes an empty container
  have closing : ∀ b, delta x.st b = .close → x.st.closes = true → ∃ z, Accepts cap (x.ahead z) := by
    intro b hb hcl
    have hn : (x.ahead [b]).next = .close := by simp only [Cfg.next, Cfg.ahead, hb]
    have gy := good_adv (g.ahead hl [b]) hl
    have hst : ((x.ahead [b]).adv cap).st = endOf ((x.ahead [b]).adv cap).ctx := by simp only [Cfg.adv, hn, Cfg.act]
    obtain ⟨z, _, ha⟩ := close_all (cap := cap) _ gy hst rfl
    refine byStep b (by rw [hn]; simp) ?_ ⟨z, ha⟩
    simp only [Cfg.adv, hn, Cfg.act]
    rcases endOf_cases ((Cfg.ahead x [b]).tape[(Cfg.ahead x [b]).ctx / 2 - 1]?.getD ⟨0, 0⟩).stop with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have free : x.st.isAfter = false → (∃ z, Accepts cap (x.ahead z)) → ∃ z, Soft x z ∧ Accepts cap (x.ahead z) :=
    fun h ⟨z, a⟩ => ⟨z, fun h' _ => (by rw [h] at h'; cases h'), a⟩
  have after : x.st.isAfter = true → ∃ z, Soft x z ∧ Accepts cap (x.ahead z) := fun h => by
    obtain ⟨z, a, b⟩ := after_all g (g.same h) hl hk'
    exact ⟨z, fun _ hk => .inr (a hk), b⟩
  cases hs : x.st
  case value => exact free (by rw [hs]; rfl) (open_zero g hs hk')
  case arrayStart => exact free (by rw [hs]; rfl) (closing (ch ']') (by rw [hs]; decide) (by rw [hs]; rfl))
  case objectStart => exact free (by rw [hs]; rfl) (closing (ch '}') (by rw [hs]; decide) (by rw [hs]; rfl))
  case key =>
    have hd : delta x.st (ch '"') = .push .str := by rw [hs]; decide
    have hn : (x.ahead [ch '"']).next = .push .str := by simp only [Cfg.next, Cfg.ahead, hd]
    have he : (x.ahead [ch '"']).adv cap = x.inside .str x.after x.ctx [] := by
      have : (x.ahead [ch '"']).tape.length < cap := hk'
      simp only [Cfg.adv, hn, Cfg.act, this, ite_true]; rfl
    refine free (by rw [hs]; rfl) (byStep (ch '"') (by rw [hn]; simp) (by rw [he]; simp [Cfg.inside]) ?_)
    have gy := good_adv (g.ahead hl [ch '"']) hl
    rw [he] at gy ⊢
    exact token gy rfl (by simp [Cfg.inside]; omega)
  case afterKey | afterElement | afterMember | afterTop => exact after (by rw [hs]; rfl)
  case accept | reject | full => rw [hs] at hl; cases hl
  all_goals exact free (by rw [hs]; rfl) (token g (by rw [hs]; rfl) hk')

/-! ## What the end of a run says about the input -/

theorem Good.mono {src cap cap' x} (g : Good src cap x) (h : cap ≤ cap') (hl : x.st.live = true) : Good src cap' x :=
  { g with fits := Nat.le_trans g.fits h, full := by intro e; rw [e] at hl; cases hl }

/-- Room for more entries changes nothing until the room runs out. -/
theorem Reach.mono {cap cap' x y} (h : Reach cap x y) (hc : cap ≤ cap') (hy : y.st ≠ .full) : Reach cap' x y := by
  induction h with
  | refl => exact .refl
  | @step x y l h ih =>
    refine .step l ?_
    have : x.adv cap' = x.adv cap := by
      unfold Cfg.adv
      cases he : x.next with
      | push t =>
        by_cases hk : x.tape.length < cap
        · simp only [Cfg.act, hk, show x.tape.length < cap' by omega, ite_true]
        · exfalso
          have hf : (x.adv cap).st = .full := by simp only [Cfg.adv, he, Cfg.act, hk, ite_false]
          rw [h.dead (by rw [hf]; rfl)] at hy; exact hy hf
      | _ => rfl
    rw [this]; exact ih hy

theorem Reach.last {cap x y} (h : Reach cap x y) (hx : x.st.live = true) (hy : y.st.live = false) :
    ∃ v, Reach cap x v ∧ v.st.live = true ∧ v.adv cap = y := by
  induction h with
  | refl => rw [hx] at hy; cases hy
  | @step x y l h ih =>
    cases hl : (x.adv cap).st.live with
    | true => obtain ⟨v, a, b, c⟩ := ih hl hy; exact ⟨v, .step l a, b, c⟩
    | false => exact ⟨x, .refl, l, (h.dead hl).symm⟩

/-- What a live automaton has read is viable. -/
theorem viable_of_live {src : List Byte} {cap : Nat} {x : Cfg} (h : Reach cap (.init src) x) (hl : x.st.live = true) :
    Viable (src.take x.pos) := by
  have hc : cap ≤ max cap (x.tape.length + 2) := Nat.le_max_left _ _
  have g := (good_reach (good_init src cap) h).mono hc hl
  have h' := h.mono hc (by intro e; rw [e] at hl; cases hl)
  obtain ⟨z, hz, v, r, hv⟩ := complete_live g hl (by omega)
  have p := prefix_run (good_init src _) h' hl (w := src.take x.pos) (by
    show src = _; rw [g.rest, List.take_append_drop]) hz
  exact ⟨z, _, sound (p.trans r) hv⟩

/-- Text that the automaton stops at, after the same beginning, stops every document with that beginning. -/
theorem same_start {src : List Byte} {cap : Nat} {x : Cfg} (h : Reach cap (.init src) x) (hl : x.st.live = true) {b : Byte} {r : List Byte}
    (hb : x.rest = b :: r) (rest : List Byte) : Reach cap (.init (src.take (x.pos + 1) ++ rest)) (x.ahead (b :: rest)) := by
  have g := good_reach (good_init src cap) h
  have hs : src = src.take x.pos ++ b :: r := by rw [← hb, g.rest, List.take_append_drop]
  have hp := g.live_pos hl
  have ht : src.take (x.pos + 1) = src.take x.pos ++ [b] := by
    have hd : src.drop x.pos = b :: r := by rw [← g.rest, hb]
    have hlt : x.pos < src.length := by
      have := congrArg List.length hd
      rw [List.length_drop, List.length_cons] at this; omega
    rw [List.take_add_one]
    congr 1
    rw [List.getElem?_eq_getElem hlt]
    have := List.drop_eq_getElem_cons hlt
    rw [hd] at this
    simp only [List.cons.injEq] at this
    rw [← this.1]; rfl
  have p := prefix_run (good_init src cap) h hl (w := src.take x.pos) (by show src = _; rw [hb]; exact hs) (z := b :: rest)
    (fun _ _ => .inl (by rw [hb]; rfl))
  rw [ht, List.append_assoc]; exact p

theorem Reach.prev {cap x y} (h : Reach cap x y) : y = x ∨ ∃ p, Reach cap x p ∧ p.st.live = true ∧ p.adv cap = y := by
  induction h with
  | refl => exact .inl rfl
  | @step x y l _ ih =>
    right
    rcases ih with rfl | ⟨p, a, b, c⟩
    · exact ⟨x, .refl, l, rfl⟩
    · exact ⟨p, .step l a, b, c⟩

/-- For any live configuration there is one at the same place that any text at all may follow. -/
theorem any_rest {src : List Byte} {cap : Nat} {v : Cfg} (h : Reach cap (.init src) v) (hl : v.st.live = true) :
    ∃ u : Cfg, u.st.live = true ∧ u.pos = v.pos ∧ u.tape.length = v.tape.length ∧
      ∀ rest, Reach cap (.init (src.take v.pos ++ rest)) (u.ahead rest) := by
  rcases h.prev with rfl | ⟨p, hp, hpl, rfl⟩
  · exact ⟨.init src, rfl, rfl, rfl, fun rest => .refl⟩
  · by_cases hn : p.next = .stopBefore
    · refine ⟨p, hpl, by simp [Cfg.adv, hn, Cfg.act], by simp [Cfg.adv, hn, Cfg.act, setStop_length], fun rest => ?_⟩
      have g := good_reach (good_init src cap) hp
      have e : (p.adv cap).pos = p.pos := by simp [Cfg.adv, hn, Cfg.act]
      rw [e]
      refine prefix_run (good_init src cap) hp hpl (w := src.take p.pos) ?_ (fun h => ?_)
      · show src = _; rw [g.rest, List.take_append_drop]
      · rw [number_not_after (num_of_stopBefore hn)] at h; cases h
    · obtain ⟨b, r, h1, h2⟩ := consumed hn hl
      have e : (p.adv cap).pos = p.pos + 1 := by
        unfold Cfg.adv at hl ⊢
        cases he : p.next with
        | stopBefore => exact absurd he hn
        | push t =>
          rw [he] at hl
          by_cases hk : p.tape.length < cap
          · simp only [Cfg.act, hk, ite_true]
          · simp only [Cfg.act, hk, ite_false] at hl; cases hl
        | _ => rfl
      refine ⟨p.adv cap, hl, rfl, rfl, fun rest => ?_⟩
      rw [e]
      refine (same_start hp hpl h1 rest).trans (.one hpl ?_)
      exact adv_ahead h1 hn (by intro h; rw [h] at hl; cases hl)

def starts (t : List Entry) : List Nat := t.map Entry.start

theorem starts_setStop (t : List Entry) (j v : Nat) : starts (setStop t j v) = starts t := by
  unfold starts setStop
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_modify]
  cases t[i]? with
  | none => rfl
  | some e => simp only [Option.map_eq_map, Option.map_some]; split <;> rfl

/-- Entries are only ever added, in the order in which they start. -/
theorem starts_reach {cap : Nat} {x y : Cfg} (h : Reach cap x y) :
    ∃ l, starts y.tape = starts x.tape ++ l ∧ ∀ s ∈ l, x.pos ≤ s := by
  induction h with
  | refl => exact ⟨[], by simp, by simp⟩
  | @step x y l _ ih =>
    obtain ⟨m, e, hm⟩ := ih
    have key : ∃ k, starts (x.adv cap).tape = starts x.tape ++ k ∧ (∀ s ∈ k, x.pos ≤ s) ∧ x.pos ≤ (x.adv cap).pos := by
      unfold Cfg.adv
      cases x.next with
      | push t =>
        by_cases hk : x.tape.length < cap
        · exact ⟨[x.pos], by simp [Cfg.act, hk, starts], by simp, by simp [Cfg.act, hk]⟩
        · exact ⟨[], by simp [Cfg.act, hk], by simp, by simp [Cfg.act, hk]⟩
      | stop | stopBefore | close => exact ⟨[], by simp [Cfg.act, starts_setStop], by simp, by simp [Cfg.act]⟩
      | go _ | colon | comma => exact ⟨[], by simp [Cfg.act], by simp, by simp [Cfg.act]⟩
    obtain ⟨k, e', hk, hp⟩ := key
    refine ⟨k ++ m, by rw [e, e', List.append_assoc], fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact hk s hs
    · exact Nat.le_trans hp (hm s hs)

theorem next_of_reject {src cap x} (g : Good src cap x) (hl : x.st.live = true) (h : (x.adv cap).st = .reject) :
    x.next = .go .reject := by
  have ha := allowed_next hl
  unfold Cfg.adv at h
  cases hn : x.next with
  | go t => rw [hn] at h; simp only [Cfg.act] at h; rw [h]
  | push t =>
    rw [hn] at h ha
    by_cases hk : x.tape.length < cap
    · simp only [Cfg.act, hk, ite_true] at h
      subst h; simp only [Allowed, Bool.and_eq_true] at ha; exact absurd ha.2 (by decide)
    · simp only [Cfg.act, hk, ite_false] at h; cases h
  | stop | stopBefore =>
    rw [hn] at h; simp only [Cfg.act] at h
    have := (kind_after (g.after hl)).2.1
    rw [h] at this; cases this
  | close =>
    rw [hn] at h; simp only [Cfg.act] at h
    rcases endOf_cases (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> cases h
  | colon | comma => rw [hn] at h; cases h

theorem next_of_full {src cap x} (g : Good src cap x) (hl : x.st.live = true) (h : (x.adv cap).st = .full) :
    ∃ t, x.next = .push t ∧ x.tape.length = cap := by
  unfold Cfg.adv at h
  cases hn : x.next with
  | go t => rw [hn] at h; simp only [Cfg.act] at h; subst h; exact absurd hn (next_ne_full x)
  | push t =>
    rw [hn] at h
    by_cases hk : x.tape.length < cap
    · have ha := allowed_next hl
      rw [hn] at ha
      simp only [Cfg.act, hk, ite_true] at h
      subst h; simp only [Allowed, Bool.and_eq_true] at ha; exact absurd ha.2 (by decide)
    · exact ⟨t, rfl, by have := g.fits; omega⟩
  | stop | stopBefore =>
    rw [hn] at h; simp only [Cfg.act] at h
    have := (kind_after (g.after hl)).2.1
    rw [h] at this; cases this
  | close =>
    rw [hn] at h; simp only [Cfg.act] at h
    rcases endOf_cases (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> cases h
  | colon | comma => rw [hn] at h; cases h

/-- The tape of a document that starts with what `u` has read: what `u` has, then entries that start later. -/
theorem later_entries {cap : Nat} {d : List Byte} {t : List Entry} (hd : Document d t) {u : Cfg} (h : Reach cap (.init d) u)
    (hl : u.st.live = true) : ∃ l, starts t = starts u.tape ++ l ∧ ∀ s ∈ l, u.pos ≤ s := by
  obtain ⟨y, a, b, rfl⟩ := (complete_run (cap := max cap t.length) hd).1 (Nat.le_max_right _ _)
  have h' := h.mono (Nat.le_max_left cap y.tape.length) (by intro e; rw [e] at hl; cases hl)
  exact starts_reach (h'.resume a (by rw [b]; rfl))

/-- The automaton rejects at the first byte that no document could have there,
    and no more entries had started by then than fit. -/
theorem reject_at {src : List Byte} {cap : Nat} {y : Cfg} (h : Reach cap (.init src) y) (hy : y.st = .reject) :
    ∃ off, y.pos = off + 1 ∧ off ≤ src.length ∧ Viable (src.take off) ∧ (off < src.length → ¬ Viable (src.take (off + 1))) ∧
      ∀ rest t e, Document (src.take off ++ rest) t → t[cap]? = some e → off ≤ e.start := by
  obtain ⟨v, hv, hl, rfl⟩ := h.last rfl (by rw [hy]; rfl)
  have g := good_reach (good_init src cap) hv
  have hn := next_of_reject g hl hy
  refine ⟨v.pos, by simp [Cfg.adv, hn, Cfg.act], g.live_pos hl, viable_of_live hv hl, fun hlt => ?_, fun rest t e hd he => ?_⟩
  · rintro ⟨rest, t, hd⟩
    obtain ⟨b, r, hb⟩ : ∃ b r, v.rest = b :: r := List.exists_cons_of_ne_nil (by
      intro e; have := congrArg List.length e; rw [g.rest, List.length_drop, List.length_nil] at this; omega)
    have r' := same_start hv hl hb rest
    have hn' : (v.ahead (b :: rest)).next = .go .reject := by
      rw [← hn]; simp only [Cfg.next, Cfg.ahead, hb]
    have hs : ((v.ahead (b :: rest)).adv cap).st = .reject := by simp only [Cfg.adv, hn', Cfg.act]
    have full := r'.trans (.one hl rfl)
    by_cases hk : t.length ≤ cap
    · obtain ⟨z, a, c, _⟩ := (complete_run hd).1 hk
      have := full.unique a (by rw [hs]; rfl) (by rw [c]; rfl)
      rw [this, c] at hs; cases hs
    · obtain ⟨z, a, c⟩ := (complete_run (cap := cap) hd).2 (by omega)
      have := full.unique a (by rw [hs]; rfl) (by rw [c]; rfl)
      rw [this, c] at hs; cases hs
  · obtain ⟨u, ul, up, ut, ur⟩ := any_rest hv hl
    obtain ⟨l, e1, e2⟩ := later_entries hd (ur rest) ul
    have h1 : (starts t)[cap]? = some e.start := by rw [starts, List.getElem?_map, he]; rfl
    have hfit := g.fits
    have hlen : (starts (u.ahead rest).tape).length = v.tape.length := by
      show (starts u.tape).length = _; rw [starts, List.length_map, ut]
    rw [e1, List.getElem?_append_right (by rw [hlen]; exact hfit)] at h1
    have := e2 _ (List.mem_of_getElem? h1)
    rw [← up]; exact this

/-- **Exact errors.** -/
theorem reject_exact {src : List Byte} {cap : Nat} {y : Cfg} (h : Reach cap (.init src) y) (hy : y.st = .reject) :
    ∃ off, y.pos = off + 1 ∧ StopsAt src off ∧ ∀ i ≤ off, ¬ NeedsMore src cap i := by
  obtain ⟨off, h1, h2, h3, h4, h5⟩ := reject_at h hy
  refine ⟨off, h1, ⟨h2, h3, h4, fun t d => ?_⟩, fun i hi hm => ?_⟩
  · by_cases hk : t.length ≤ cap
    · obtain ⟨z, a, c, _⟩ := (complete_run d).1 hk
      have := h.unique a (by rw [hy]; rfl) (by rw [c]; rfl)
      rw [this, c] at hy; cases hy
    · obtain ⟨z, a, c⟩ := (complete_run (cap := cap) d).2 (by omega)
      have := h.unique a (by rw [hy]; rfl) (by rw [c]; rfl)
      rw [this, c] at hy; cases hy
  · -- a document that goes on from `off` also goes on from `i`
    obtain ⟨rest, t, d⟩ := h3
    have e : src.take off = src.take i ++ (src.take off).drop i := by
      have := List.take_append_drop i (src.take off)
      rw [List.take_take, Nat.min_eq_left hi] at this; exact this.symm
    rw [e, List.append_assoc] at d
    obtain ⟨x, hx, hs⟩ := hm.2.2 _ t d
    rw [← List.append_assoc, ← e] at d
    have := h5 rest t x d hx
    omega

/-- **Exact shortage.** -/
theorem full_exact {src : List Byte} {cap : Nat} {y : Cfg} (h : Reach cap (.init src) y) (hy : y.st = .full) :
    ∃ i, NeedsMore src cap i := by
  obtain ⟨v, hv, hl, rfl⟩ := h.last rfl (by rw [hy]; rfl)
  have g := good_reach (good_init src cap) hv
  obtain ⟨s, hn, hk⟩ := next_of_full g hl hy
  obtain ⟨b, r, hb⟩ : ∃ b r, v.rest = b :: r := by
    cases hr : v.rest with
    | nil => rcases next_end hr with e | e | e <;> rw [hn] at e <;> cases e
    | cons b r => exact ⟨b, r, rfl⟩
  have hlt : v.pos < src.length := by
    have := congrArg List.length hb
    rw [g.rest, List.length_drop, List.length_cons] at this; omega
  -- with room for one more entry the automaton goes on
  have hv' := hv.mono (Nat.le_succ cap) (by intro e; rw [e] at hl; cases hl)
  have hroom : v.tape.length < cap + 1 := by omega
  have ha := allowed_next hl
  rw [hn] at ha
  simp only [Allowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
  have hsl : s.live = true := by
    rcases ha.2 with (h | h) | h
    · exact token_live h
    · rw [h]; rfl
    · rw [h]; rfl
  have next : (v.adv (cap + 1)).st = s ∧ (v.adv (cap + 1)).pos = v.pos + 1 := by
    constructor <;> simp only [Cfg.adv, hn, Cfg.act, hroom, ite_true]
  refine ⟨v.pos + 1, hlt, ?_, fun rest t hd => ?_⟩
  · have := viable_of_live (hv'.trans (.one hl rfl)) (by rw [next.1]; exact hsl)
    rw [next.2] at this; exact this
  · have r' := (same_start hv' hl hb rest).trans (.one hl rfl)
    have hn' : (v.ahead (b :: rest)).next = .push s := by rw [← hn]; simp only [Cfg.next, Cfg.ahead, hb]
    have hroom' : (v.ahead (b :: rest)).tape.length < cap + 1 := hroom
    obtain ⟨l, e1, _⟩ := later_entries hd r' (by simp only [Cfg.adv, hn', Cfg.act, hroom', ite_true]; exact hsl)
    have h1 : (starts t)[cap]? = some v.pos := by
      rw [e1]
      simp only [Cfg.adv, hn', Cfg.act, hroom', ite_true]
      have : (starts (v.tape ++ [⟨v.pos, v.ctx⟩])) = starts v.tape ++ [v.pos] := by simp [starts]
      show (starts (v.tape ++ [⟨v.pos, v.ctx⟩]) ++ l)[cap]? = _
      rw [this, List.append_assoc, List.getElem?_append_right (by simp [starts, hk]), starts, List.length_map, hk, Nat.sub_self]
      rfl
    rw [starts, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨e, he, hs⟩ := h1
    exact ⟨e, he, by omega⟩

end VJson
