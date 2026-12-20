import VJson.Core.StrictProof
import VJson.Disturb

/-! The portable parser when the input changes while it runs. What it answers
    then means little, but it stays in bounds, finishes, and every offset it
    leaves on the tape is inside the input. -/

namespace VJson

/-- Tape entry `k` is a place in an input of `n` bytes. -/
def EntryIn (n : Nat) (e : Entry) : Prop := e.start < n ∧ 1 ≤ e.stop ∧ e.stop ≤ n

/-- A result without a tape: 0, or an error offset that is not past the end. -/
def Stopped (n : Nat) (r : BitVec 32) : Prop := r = 0 ∨ ∃ off ≤ n, r.toInt = -((off : Int) + 1)

/-- What the parsers still promise, for the portable program's memory. -/
def InRange (n cap : Nat) (m : Nat → Byte) (r : BitVec 32) : Prop :=
  Stopped n r ∨ 0 < r.toInt ∧ ∃ t, t.length ≤ cap ∧ t.length ≤ n ∧ r = .ofNat 32 t.length ∧ TapeAt m t ∧ ∀ e ∈ t, EntryIn n e

theorem inRange_of_tape {n cap : Nat} {m : Nat → Byte} {r : BitVec 32} {t : List Entry}
    (hn : n < 2 ^ 31) (hc : t.length ≤ cap) (hl : t.length ≤ n) (hk : r = .ofNat 32 t.length)
    (ho : TapeAt m t) (he : ∀ e ∈ t, EntryIn n e) : InRange n cap m r := by
  by_cases hz : t.length = 0
  · exact .inl (.inl (by rw [hk, hz]; rfl))
  · exact .inr ⟨by rw [hk, Core.toInt_pos (by omega)]; omega, t, hc, hl, hk, ho, he⟩

/-! ## The automaton on input that changes -/

/-- Following parent links from context `c` leads to entry `j`. -/
inductive OnChain (t : List Entry) : Nat → Nat → Prop
  | here {c} : 2 ≤ c → OnChain t c (c / 2 - 1)
  | up {c e j} : 2 ≤ c → t[c / 2 - 1]? = some e → OnChain t e.stop j → OnChain t c j

theorem OnChain.congr {t u : List Entry} {c j : Nat} (h : OnChain t c j) (hc : Chain t c) (hu : ∀ i < c / 2, u[i]? = t[i]?) : OnChain u c j := by
  induction h with
  | here h => exact .here h
  | @up c e j h1 h2 _ ih =>
    cases hc with
    | top => omega
    | link _ h3 h4 h5 =>
      rw [h2, Option.some.injEq] at h3; subst h3
      exact .up h1 ((hu _ (by omega)).trans h2) (ih h5 fun i hi => hu i (by omega))

/-- Every entry is a place in the input, unless it is still open. -/
structure Tidy (n : Nat) (x : Cfg) : Prop where
  entries : x.st.live = true ∨ x.st = .accept → ∀ j e, x.tape[j]? = some e → e.start < n ∧
    ((1 ≤ e.stop ∧ e.stop ≤ n) ∨ OnChain x.tape x.ctx j ∨ (x.st.token = true ∧ j + 1 = x.tape.length))
  top : x.st = .accept → x.ctx = 0
  short : x.tape.length ≤ n

theorem tidy_init (src : List Byte) : Tidy src.length (.init src) := ⟨fun _ j e h => by simp [Cfg.init] at h, (by intro h; cases h), Nat.zero_le _⟩

theorem accept_from : ∀ s : St, (∀ b, delta s b ≠ .go .accept) ∧ (deltaEnd s = .go .accept → s = .afterTop) := by
  intro s; exact ⟨fun b => (not_full_delta s b).2.1, by cases s <;> decide⟩

theorem next_accept {x : Cfg} (h : x.next = .go .accept) : x.st = .afterTop := by
  unfold Cfg.next at h; split at h
  · exact (accept_from _).2 h
  · exact absurd h ((accept_from _).1 _)

theorem tidy_adv {src : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (hl : x.st.live = true) (d : Tidy src.length x) : Tidy src.length (x.adv cap) := by
  have ha := allowed_next hl
  have old := d.entries (.inl hl)
  have g' := good_adv g hl
  have hlp := g.live_pos hl
  unfold Cfg.adv at g' ⊢
  -- closing the last entry
  have closing : ∀ v, 1 ≤ v → v ≤ src.length → x.st.token = true → ∀ j e, (setStop x.tape (x.tape.length - 1) v)[j]? = some e → e.start < src.length ∧
      ((1 ≤ e.stop ∧ e.stop ≤ src.length) ∨ OnChain (setStop x.tape (x.tape.length - 1) v) x.ctx j ∨ (x.after.token = true ∧ j + 1 = (setStop x.tape (x.tape.length - 1) v).length)) := by
    intro v h1 h2 ht j e he
    obtain ⟨t, z, hz, hc⟩ := g.open_token ht
    rw [setStop_getElem?] at he
    by_cases hj : j = x.tape.length - 1
    · rw [ite_eq_left hj, Option.map_eq_some_iff] at he
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨(old j e' he').1, .inl ⟨h1, h2⟩⟩
    · rw [ite_eq_right hj] at he
      obtain ⟨a, b⟩ := old j e he
      refine ⟨a, ?_⟩
      rcases b with b | b | ⟨_, b⟩
      · exact .inl b
      · have hlen : x.tape.length = t.length + 1 := by rw [hz]; simp
        have hc' : Chain x.tape x.ctx := by rw [hz]; exact hc.append _
        have := hc.lt
        exact .inr (.inl (b.congr hc' fun i hi => by rw [setStop_getElem?, ite_eq_right (by omega)]))
      · omega
  cases hn : x.next with
  | go t =>
    rw [hn] at ha
    simp only [Cfg.act]
    refine ⟨fun hs j e he => ?_, fun hs => ?_, d.short⟩
    · obtain ⟨a, b⟩ := old j e he
      refine ⟨a, ?_⟩
      rcases b with b | b | ⟨b, c⟩
      · exact .inl b
      · exact .inr (.inl b)
      · refine .inr (.inr ⟨?_, c⟩)
        rcases hs with hs | hs
        · simp only [Allowed, hs, Bool.not_true, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
          rcases ha with (rfl | ⟨_, h⟩) | ⟨_, h⟩
          · exact b
          · exact h
          · rw [h] at b; cases b
        · subst hs; rw [next_accept hn] at b; cases b
    · subst hs
      have hk := g.kind hl; rw [next_accept hn] at hk
      rcases endOf_cases x.ctx with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · simp only [KindOK, h] at hk; cases hk
      · simp only [KindOK, h] at hk; cases hk
  | push t =>
    rw [hn] at ha g'
    simp only [Allowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ha
    obtain ⟨⟨hnt, _⟩, ht⟩ := ha
    have hc := g.chain hl hnt
    simp only [Cfg.act] at g' ⊢
    split
    · rename_i hk
      rw [ite_eq_left hk] at g'
      have hp : x.pos < src.length := by
        have := g'.live_pos (by simp only; rcases ht with (ht | rfl) | rfl <;> first | exact token_live ht | rfl)
        simp only at this; omega
      refine ⟨fun _ j e he => ?_, fun hs => ?_, by have := g.len; simp; omega⟩
      · simp only at he ⊢
        have up : ∀ c, c = 2 * (x.tape.length + 1) ∨ c = 2 * (x.tape.length + 1) + 1 → ∀ j, j = x.tape.length ∨ OnChain x.tape x.ctx j →
            OnChain (x.tape ++ [⟨x.pos, x.ctx⟩]) c j := by
          intro c hc' j hj
          have hc2 : c / 2 - 1 = x.tape.length := by omega
          rcases hj with rfl | hj
          · rw [← hc2]; exact .here (by omega)
          · refine .up (e := ⟨x.pos, x.ctx⟩) (by omega) (by rw [hc2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) ?_
            exact hj.congr hc fun i hi => List.getElem?_append_left (by have := hc.lt; omega)
        by_cases hj : j < x.tape.length
        · rw [List.getElem?_append_left hj] at he
          obtain ⟨a, b⟩ := old j e he
          refine ⟨a, ?_⟩
          rcases b with b | b | ⟨b, _⟩
          · exact .inl b
          · right; left
            by_cases h1 : t = .arrayStart
            · simp only [h1, ite_true]; exact up _ (.inl rfl) j (.inr b)
            · by_cases h2 : t = .objectStart
              · simp only [h2, ite_true, reduceCtorEq, ite_false]; exact up _ (.inr rfl) j (.inr b)
              · simp only [h1, h2, ite_false]
                exact b.congr hc fun i hi => List.getElem?_append_left (by have := hc.lt; omega)
          · rw [hnt] at b; cases b
        · have hj' : j = x.tape.length := by have := (List.getElem?_eq_some_iff.mp he).1; simp at this; omega
          subst hj'
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at he
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
          refine ⟨hp, .inr ?_⟩
          rcases ht with (ht | rfl) | rfl
          · right; exact ⟨ht, by simp⟩
          · left; simp only [ite_true]; exact up _ (.inl rfl) _ (.inl rfl)
          · left; simp only [ite_true, reduceCtorEq, ite_false]; exact up _ (.inr rfl) _ (.inl rfl)
      · simp only at hs; subst hs; rcases ht with (ht | ht) | ht <;> cases ht
    · exact ⟨fun hs => (by rcases hs with hs | hs <;> cases hs), (by intro hs; cases hs), d.short⟩
  | stop =>
    rw [hn] at ha g'
    have hp := g'.live_pos (kind_after (g.after hl)).2.1
    simp only [Cfg.act] at hp ⊢
    refine ⟨fun _ => closing _ (by omega) hp ha, fun hs => (by have := (kind_after (g.after hl)).2.1; simp only at hs; rw [hs] at this; cases this), ?_⟩
    simpa only [setStop_length] using d.short
  | stopBefore =>
    rw [hn] at ha
    have hlen := g.len
    obtain ⟨t, z, hz, _⟩ := g.open_token ha
    simp only [Cfg.act]
    refine ⟨fun _ => closing _ (by rw [hz] at hlen; simp at hlen; omega) hlp ha, fun hs => (by have := (kind_after (g.after hl)).2.1; simp only at hs; rw [hs] at this; cases this), ?_⟩
    simpa only [setStop_length] using d.short
  | close =>
    rw [hn] at ha
    obtain ⟨e, h1, h2, h3, h4⟩ := g.link ha
    have he : (x.tape[x.ctx / 2 - 1]?.getD ⟨0, 0⟩).stop = e.stop := by rw [h2]; rfl
    have hj := (List.getElem?_eq_some_iff.mp h2).1
    have hlen := g.len
    simp only [Cfg.act, he]
    refine ⟨fun _ j f hf => ?_, fun hs => (by have := (kind_after (a := endOf e.stop) (.inl rfl)).2.1; simp only at hs; rw [hs] at this; cases this), by simpa only [setStop_length] using d.short⟩
    rw [setStop_getElem?] at hf
    by_cases hj' : j = x.ctx / 2 - 1
    · rw [ite_eq_left hj', Option.map_eq_some_iff] at hf
      obtain ⟨f', hf', rfl⟩ := hf
      exact ⟨(old j f' hf').1, .inl ⟨by simp only; omega, by simp only; omega⟩⟩
    · rw [ite_eq_right hj'] at hf
      obtain ⟨a, b⟩ := old j f hf
      refine ⟨a, ?_⟩
      rcases b with b | b | ⟨b, _⟩
      · exact .inl b
      · right; left
        cases b with
        | here => exact absurd rfl hj'
        | up _ h2' b =>
          rw [h2, Option.some.injEq] at h2'; subst h2'
          exact b.congr h4 fun i hi => by rw [setStop_getElem?, ite_eq_right (by omega)]
      · have : x.st.token = false := by cases h : x.st <;> rw [h] at ha <;> first | rfl | cases ha
        rw [this] at b; cases b
  | colon =>
    rw [hn] at ha
    have hs : x.st = .afterKey := by simpa [Allowed] using ha
    refine ⟨fun _ j e he => ?_, (by intro h; cases h), d.short⟩
    obtain ⟨a, b⟩ := old j e he
    exact ⟨a, b.imp_right (Or.imp_right fun ⟨h, _⟩ => by rw [hs] at h; cases h)⟩
  | comma =>
    rw [hn] at ha
    have hs : x.st = .afterMember := by simpa [Allowed] using ha
    refine ⟨fun _ j e he => ?_, (by intro h; cases h), d.short⟩
    obtain ⟨a, b⟩ := old j e he
    exact ⟨a, b.imp_right (Or.imp_right fun ⟨h, _⟩ => by rw [hs] at h; cases h)⟩

/-- When the parser accepts, nothing is open. -/
theorem Tidy.done {n : Nat} {x : Cfg} (d : Tidy n x) (h : x.st = .accept) : ∀ e ∈ x.tape, EntryIn n e := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨a, b⟩ := d.entries (.inr h) j _ (List.getElem?_eq_getElem hj)
  rcases b with b | b | ⟨b, _⟩
  · exact ⟨a, b⟩
  · rw [d.top h] at b; cases b <;> omega
  · rw [h] at b; cases b

/-- The bytes ahead can change without any harm to what the parser relies on. -/
theorem Good.swap {src src' : List Byte} {cap : Nat} {x : Cfg} (g : Good src cap x) (h : src'.length = src.length) : Good src' cap { x with rest := src'.drop x.pos } :=
  ⟨rfl, by simpa only [h] using g.pos, by simpa only [h] using g.live_pos, g.len, g.fits, g.open_token, g.chain, g.after, g.kind,
    by simpa only [h] using g.full, g.rejected, g.same, g.value⟩

namespace Core
open Instr Cond

/-- The environment replaces the bytes of the input. Its length is an argument and stays. -/
def input : Isa.Swaps isa (Nat → Byte) where
  sw c s := { s with src := (List.range s.src.length).map c }
  sw_sw a b s := by simp only [List.length_map, List.length_range]
  own s := ⟨fun i => s.src.getD i 0, by
    have : s.src = (List.range s.src.length).map fun i => s.src.getD i 0 := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [List.getElem?_eq_getElem h1]
    cases s; simp only [State.mk.injEq, true_and]; exact ⟨this, trivial⟩⟩
  test a c s := by cases c <;> rfl

/-- Whether an instruction leaves the input alone. -/
def noInput : Instr → Bool
  | .ldsrc .. | .plain .. => false
  | _ => true

theorem noInput_quiet (i : Instr) (h : noInput i = true) : input.Quiet ok i := by
  intro a s
  cases i <;> first | (cases h; done) | exact ⟨Iff.rfl, rfl⟩

/-- `p` finishes from `s` in at most `n` steps, in bounds, whatever happens to the input. -/
abbrev Always (p : P) (s : State) (n : Nat) (Q : State → Prop) : Prop := isa.Always ok input.any p s n Q

/-- The same state with another input of the same length. -/
def State.withSrc (s : State) (l : List Byte) : State := { s with src := l }

theorem sw_eq (a : Nat → Byte) (s : State) : ∃ l, l.length = s.src.length ∧ input.sw a s = s.withSrc l := ⟨_, by simp, rfl⟩
theorem eq_sw (s : State) {l : List Byte} (h : l.length = s.src.length) : ∃ a, s.withSrc l = input.sw a s := by
  refine ⟨fun i => l.getD i 0, ?_⟩
  simp only [State.withSrc, input, State.mk.injEq, true_and, and_true]
  apply List.ext_getElem (by simp [h])
  intro i h1 h2; simp [List.getElem?_eq_getElem h1]

/-- A statement about a state that does not depend on what the input is. -/
def Blind (Q : State → Prop) : Prop := ∀ s l, l.length = s.src.length → Q s → Q (s.withSrc l)

theorem runs_input {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : isa.Runs ok p s n Q) : isa.Runs ok p s n (fun u => Q u ∧ u.src = s.src) := by
  obtain ⟨u, c, e, hc, hq⟩ := h
  exact ⟨u, c, e, hc, hq, e.preserves (fun s : State => s.src) (fun i s => by cases i <;> rfl)⟩

/-- A program that never looks at the input does what it always does. -/
theorem Always.quiet {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : isa.Runs ok p s n Q) (hp : p.all noInput (fun _ => true) = true) (hq : Blind Q) :
    Always p s n Q := by
  obtain ⟨a, ha⟩ := input.own s
  have := Isa.Always.quiet noInput_quiet hp (runs_input h) a
  rw [← ha] at this
  refine this.mono (Nat.le_refl _) ?_
  rintro v ⟨u, b, ⟨h, _⟩, rfl⟩
  obtain ⟨l, hl, e⟩ := sw_eq b u
  rw [e]; exact hq u l hl h

/-- The same when the bytes have already changed. -/
theorem Always.quietFrom {p : P} {s : State} {l : List Byte} {n : Nat} {Q : State → Prop} (h : isa.Runs ok p s n Q) (hp : p.all noInput (fun _ => true) = true) (hq : Blind Q)
    (hl : l.length = s.src.length) : Always p (s.withSrc l) n Q := by
  obtain ⟨a, ha⟩ := eq_sw s hl
  rw [ha]
  refine (Isa.Always.quiet noInput_quiet hp (runs_input h) a).mono (Nat.le_refl _) ?_
  rintro v ⟨u, b, ⟨h, _⟩, rfl⟩
  obtain ⟨l, hl, e⟩ := sw_eq b u
  rw [e]; exact hq u l hl h

/-- One that looks once does what it would have done had the input always been what it saw. -/
theorem Always.once {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : ∀ l, l.length = s.src.length → isa.Runs ok p (s.withSrc l) n Q)
    (hp : p.once noInput = true) (hq : Blind Q) : Always p s n Q := by
  obtain ⟨a, ha⟩ := input.own s
  have := Isa.Always.once (Q := fun _ => Q) noInput_quiet hp (fun a => by obtain ⟨l, hl, e⟩ := sw_eq a s; rw [e]; exact h l hl) a
  rw [← ha] at this
  refine this.mono (Nat.le_refl _) ?_
  rintro v ⟨_, u, b, h, rfl⟩
  obtain ⟨l, hl, e⟩ := sw_eq b u
  rw [e]; exact hq u l hl h

/-! ### What a program leaves alone -/

/-- `Same`, except that the bytes of the input may have changed. -/
structure SameC (R : List Reg) (V : List Var) (o : Bool) (s u : State) : Prop where
  r : ∀ q, R.contains q = false → u.r q = s.r q
  v : ∀ i, V.contains i = false → u.v i = s.v i
  out : o = false → u.out = s.out
  len : u.src.length = s.src.length
  tab : u.tab = s.tab
  size : u.size = s.size

theorem Always.same (R : List Reg) (V : List Var) (o : Bool) {p : P} {s : State} {n : Nat} {Q : State → Prop} (h : Always p s n Q)
    (hp : p.all (only R V o) (fun _ => true) = true) : Always p s n (fun u => Q u ∧ SameC R V o s u) := by
  refine Isa.Safe.relates (f := only R V o) (SameC R V o) (fun s => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩)
    (fun h h' => ⟨fun q hq => (h'.r q hq).trans (h.r q hq), fun i hi => (h'.v i hi).trans (h.v i hi), fun e => (h'.out e).trans (h.out e), h'.len.trans h.len,
      h'.tab.trans h.tab, h'.size.trans h.size⟩) ?_ (fun i s hi => ?_) h (by simpa using hp)
  · rintro s s' ⟨a, rfl⟩
    obtain ⟨l, hl, e⟩ := sw_eq a s
    rw [e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, hl, rfl, rfl⟩
  · have := same_step i s hi
    exact ⟨this.r, this.v, this.out, congrArg _ this.src, this.tab, this.size⟩

/-! ### The parser -/

variable {o₀ : Nat → Byte} {n cap : Nat} {s : State} {tb : List Byte}

/-- The automaton's state is in the registers, for some input of `n` bytes. -/
def InvC (o₀ : Nat → Byte) (n cap : Nat) (tb : List Byte) (k : Nat) (s : State) : Prop :=
  ∃ src x, src.length = n ∧ Good src cap x ∧ Tidy n x ∧ Rel o₀ src cap x s ∧ s.tab = tb ∧ x.fuel ≤ k

theorem InvC.blind (k : Nat) : Blind (InvC o₀ n cap tb k) := by
  rintro s l hl ⟨src, x, rfl, g, d, h, ht, hk⟩
  have hs : l.length = src.length := by rw [hl, h.input]
  refine ⟨l, { x with rest := l.drop x.pos }, hs, g.swap hs, ⟨d.entries, d.top, d.short⟩,
    ⟨h.i, by rw [hs]; exact h.n, h.k, h.capacity, h.st, h.af, h.ctx, rfl, h.tab, h.size, h.out, h.fresh⟩, ht, ?_⟩
  have : (l.drop x.pos).length = x.rest.length := by rw [g.rest, List.length_drop, List.length_drop, hs]
  simpa only [Cfg.fuel, this] using hk

/-- After the lookups. What `A` holds was right for the input at that moment. -/
def LookedC (o₀ : Nat → Byte) (n cap : Nat) (tb : List Byte) (k : Nat) (v : State) : Prop :=
  ∃ src x u l, src.length = n ∧ Good src cap x ∧ x.st.live = true ∧ Tidy n x ∧ Looked o₀ src cap x u ∧ u.tab = tb ∧ x.fuel ≤ k ∧ l.length = n ∧ v = u.withSrc l

theorem LookedC.blind (k : Nat) : Blind (LookedC o₀ n cap tb k) := by
  rintro s l hl ⟨src, x, u, l', h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  exact ⟨src, x, u, l, h1, h2, h3, h4, h5, h6, h7, hl.trans h8, rfl⟩

theorem tidy_reach {src : List Byte} {cap : Nat} {x y : Cfg} (g : Good src cap x) (d : Tidy src.length x) (h : Reach cap x y) : Tidy src.length y := by
  induction h with
  | refl => exact d
  | step l _ ih => exact ih (good_adv g l) (tidy_adv g l d)

theorem lookup_always (hn : n < 2 ^ 31) {k : Nat} (h : InvC o₀ n cap tb k s) (ht : isa.test (.lti ST St.accept.enc) s = true) :
    Always (.seq classify (.block lookup)) s 7 (LookedC o₀ n cap tb k) := by
  refine Always.once (fun l hl => ?_) (by decide) (LookedC.blind k)
  obtain ⟨src, x, rfl, g, d, hrel, htab, hk⟩ := InvC.blind k s l hl h
  have ht : x.st.live = true := by rw [← live_test hrel]; exact ht
  refine (runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [] true (run_lookup hn g hrel ht) (by decide)).mono (Nat.le_refl _) fun v ⟨hv, k1⟩ => ?_
  exact ⟨src, x, v, v.src, rfl, g, ht, d, hv, k1.tab.trans htab, hk, by rw [hv.1.input], rfl⟩

theorem skip_always (hn : n < 2 ^ 31) {k : Nat} (h : InvC o₀ n cap tb k s) (hs : s.r ST = .ofNat 32 St.str.enc) : Always skip s 24 (InvC o₀ n cap tb k) := by
  refine Always.once (fun l hl => ?_) (by decide) (InvC.blind k)
  obtain ⟨src, x, rfl, g, d, hrel, htab, hk⟩ := InvC.blind k s l hl h
  have hx : x.st = .str := by
    have e : BitVec.ofNat 32 x.st.enc = .ofNat 32 St.str.enc := hrel.st.symm.trans hs
    have := x.st.enc_le
    have e := congrArg BitVec.toNat e
    rw [toNat_ofNat (by omega), toNat_ofNat (by decide)] at e
    exact St.enc_inj e
  refine (runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [] true (run_skip hn g hx hrel) (by decide)).mono (Nat.le_refl _) fun v ⟨⟨j, hr, hv⟩, k1⟩ => ?_
  exact ⟨src, x.skip j, rfl, good_reach g hr, tidy_reach g d hr, hv, k1.tab.trans htab, Nat.le_trans (fuel_skip j) hk⟩

theorem dispatch_always {wide : Bool} (hn : n < 2 ^ 31) (hcap : cap < 2 ^ 32) {k : Nat} (h : LookedC o₀ n cap tb k s) :
    Always (dispatch wide) s (turnSteps wide - 8) (fun u => ∃ k' < k, InvC o₀ n cap tb k' u) := by
  obtain ⟨src, x, u, l, rfl, g, hl, d, ⟨h, ha⟩, htab, hk, hlen, rfl⟩ := h
  have hlen : l.length = u.src.length := by rw [hlen, h.input]
  obtain ⟨t1, t2⟩ := code_test ha
  have hf := fuel_adv g hl
  have next : ∀ {p : P} {m : Nat}, isa.Runs ok p u m (Rel o₀ src cap (x.adv cap)) → p.all noInput (fun _ => true) = true → p.all (only [0, 1, 2, 3, 4, 5, 6, 7, 8] [] true) (fun _ => true) = true →
      Always p (u.withSrc l) m (InvC o₀ src.length cap tb (k - 1)) := fun hr h1 h2 =>
    Always.quietFrom ((runs_same [0, 1, 2, 3, 4, 5, 6, 7, 8] [] true hr h2).mono (Nat.le_refl _) fun w ⟨hw, k2⟩ =>
      ⟨src, x.adv cap, rfl, good_adv g hl, tidy_adv g hl d, hw, k2.tab.trans htab, by omega⟩) h1 (InvC.blind _) hlen
  have less : ∀ w, InvC o₀ src.length cap tb (k - 1) w → ∃ k' < k, InvC o₀ src.length cap tb k' w := fun w h => ⟨k - 1, by omega, h⟩
  rcases code_cases x.st x.next with ⟨e, h1, t, hx⟩ | ⟨e, hs, hx⟩ | ⟨e, h1⟩
  · refine (Isa.Always.ite (n := 2) (fun _ => (next (run_go hx u ⟨h, e ▸ ha⟩) (by decide) (by decide)).mono (Nat.le_refl _) less) (fun hc => ?_)).mono (by unfold turnSteps; split <;> decide) fun _ h => h
    have hc : isa.test (.lti A 64) u = false := hc
    rw [t1, e, decide_eq_false_iff_not] at hc; exact absurd h1 hc
  · have c1 : ¬ isa.test (.lti A 64) (u.withSrc l) = true := by show ¬ isa.test (.lti A 64) u = true; rw [t1, e]; decide
    have c2 : ¬ isa.test (.eqi A 64) (u.withSrc l) = false := by show ¬ isa.test (.eqi A 64) u = false; rw [t2, e]; decide
    have one := next (run_first h hs hx) (by decide) (by decide)
    refine (Isa.Always.ite (fun hc => absurd hc c1) (fun _ => .ite (fun _ => .seq (n := 1) (m := turnSteps wide - 11) ?_) (fun hc => absurd hc c2))).mono (by unfold turnSteps; split <;> decide) fun _ h => h
    cases wide
    · exact one.mono (Nat.le_refl _) fun w hw => .nil (less w hw)
    · refine (one.same [0] [] false (by decide)).mono (Nat.le_refl _) fun w ⟨hw, k3⟩ => ?_
      refine (skip_always hn hw ?_).mono (by decide) less
      rw [k3.r ST (by decide)]; exact h.st.trans (by rw [hs])
  · refine (Isa.Always.ite (n := 15) (fun hc => ?_) (fun _ => .ite (n := 14) (fun hc => ?_) (fun _ => (next (run_other hn hcap g hl h1 u ⟨h, e ▸ ha⟩) (by decide) (by decide)).mono (Nat.le_refl _) less))).mono
      (by unfold turnSteps; split <;> decide) fun _ h => h
    · have hc : isa.test (.lti A 64) u = true := hc
      rw [t1, e, decide_eq_true_eq] at hc; omega
    · have hc : isa.test (.eqi A 64) u = true := hc
      rw [t2, e, decide_eq_true_eq] at hc; omega

/-- What is known when the loop ends. -/
theorem parseLoop_always {wide : Bool} (hn : n < 2 ^ 31 - 1) (hcap : cap < 2 ^ 32) {k : Nat} (h : InvC o₀ n cap tb k s) :
    Always (parseLoop wide) s ((turnSteps wide - 1 + 1) * k + 1) (fun u => ∃ k', InvC o₀ n cap tb k' u ∧ isa.test (.lti ST St.accept.enc) u = false) := by
  refine Isa.Always.loop (M := isa) (InvC o₀ n cap tb) ?_ ?_ h
  · rintro k u ⟨src, x, rfl, g, _, hrel, _, hk⟩ ht
    rw [live_test hrel] at ht
    have : 0 < x.fuel := by simp only [Cfg.fuel, ht, ite_true]; split <;> omega
    omega
  · intro k u hinv ht
    refine Isa.Always.mono (n := 7 + (turnSteps wide - 8)) (.assoc (.seq ((lookup_always (by omega) hinv ht).mono (Nat.le_refl _) fun v hv => ?_))) (by unfold turnSteps; split <;> decide) fun _ h => h
    exact dispatch_always (by omega) hcap hv

theorem inRange_blind : Blind (fun u => InRange n cap u.out (u.r K)) := fun _ _ _ h => h

/-- The parser with any program `q` to run once the input is accepted. -/
theorem parse_then_always {wide : Bool} (hn : n < 2 ^ 31 - 1) (hcap : cap < 2 ^ 32) (hs : s.src.length = n) (h : ParsePre o₀ s.src cap s) {q : P} {m : Nat} {Q : State → Prop}
    (accepted : ∀ (t : List Entry) (u : State), t.length ≤ cap → t.length ≤ n → (∀ e ∈ t, EntryIn n e) → u.src.length = n → u.tab = s.tab → u.size = 8 * cap →
      u.r K = .ofNat 32 t.length → u.r CAP = .ofNat 32 cap → TapeAt u.out t → Always q u m Q)
    (stopped : ∀ u : State, Stopped n (u.r K) → Q u) :
    Always (seqs [.block parseInit, parseLoop wide, .ite (.eqi ST St.accept.enc) q <| .ite (.eqi ST St.reject.enc) (.block [.li K 0, .sub K I]) (.block [.li K 0])]) s
      (loopSteps wide n + 9 + m) Q := by
  refine Isa.Always.mono (n := 5 + ((turnSteps wide - 1 + 1) * (2 * n + 2) + 1 + (m + 4))) ?_ (by unfold loopSteps turnSteps; split <;> omega) (fun _ h => h)
  refine .seq ((Always.quiet (Q := InvC o₀ n cap s.tab (2 * n + 2)) (.block ?_) (by decide) (InvC.blind _)).mono (Nat.le_refl _) ?_)
  · refine Isa.block_of_run (by simp [parseInit, Isa.okBlock, ok]) ?_
    refine ⟨s.src, .init s.src, hs, good_init _ cap, hs ▸ tidy_init s.src, ?_, rfl, by simp [Cfg.fuel, Cfg.init, St.live, St.isAfter, hs]⟩
    simp only [Isa.runBlock, parseInit, step, State.set]
    constructor <;> simp +decide [h.tab, h.size, h.n, h.capacity, Cfg.init, TapeAt, h.out]
  intro u hu
  refine .seq ((parseLoop_always hn hcap hu).mono (Nat.le_refl _) ?_)
  rintro v ⟨_, ⟨src, x, rfl, g, d, hrel, htab, _⟩, ht⟩
  rw [live_test hrel] at ht
  have hlen := g.len; have hpos := g.pos
  cases hst : x.st <;> rw [hst] at ht <;> first | (cases ht; done) | skip
  · refine (Isa.Always.ite (fun _ => ?_) (fun hc => ?_) (n := m)).mono (by omega) fun _ h => h
    · exact accepted x.tape v g.fits d.short (d.done hst) (by rw [hrel.input]) htab hrel.size hrel.k hrel.capacity hrel.out
    · rw [st_test (a := x.st) hrel.st, hst] at hc; cases hc
  · refine (Isa.Always.ite (fun hc => ?_) (fun _ => .ite (fun _ => ?_) (fun hc => ?_) (n := 2)) (n := 3)).mono (by omega) fun _ h => h
    · rw [st_test (a := x.st) hrel.st, hst] at hc; cases hc
    · refine (Always.quiet (p := .block [.li K 0, .sub K I]) (Q := fun u => Stopped src.length (u.r K)) (.block ⟨trivial, trivial, ?_⟩) (by decide) (fun _ _ _ h => h)).mono (Nat.le_refl _) stopped
      simp +decide only [Isa.Block, step, State.set, ite_true, ite_false, hrel.i]
      have hp := g.rejected hst
      exact .inr ⟨x.pos - 1, by omega, by rw [toInt_neg hp (by omega)]; omega⟩
    · rw [st_test (a := x.st) hrel.st, hst] at hc; cases hc
  · refine (Isa.Always.ite (fun hc => ?_) (fun _ => .ite (fun hc => ?_) (fun _ => ?_) (n := 1)) (n := 2)).mono (by omega) fun _ h => h
    · rw [st_test (a := x.st) hrel.st, hst] at hc; cases hc
    · rw [st_test (a := x.st) hrel.st, hst] at hc; cases hc
    · exact (Always.quiet (p := .block [.li K 0]) (Q := fun u => Stopped src.length (u.r K)) (.block ⟨trivial, .inl rfl⟩) (by decide) (fun _ _ _ h => h)).mono (Nat.le_refl _) stopped

/-- **The permissive parser, whatever happens to the input.** -/
theorem parse_always {wide : Bool} (hn : n < 2 ^ 31 - 1) (hcap : cap < 2 ^ 32) (hs : s.src.length = n) (h : ParsePre o₀ s.src cap s) :
    Always (parse wide) s (parseSteps wide n) (fun u => InRange n cap u.out (u.r K)) := by
  refine (parse_then_always hn hcap hs h (q := .block []) (m := 0) ?_ (fun u h => .inl h)).mono (by unfold parseSteps; omega) fun _ h => h
  intro t u h1 h2 h3 _ _ _ hk _ ho
  exact .nil (inRange_of_tape (by omega) h1 h2 hk ho h3)

namespace Strict

/-! ### Reading and comparing keys -/

/-- `p` holds position `i` and `e` the limit, in an input of `n` bytes. -/
structure RdN (n : Nat) (p e : Reg) (lim i : Nat) (s : State) : Prop where
  pos : s.r p = .ofNat 32 i
  lim : s.r e = .ofNat 32 lim
  len : s.src.length = n
  tab : s.tab = strictTable

variable {n lim i : Nat} {p v e : Reg} {s : State}

theorem RdN.rd (h : RdN n p e lim i s) {l : List Byte} (_ : l.length = s.src.length) : Rd l p e lim i (s.withSrc l) := ⟨h.pos, h.lim, rfl, h.tab⟩
theorem Rd.rdN {src : List Byte} (h : Rd src p e lim i s) : RdN src.length p e lim i s := ⟨h.pos, h.lim, by rw [h.input], h.tab⟩
theorem rdN_blind : Blind (RdN n p e lim i) := fun _ _ hl h => ⟨h.pos, h.lim, hl.trans h.len, h.tab⟩

theorem RdN.scratch (a : Apart p v e) (h : RdN n p e lim i s) {t : Reg} (ht : t = C ∨ t = T) (x : BitVec 32) : RdN n p e lim i (s.set t x) := by
  have := (h.rd rfl).scratch a ht x
  exact ⟨this.pos, this.lim, h.len, h.tab⟩

theorem own_word (x : BitVec 32) : x = .ofNat 32 x.toNat := by simp

theorem digit_always (a : Apart p v e) (hn : n < 2 ^ 31) (h : RdN n p e lim i s) (hi : i < n) : Always (.block (digit p v)) s 6 (RdN n p e lim (i + 1)) :=
  Always.once (fun l hl => Isa.Runs.block ((block_digit a (by rw [hl, h.len]; exact hn) (h.rd hl) (by rw [hl, h.len]; exact hi) (own_word _)).mono
    fun u ⟨h', _⟩ => (hl.trans h.len) ▸ h'.rdN)) rfl rdN_blind

theorem tail_always (a : Apart p v e) (hn : n < 2 ^ 31) (h : RdN n p e lim i s) (hi : i < n) : Always (.block (tail p v)) s 5 (RdN n p e lim (i + 1)) :=
  Always.once (fun l hl => Isa.Runs.block ((block_tail a (by rw [hl, h.len]; exact hn) (h.rd hl) (by rw [hl, h.len]; exact hi) (own_word _)).mono
    fun u ⟨h', _⟩ => (hl.trans h.len) ▸ h'.rdN)) rfl rdN_blind

theorem byte_always (a : Apart p v e) (hn : n < 2 ^ 31) (h : RdN n p e lim i s) (hi : i < n) :
    Always (.block [ldsrc v p, addi p 1]) s 2 (fun u => RdN n p e lim (i + 1) u ∧ (u.r v).toNat < 256) :=
  Always.once (fun l hl => Isa.Runs.block ((block_byte a (by rw [hl, h.len]; exact hn) (h.rd hl) (by rw [hl, h.len]; exact hi)).mono
    fun u ⟨h', h2⟩ => ⟨(hl.trans h.len) ▸ h'.rdN, by have := (l.getD i 0).isLt; rw [h2, toNat_ofNat (by omega)]; exact this⟩)) rfl
    (fun s l hl ⟨h, h2⟩ => ⟨rdN_blind s l hl h, h2⟩)

/-- `append` for portable programs, with the two halves given. -/
theorem append_always (is js : List Instr) {n m : Nat} {Q : State → Prop} (h : Always (.block is) s n (fun u => Always (.block js) u m Q)) : Always (.block (is ++ js)) s (n + m) Q :=
  Isa.Always.append h

/-- Straight-line code that leaves the input alone. -/
theorem quiet_always (is : List Instr) {Q : State → Prop} (h : Isa.Block (M := isa) ok is s Q) (hq : is.all noInput = true) (hb : Blind Q) {m : Nat} (hm : is.length ≤ m) :
    Always (.block is) s m Q := (Always.quiet (Isa.Runs.block h) hq hb).mono hm fun _ h => h

theorem quad_always (a : Apart p v e) (hn : n < 2 ^ 31) (h : RdN n p e lim i s) (hi : i + 4 ≤ n) : Always (.block (quad p v)) s 25 (RdN n p e lim (i + 4)) := by
  have start : RdN n p e lim i (step (.li v 0) s) := ⟨by simp only [step, State.set, a.pv, ite_false, h.pos], by simp only [step, State.set, a.ev, ite_false, h.lim], h.len, h.tab⟩
  refine append_always [.li v 0] _ (n := 1) (m := 24) (Isa.Always.mono (quiet_always [.li v 0] (Q := RdN n p e lim i) ⟨trivial, start⟩ rfl rdN_blind (Nat.le_refl _)) (Nat.le_refl _) fun u hu => ?_)
  refine append_always (digit p v ++ digit p v ++ digit p v) (digit p v) (n := 18) (m := 6) (append_always (digit p v ++ digit p v) (digit p v) (n := 12) (m := 6) (append_always (digit p v) (digit p v) (n := 6) (m := 6)
    ((digit_always a hn hu (by omega)).mono (Nat.le_refl _) fun u hu => ?_)))
  refine (digit_always a hn hu (by omega)).mono (Nat.le_refl _) fun u hu => ?_
  refine (digit_always a hn hu (by omega)).mono (Nat.le_refl _) fun u hu => ?_
  exact digit_always a hn hu (by omega)

/-- What follows a read: the position has moved on, and not past the limit. -/
def Moved (n : Nat) (p e : Reg) (lim i : Nat) (u : State) : Prop := ∃ j, i < j ∧ j ≤ lim ∧ RdN n p e lim j u
theorem moved_blind : Blind (Moved n p e lim i) := fun s l hl ⟨j, h1, h2, h⟩ => ⟨j, h1, h2, rdN_blind s l hl h⟩

/-- `need` either has the bytes or gives up on the rest. -/
theorem need_always (a : Apart p v e) {t : Reg} (ht : t = C ∨ t = T) (hl : lim < 2 ^ 31) {k m : Nat} {q : P} {i₀ : Nat} (h : RdN n p e lim i s) (h0 : i₀ < i) (hi : i ≤ lim) (hk : k < 2 ^ 31)
    (hq : ∀ u, i + k ≤ lim → RdN n p e lim i u → Always q u m (Moved n p e lim i₀)) : Always (need p e t k q) s (m + 4) (Moved n p e lim i₀) := by
  have tp : t ≠ p := by rcases ht with rfl | rfl; exact Ne.symm a.pC; exact Ne.symm a.pT
  have e1 : step (.sub t p) (step (.mov t e) s) = s.set t (.ofNat 32 (lim - i)) := by
    simp only [step, h.lim, State.set, Ne.symm tp, ite_false, ite_true, h.pos]
    rw [ofNat_sub hi]
    congr 1; funext x; split <;> rfl
  refine Isa.Always.mono (n := 2 + ((m + 1) + 1)) (.seq (Isa.Always.mono (quiet_always [.mov t e, .sub t p] (Q := fun u => RdN n p e lim i u ∧ u.r t = .ofNat 32 (lim - i)) ⟨trivial, trivial, ?_⟩ rfl
    (fun s l hl ⟨h, h'⟩ => ⟨rdN_blind s l hl h, h'⟩) (Nat.le_refl _)) (Nat.le_refl _) ?_)) (by omega) fun _ h => h
  · show RdN n p e lim i (step (.sub t p) (step (.mov t e) s)) ∧ (step (.sub t p) (step (.mov t e) s)).r t = _
    rw [e1]; exact ⟨h.scratch a ht _, set_same _ _ _⟩
  · rintro u ⟨hu, ht'⟩
    refine .ite (fun _ => ?_) (fun hc => ?_)
    · refine quiet_always [.mov p e] (Q := Moved n p e lim i₀) ⟨trivial, lim, by omega, Nat.le_refl _, ?_, ?_, hu.len, hu.tab⟩ rfl moved_blind (by simp)
      · simp only [step, State.set, ite_true, hu.lim]
      · simp only [step, State.set, a.ep, ite_false, hu.lim]
    · rw [test_lti ht' (by omega) (by omega), decide_eq_false_iff_not] at hc
      exact (hq u (by omega) hu).mono (by omega) fun _ h => h

/-- **Reading one character** stays inside the key, whatever is there by now. -/
theorem next_always (a : Apart p v e) (hn : n < 2 ^ 31) (h : RdN n p e lim i s) (hi : i < lim) (hl : lim ≤ n) : Always (next p v e) s 80 (Moved n p e lim i) := by
  refine Isa.Always.mono (n := 2 + 78) (.seq ((byte_always a hn h (by omega)).mono (Nat.le_refl _) ?_)) (Nat.le_refl _) fun _ h => h
  rintro u ⟨u1, u2⟩
  have here : ∀ {w : State} {m : Nat}, RdN n p e lim (i + 1) w → Always (.block []) w m (Moved n p e lim i) := fun h => .nil ⟨i + 1, by omega, by omega, h⟩
  have lowQ : ∀ k, RdN n p e lim (i + 1) (step (.low v k) u) := fun k =>
    ⟨by simp only [step, State.set, a.pv, ite_false, u1.pos], by simp only [step, State.set, a.ev, ite_false, u1.lim], u1.len, u1.tab⟩
  have low : ∀ {w : State} (k : Nat), RdN n p e lim (i + 1) w → Always (.block [.low v k]) w 1 (RdN n p e lim (i + 1)) := fun {w} k h =>
    quiet_always [.low v k] (Q := RdN n p e lim (i + 1)) ⟨trivial, by simp only [step, State.set, a.pv, ite_false, h.pos], by simp only [step, State.set, a.ev, ite_false, h.lim], h.len, h.tab⟩ rfl rdN_blind (Nat.le_refl _)
  refine .ite (fun _ => .ite (fun _ => .ite (fun hc => ?_) (fun _ => here u1) (n := 75)) (fun _ => here u1) (n := 76)) (fun _ => .ite (fun _ => .ite (fun hc => ?_) (fun _ => here u1) (n := 75)) (fun _ => .ite (fun _ => ?_) (fun _ => ?_) (n := 75)) (n := 76)) (n := 77)
  · -- an escape
    rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq] at hc
    refine .seq (n := 2) (m := 73) ((byte_always a hn u1 (by omega)).mono (Nat.le_refl _) ?_)
    rintro w ⟨w1, w2⟩
    have w1 : RdN n p e lim (i + 2) w := w1
    refine .ite (fun _ => ?_) (fun _ => ?_) (n := 72)
    · refine (need_always a (.inr rfl) (by omega) w1 (by omega) (by omega) (by decide) (m := 68) fun x hx xr => ?_).mono (by omega) fun _ h => h
      refine .seq (n := 28) (m := 40) ?_
      refine (append_always (quad p v) [.li C 0xD800, .mov T v, .sub T C] (n := 25) (m := 3) ((quad_always a hn xr (by omega)).mono (Nat.le_refl _) fun y hy => ?_)).mono (Nat.le_refl _) fun y (hy : RdN n p e lim (i + 6) y) => ?_
      · refine quiet_always [.li C 0xD800, .mov T v, .sub T C] (Q := RdN n p e lim (i + 6)) ⟨trivial, trivial, trivial, ?_⟩ rfl rdN_blind (Nat.le_refl _)
        refine ⟨?_, ?_, hy.len, hy.tab⟩ <;> simp only [step, State.set, a.pC, a.pT, a.eC, a.eT, ite_false]
        · exact hy.pos
        · exact hy.lim
      · refine .ite (fun _ => ?_) (fun _ => .nil ⟨i + 6, by omega, by omega, hy⟩) (n := 39)
        refine (need_always a (.inl rfl) (by omega) hy (by omega) (by omega) (by decide) (m := 30) fun z hz zr => ?_).mono (by omega) fun _ h => h
        refine append_always [.addi p 2] _ (n := 1) (m := 29) (Isa.Always.mono (quiet_always [.addi p 2] (Q := RdN n p e lim (i + 8)) ⟨trivial, ?_⟩ rfl rdN_blind (Nat.le_refl _)) (Nat.le_refl _) fun z zr => ?_)
        · refine ⟨?_, ?_, zr.len, zr.tab⟩
          · simp only [step, State.set, ite_true, zr.pos, ← BitVec.ofNat_add]
          · simp only [step, State.set, a.ep, ite_false, zr.lim]
        refine append_always (quad p v) [.shl T 10, .add v T, .li C 0x2400, .add v C] (n := 25) (m := 4) ((quad_always a hn zr (by omega)).mono (Nat.le_refl _) fun y hy => ?_)
        refine quiet_always [.shl T 10, .add v T, .li C 0x2400, .add v C] (Q := Moved n p e lim i) ⟨trivial, trivial, trivial, trivial, i + 12, by omega, by omega, ?_⟩ rfl moved_blind (Nat.le_refl _)
        refine ⟨?_, ?_, hy.len, hy.tab⟩ <;> simp only [step, State.set, a.pC, a.pT, a.pv, a.eC, a.eT, a.ev, ite_false]
        · exact hy.pos
        · exact hy.lim
    · refine quiet_always [.addi v escapes, .ldtab v v] (Q := Moved n p e lim i) ⟨trivial, ?_, i + 2, by omega, by omega, ?_⟩ rfl moved_blind (by simp)
      · have := toNat_ofNat (show (w.r v).toNat + 3136 < 2 ^ 32 by omega)
        show ((w.set v (w.r v + .ofNat 32 3136)).r v).toNat < w.tab.length
        rw [set_same, own_word (w.r v), ← BitVec.ofNat_add, this, w1.tab, strictTable_length]; omega
      · refine ⟨?_, ?_, w1.len, w1.tab⟩ <;> simp only [step, State.set, a.pv, a.ev, ite_false]
        · exact w1.pos
        · exact w1.lim
  · rw [test_lt u1.pos u1.lim (by omega) (by omega), decide_eq_true_eq] at hc
    refine (append_always [.low v 5] (tail p v) (n := 1) (m := 5) ((low 5 u1).mono (Nat.le_refl _) fun w hw => (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun x hx => ?_)).mono (by omega) fun _ h => h
    exact ⟨i + 2, by omega, by omega, hx⟩
  · refine (need_always a (.inr rfl) (by omega) u1 (by omega) (by omega) (by decide) (m := 11) fun x hx xr => ?_).mono (by omega) fun _ h => h
    refine append_always (.low v 4 :: tail p v) (tail p v) (n := 6) (m := 5) (append_always [.low v 4] (tail p v) (n := 1) (m := 5) ((low 4 xr).mono (Nat.le_refl _) fun w hw => ?_))
    refine (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun w hw => (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun x hx => ?_
    exact ⟨i + 3, by omega, by omega, hx⟩
  · refine (need_always a (.inr rfl) (by omega) u1 (by omega) (by omega) (by decide) (m := 16) fun x hx xr => ?_).mono (by omega) fun _ h => h
    refine append_always (.low v 3 :: tail p v ++ tail p v) (tail p v) (n := 11) (m := 5) (append_always (.low v 3 :: tail p v) (tail p v) (n := 6) (m := 5) (append_always [.low v 3] (tail p v) (n := 1) (m := 5) ((low 3 xr).mono (Nat.le_refl _) fun w hw => ?_)))
    refine (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun w hw => (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun w hw => (tail_always a hn hw (by omega)).mono (Nat.le_refl _) fun x hx => ?_
    exact ⟨i + 4, by omega, by omega, hx⟩

end Strict

end Core
end VJson
