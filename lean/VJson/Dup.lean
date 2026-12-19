import VJson.Keys
import VJson.Unescape
import VJson.Utf8

/-! The mathematics behind the duplicate check: text as code points, an order
    on keys, bottom-up merging, and what equal neighbours in sorted order say. -/

namespace VJson

/-! ## Text as code points -/

/-- One character of a string as it is written, and its code point. -/
inductive Chunk : List Byte → Nat → Prop
  | plain {c} : IsScalar c → 0x20 ≤ c → c ≠ 0x22 → c ≠ 0x5C → Chunk (utf8 c) c
  | escape {e v} : simpleEscape e = some v → Chunk [ch '\\', e] v.toNat
  | unicode {a b c d n} : hex4 a b c d = some n → IsScalar n → Chunk [ch '\\', ch 'u', a, b, c, d] n
  | pair {a b c d a' b' c' d' hi lo} : hex4 a b c d = some hi → 0xD800 ≤ hi → hi < 0xDC00 →
      hex4 a' b' c' d' = some lo → 0xDC00 ≤ lo → lo < 0xE000 →
      Chunk [ch '\\', ch 'u', a, b, c, d, ch '\\', ch 'u', a', b', c', d'] (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))

inductive Pts : List Byte → List Nat → Prop
  | nil : Pts [] []
  | cons {w c s cs} : Chunk w c → Pts s cs → Pts (w ++ s) (c :: cs)

theorem escape_ascii : ∀ e, (match simpleEscape e with | some v => decide (v.toNat < 0x80) | none => true) = true := by decide

theorem escape_lt {e v : Byte} (h : simpleEscape e = some v) : v.toNat < 0x80 := by
  have := escape_ascii e; rw [h] at this; simpa using this

theorem Chunk.scalar {w c} (h : Chunk w c) : IsScalar c := by
  cases h with
  | plain h _ _ _ => exact h
  | escape h => have := escape_lt h; unfold IsScalar; omega
  | unicode _ h => exact h
  | pair _ _ _ _ _ _ => unfold IsScalar; omega

theorem Chunk.pos {w c} (h : Chunk w c) : 0 < w.length := by
  cases h with
  | plain _ _ _ _ => unfold utf8; repeat' split
                     all_goals simp
  | _ => simp

theorem utf8_ascii {v : Byte} (h : v.toNat < 0x80) : utf8 v.toNat = [v] := by
  unfold utf8; rw [ite_eq_left h]; simp

theorem chars_pts {s d : List Byte} (h : Chars s d) : ∃ cs, Pts s cs ∧ d = cs.flatMap utf8 ∧ ∀ c ∈ cs, IsScalar c := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | plain h1 h2 h3 h4 _ ih =>
    obtain ⟨cs, a, b, c⟩ := ih
    exact ⟨_ :: cs, .cons (.plain h1 h2 h3 h4) a, by rw [b]; rfl, by simpa using ⟨h1, c⟩⟩
  | @escape e v s d h _ ih =>
    obtain ⟨cs, a, b, c⟩ := ih
    have hv := escape_lt h
    refine ⟨v.toNat :: cs, .cons (.escape h) a, ?_, by simpa using ⟨(Chunk.escape h).scalar, c⟩⟩
    rw [List.flatMap_cons, utf8_ascii hv, b]; rfl
  | unicode h hs _ ih =>
    obtain ⟨cs, a, b, c⟩ := ih
    exact ⟨_ :: cs, .cons (.unicode h hs) a, by rw [b]; rfl, by simpa using ⟨hs, c⟩⟩
  | pair h h1 h2 h' h3 h4 _ ih =>
    obtain ⟨cs, a, b, c⟩ := ih
    have k := Chunk.pair h h1 h2 h' h3 h4
    exact ⟨_ :: cs, .cons k a, by rw [b]; rfl, by simpa using ⟨k.scalar, c⟩⟩

theorem byte_mod {n m : Nat} (h : BitVec.ofNat 8 n = BitVec.ofNat 8 m) : n % 256 = m % 256 := by
  have := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat] using this

/-- UTF-8 can be read back one character at a time. -/
theorem utf8_head {c c' : Nat} {a b : List Byte} (hc : IsScalar c) (hc' : IsScalar c') (h : utf8 c ++ a = utf8 c' ++ b) :
    c = c' ∧ a = b := by
  unfold IsScalar at hc hc'
  unfold utf8 at h
  repeat' split at h
  all_goals
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals first
    | (obtain ⟨h1, rfl⟩ := h; have := byte_mod h1; exact ⟨by omega, rfl⟩)
    | (obtain ⟨h1, h2, rfl⟩ := h; have := byte_mod h1; have := byte_mod h2; exact ⟨by omega, rfl⟩)
    | (obtain ⟨h1, h2, h3, rfl⟩ := h; have := byte_mod h1; have := byte_mod h2; have := byte_mod h3; exact ⟨by omega, rfl⟩)
    | (obtain ⟨h1, h2, h3, h4, rfl⟩ := h; have := byte_mod h1; have := byte_mod h2; have := byte_mod h3; have := byte_mod h4
       exact ⟨by omega, rfl⟩)
    | (exfalso; have := byte_mod h.1; omega)

theorem utf8_inj {cs cs' : List Nat} (h : ∀ c ∈ cs, IsScalar c) (h' : ∀ c ∈ cs', IsScalar c) (e : cs.flatMap utf8 = cs'.flatMap utf8) :
    cs = cs' := by
  have ne : ∀ c, utf8 c ≠ [] := by intro c; unfold utf8; repeat' split
                                   all_goals simp
  induction cs generalizing cs' with
  | nil =>
    cases cs' with
    | nil => rfl
    | cons c cs' =>
      simp only [List.flatMap_nil, List.flatMap_cons] at e
      exact absurd (List.append_eq_nil_iff.mp e.symm).1 (ne c)
  | cons c cs ih =>
    cases cs' with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at e
      exact absurd (List.append_eq_nil_iff.mp e).1 (ne c)
    | cons c' cs' =>
      simp only [List.flatMap_cons] at e
      obtain ⟨rfl, e'⟩ := utf8_head (h c (by simp)) (h' c' (by simp)) e
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => h' x (List.mem_cons_of_mem _ hx)) e']

theorem Pts.chars {s cs} (h : Pts s cs) : Chars s (cs.flatMap utf8) ∧ ∀ c ∈ cs, IsScalar c := by
  induction h with
  | nil => exact ⟨.nil, by simp⟩
  | @cons w c s cs hw _ ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨?_, by simpa using ⟨hw.scalar, b⟩⟩
    rw [List.flatMap_cons]
    cases hw with
    | plain h1 h2 h3 h4 => exact .plain h1 h2 h3 h4 a
    | escape h => rw [utf8_ascii (escape_lt h)]; exact .escape h a
    | unicode h hs => exact .unicode h hs a
    | pair h h1 h2 h' h3 h4 => exact .pair h h1 h2 h' h3 h4 a

theorem Pts.unique {s cs cs'} (h : Pts s cs) (h' : Pts s cs') : cs = cs' := by
  obtain ⟨a, b⟩ := h.chars; obtain ⟨a', b'⟩ := h'.chars
  exact utf8_inj b b' (by rw [← unesc_chars a, unesc_chars a'])

/-- The length of a key between its quotes. -/
def Entry.len (e : Entry) : Nat := e.stop - e.start - 2

/-- The code points a key stands for. -/
noncomputable def pts (src : List Byte) (e : Entry) : List Nat :=
  open Classical in if h : ∃ cs, Pts (slice src (e.start + 1) (e.stop - 1)) cs then h.choose else []

/-- An entry that is a string, as far as the check needs to know. -/
def KeyOK (src : List Byte) (e : Entry) : Prop :=
  e.start + 2 ≤ e.stop ∧ e.stop ≤ src.length ∧ 0 < e.start ∧ ∃ cs, Pts (slice src (e.start + 1) (e.stop - 1)) cs

theorem pts_spec {src e} (h : KeyOK src e) : Pts (slice src (e.start + 1) (e.stop - 1)) (pts src e) := by
  unfold pts; rw [dite_eq_left h.2.2.2]; exact h.2.2.2.choose_spec

theorem sameText_iff {src a b} (ha : KeyOK src a) (hb : KeyOK src b) : SameText src a b ↔ pts src a = pts src b := by
  obtain ⟨a1, a2⟩ := (pts_spec ha).chars
  obtain ⟨b1, b2⟩ := (pts_spec hb).chars
  constructor
  · rintro ⟨d, h1, h2⟩
    exact utf8_inj a2 b2 (by rw [← unesc_chars a1, unesc_chars h1, ← unesc_chars b1, unesc_chars h2])
  · intro e; exact ⟨_, a1, by rw [e]; exact b1⟩

/-! ## An order on keys -/

def lexLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => decide (a < b) || (a == b && lexLt as bs)

theorem lexLt_irrefl (a : List Nat) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [lexLt, ih]

theorem lexLt_trans {a b c : List Nat} (h : lexLt a b = true) (h' : lexLt b c = true) : lexLt a c = true := by
  induction a generalizing b c with
  | nil => cases b with
    | nil => cases h
    | cons y b => cases c with
      | nil => cases h'
      | cons z c => rfl
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b => cases c with
      | nil => cases h'
      | cons z c =>
        simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
        rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
        · left; omega
        · exact .inl h
        · exact .inl h'
        · exact .inr ⟨rfl, ih h h'⟩

theorem lexLt_total (a b : List Nat) : lexLt a b = true ∨ a = b ∨ lexLt b a = true := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact .inr (.inl rfl)
    | cons y b => exact .inl rfl
  | cons x a ih => cases b with
    | nil => exact .inr (.inr rfl)
    | cons y b =>
      simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq]
      rcases Nat.lt_trichotomy x y with h | rfl | h
      · exact .inl (.inl h)
      · rcases ih b with h | rfl | h
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inl h))

/-- By text, then by position. -/
noncomputable def keyLe (src : List Byte) (a b : Entry) : Bool :=
  lexLt (pts src a) (pts src b) || (pts src a == pts src b && decide (a.start ≤ b.start))

theorem keyLe_iff {src a b} : keyLe src a b = true ↔ lexLt (pts src a) (pts src b) = true ∨ pts src a = pts src b ∧ a.start ≤ b.start := by
  simp [keyLe]

theorem keyLe_trans (src : List Byte) (a b c : Entry) (h : keyLe src a b = true) (h' : keyLe src b c = true) : keyLe src a c = true := by
  rw [keyLe_iff] at *
  rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
  · exact .inl (lexLt_trans h h')
  · exact .inl (e' ▸ h)
  · exact .inl (e ▸ h')
  · exact .inr ⟨e.trans e', by omega⟩

theorem keyLe_total (src : List Byte) (a b : Entry) : (keyLe src a b || keyLe src b a) = true := by
  rw [Bool.or_eq_true, keyLe_iff, keyLe_iff]
  rcases lexLt_total (pts src a) (pts src b) with h | h | h
  · exact .inl (.inl h)
  · rcases Nat.le_total a.start b.start with h' | h'
    · exact .inl (.inr ⟨h, h'⟩)
    · exact .inr (.inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

/-! ## Bottom-up merging -/

section
variable {α : Type} (le : α → α → Bool)

/-- Merge neighbouring runs of length `w`. -/
noncomputable def pass (w : Nat) (l : List α) : List α :=
  if _h : w = 0 ∨ l = [] then l
  else (l.take w).merge ((l.drop w).take w) le ++ pass w (l.drop (2 * w))
termination_by l.length
decreasing_by
  have : 0 < l.length := List.length_pos_iff.mpr (fun e => _h (.inr e))
  rw [List.length_drop]; omega

theorem pass_nil (w : Nat) : pass le w [] = [] := by rw [pass]; simp

theorem pass_eq {w : Nat} (hw : 0 < w) (l : List α) :
    pass le w l = (l.take w).merge ((l.drop w).take w) le ++ pass le w (l.drop (2 * w)) := by
  by_cases h : l = []
  · subst h; simp [pass_nil]
  · rw [pass, dite_eq_right (by rintro (e | e); omega; exact h e)]

theorem pass_perm {w : Nat} (hw : 0 < w) (l : List α) : (pass le w l).Perm l := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases h : l = []
    · subst h; rw [pass_nil]
    · rw [pass_eq le hw]
      have hl := List.length_pos_iff.mpr h
      have r := ih (l.drop (2 * w)).length (by rw [List.length_drop]; omega) (l.drop (2 * w)) rfl
      refine ((List.merge_perm_append le).append r).trans ?_
      have e : l.take w ++ (l.drop w).take w ++ l.drop (2 * w) = l := by
        rw [show 2 * w = w + w by omega, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
      rw [e]

/-- A list of sorted runs, all but the last exactly `w` long. -/
inductive Sorted (w : Nat) : List α → Prop
  | last {r} : r.Pairwise (fun a b => le a b = true) → r.length ≤ w → Sorted w r
  | cons {r l} : r.Pairwise (fun a b => le a b = true) → r.length = w → Sorted w l → Sorted w (r ++ l)

theorem sorted_one (l : List α) : Sorted le 1 l := by
  induction l with
  | nil => exact .last .nil (by simp)
  | cons a l ih => exact .cons (r := [a]) (by simp) rfl ih

theorem sorted_all {w : Nat} {l : List α} (h : Sorted le w l) (hw : l.length ≤ w) : l.Pairwise (fun a b => le a b = true) := by
  cases h with
  | last h _ => exact h
  | @cons r l h hr _ =>
    have : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_append] at hw; omega)
    subst this; simpa using h

variable (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) (total : ∀ a b, (le a b || le b a) = true)
include trans total

theorem pass_sorted {w : Nat} (hw : 0 < w) {l : List α} (h : Sorted le w l) : Sorted le (2 * w) (pass le w l) := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    have two : ∀ {r r' : List α}, r.Pairwise (fun a b => le a b = true) → r'.Pairwise (fun a b => le a b = true) →
        (r.merge r' le).Pairwise (fun a b => le a b = true) := fun h h' => List.pairwise_merge trans total _ _ h h'
    rw [pass_eq le hw]
    cases h with
    | last h1 h2 =>
      rw [List.take_of_length_le h2, List.drop_of_length_le h2, List.drop_of_length_le (by omega)]
      simp only [List.take_nil, List.merge_right, pass_nil, List.append_nil]
      exact .last h1 (by omega)
    | @cons r l h1 h2 h3 =>
      have e1 : (r ++ l).take w = r := by rw [← h2]; exact List.take_left
      have e2 : (r ++ l).drop w = l := by rw [← h2]; exact List.drop_left
      have e3 : (r ++ l).drop (2 * w) = l.drop w := by rw [show 2 * w = w + w by omega, ← List.drop_drop, e2]
      rw [e1, e2, e3]
      cases h3 with
      | last h4 h5 =>
        rw [List.take_of_length_le h5, List.drop_of_length_le h5, pass_nil, List.append_nil]
        exact .last (two h1 h4) (by rw [List.length_merge]; omega)
      | @cons r' l' h4 h5 h6 =>
        have e1 : (r' ++ l').take w = r' := by rw [← h5]; exact List.take_left
        have e2 : (r' ++ l').drop w = l' := by rw [← h5]; exact List.drop_left
        rw [e1, e2]
        refine .cons (two h1 h4) (by rw [List.length_merge]; omega) (ih _ ?_ h6 rfl)
        rw [← hn]; simp; omega
end

/-! ## Equal neighbours -/

/-- The least start of an entry that equals its predecessor, or `best` if that is less. 0 stands for none. -/
noncomputable def leastRepeat (src : List Byte) : Nat → Entry → List Entry → Nat
  | best, _, [] => best
  | best, a, b :: l =>
    open Classical in leastRepeat src (if pts src a = pts src b ∧ (best = 0 ∨ b.start < best) then b.start else best) b l

/-- `r` is the least number in `S`, or 0 if there is none. -/
def Least (S : Nat → Prop) (r : Nat) : Prop := r = 0 ∧ (∀ n, ¬ S n) ∨ r ≠ 0 ∧ S r ∧ ∀ n, S n → r ≤ n

theorem Least.congr {S S' : Nat → Prop} {r : Nat} (h : Least S r) (e : ∀ n, S n ↔ S' n) : Least S' r := by
  have : S = S' := funext fun n => propext (e n)
  rwa [← this]

/-- In sorted order every repeated key is right after one it repeats, so looking at neighbours finds the first. -/
theorem leastRepeat_least {src : List Byte} {l : List Entry} {a : Entry} {best : Nat} {S : Nat → Prop}
    (hs : (a :: l).Pairwise (fun a b => keyLe src a b = true)) (hd : (a :: l).Pairwise (fun a b => a.start ≠ b.start))
    (hp : ∀ e ∈ l, 0 < e.start) (hb : Least S best) :
    Least (fun n => S n ∨ ∃ x ∈ a :: l, ∃ y ∈ l, pts src x = pts src y ∧ x.start < y.start ∧ n = y.start) (leastRepeat src best a l) := by
  induction l generalizing a best S with
  | nil => exact hb.congr fun n => by simp
  | cons b l ih =>
    have hs' := (List.pairwise_cons.mp hs)
    have hd' := (List.pairwise_cons.mp hd)
    have hb0 := hp b (by simp)
    have hab := keyLe_iff.mp (hs'.1 b (by simp))
    have step : Least (fun n => S n ∨ pts src a = pts src b ∧ n = b.start)
        (open Classical in if pts src a = pts src b ∧ (best = 0 ∨ b.start < best) then b.start else best) := by
      rcases hb with ⟨rfl, hb⟩ | ⟨h0, h1, h2⟩
      · by_cases e : pts src a = pts src b
        · rw [ite_eq_left ⟨e, .inl rfl⟩]
          exact .inr ⟨by omega, .inr ⟨e, rfl⟩, fun n hn => hn.elim (fun h => absurd h (hb n)) (fun h => by omega)⟩
        · rw [ite_eq_right (fun h => e h.1)]
          exact .inl ⟨rfl, fun n hn => hn.elim (hb n) (fun h => e h.1)⟩
      · by_cases e : pts src a = pts src b
        · by_cases hlt : b.start < best
          · rw [ite_eq_left ⟨e, .inr hlt⟩]
            exact .inr ⟨by omega, .inr ⟨e, rfl⟩, fun n hn => hn.elim (fun h => by have := h2 n h; omega) (fun h => by omega)⟩
          · rw [ite_eq_right (fun h => h.2.elim h0 hlt)]
            exact .inr ⟨h0, .inl h1, fun n hn => hn.elim (h2 n) (fun h => by omega)⟩
        · rw [ite_eq_right (fun h => e h.1)]
          exact .inr ⟨h0, .inl h1, fun n hn => hn.elim (h2 n) (fun h => (e h.1).elim)⟩
    refine (ih hs'.2 hd'.2 (fun e he => hp e (List.mem_cons_of_mem _ he)) step).congr fun n => ?_
    have hbs := (List.pairwise_cons.mp hs'.2).1
    have hbd := (List.pairwise_cons.mp hd'.2).1
    constructor
    · rintro ((h | ⟨e, rfl⟩) | ⟨x, hx, y, hy, h⟩)
      · exact .inl h
      · refine .inr ⟨a, by simp, b, by simp, e, ?_, rfl⟩
        have := hd'.1 b (by simp)
        rcases hab with h | ⟨_, h⟩
        · rw [e, lexLt_irrefl] at h; cases h
        · omega
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, h⟩
    · rintro (h | ⟨x, hx, y, hy, e, hlt, rfl⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hy with rfl | hy
        · -- `y` is the second element, so only the first can come before it
          rcases List.mem_cons.mp hx with rfl | hx
          · exact .inl (.inr ⟨e, rfl⟩)
          · rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · rcases keyLe_iff.mp (hbs x hx) with h | ⟨_, h⟩
              · rw [e, lexLt_irrefl] at h; cases h
              · omega
        · right
          rcases List.mem_cons.mp hx with rfl | hx
          · -- everything between two equal keys equals them
            refine ⟨b, by simp, y, hy, ?_, ?_, rfl⟩
            · rcases hab with h | ⟨h, _⟩
              · rcases keyLe_iff.mp (hbs y hy) with h' | ⟨h', _⟩
                · have := lexLt_trans h h'; rw [e, lexLt_irrefl] at this; cases this
                · exact h'
              · exact h.symm.trans e
            · have hby := hbd y hy
              rcases keyLe_iff.mp (hbs y hy) with h' | ⟨_, h'⟩
              · rcases hab with h | ⟨h, _⟩
                · have := lexLt_trans h h'; rw [e, lexLt_irrefl] at this; cases this
                · rw [← h, e, lexLt_irrefl] at h'; cases h'
              · omega
          · exact ⟨x, hx, y, hy, e, hlt, rfl⟩

end VJson
