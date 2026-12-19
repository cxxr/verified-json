import VJson.X86.Code
import VJson.Refine

/-! The x86-64 routines meet the contract. -/

namespace VJson.X86

/-- r13, r14, r15 and rsp are never written. -/
def Untouched (r : Reg) : Prop := r = 4 ∨ r = 13 ∨ r = 14 ∨ r = 15
instance : DecidablePred Untouched := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The registers and memory represent a portable state. `t₀` is the state at entry. -/
structure Rel (L : Layout 64) (t₀ : State) (s : Core.State) (t : State) : Prop where
  reg : ∀ q, t.r (loc q) = (s.r q).setWidth 64
  out : t.r 7 = L.out.base
  src : t.r 6 = L.src.base
  tab : t.r 12 = L.tab.base
  mem : MemRel L t₀.mem s.src s.tab s.size s.out t.mem
  vars : ∀ i, (t.q (vloc i)).low32 = s.v i
  keep : ∀ r, Untouched r → t.r r = t₀.r r
  saved : (t.q 0).low64 = t₀.r 3 ∧ (t.q 1).low64 = t₀.r 5 ∧ (t.q 2).low64 = t₀.r 12

variable {L : Layout 64} {t₀ t : State} {s : Core.State}

theorem loc_inj : ∀ {a b : Core.Reg}, loc a = loc b → a = b := by decide
theorem loc_ne (d : Core.Reg) : loc d ≠ 7 ∧ loc d ≠ 6 ∧ loc d ≠ 12 ∧ ¬ Untouched (loc d) := by
  revert d; decide

theorem narrow_zext (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega

theorem Rel.e (h : Rel L t₀ s t) (q : Core.Reg) : t.e (loc q) = s.r q := by
  rw [State.e, h.reg q, narrow_zext]

/-- Writing a portable register. -/
theorem Rel.set (h : Rel L t₀ s t) (d : Core.Reg) (v : BitVec 32) : Rel L t₀ (s.set d v) (t.set32 (loc d) v) := by
  obtain ⟨h0, h1, h2, h3⟩ := loc_ne d
  refine ⟨fun q => ?_, ?_, ?_, ?_, h.mem, h.vars, fun r hr => ?_, h.saved⟩
  · simp only [Core.State.set, State.set32, State.set]
    by_cases e : q = d
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun e' => e (loc_inj e')]; exact h.reg q
  · simp only [State.set32, State.set, Ne.symm h0, ite_false]; exact h.out
  · simp only [State.set32, State.set, Ne.symm h1, ite_false]; exact h.src
  · simp only [State.set32, State.set, Ne.symm h2, ite_false]; exact h.tab
  · have : r ≠ loc d := by rintro rfl; exact h3 hr
    simp only [State.set32, State.set, this, ite_false]; exact h.keep r hr

theorem set32_e (t : State) (d n : Reg) (v : BitVec 32) : (t.set32 d v).e n = if n = d then v else t.e n := by
  simp only [State.e, State.set32, State.set]; split
  · exact narrow_zext v
  · rfl

/-- xmm11 and up are scratch. -/
theorem Rel.vector (h : Rel L t₀ s t) {v : Fin 16} (hv : 11 ≤ v.val) (x : Vec) : Rel L t₀ s (t.setQ v x) := by
  have ne : ∀ u : Fin 16, u.val < 11 → (t.setQ v x).q u = t.q u := fun u hu => by
    have : u ≠ v := by rintro rfl; omega
    simp only [State.setQ, this, ite_false]
  refine ⟨h.reg, h.out, h.src, h.tab, h.mem, fun i => ?_, h.keep, ?_⟩
  · rw [ne _ (by have := i.isLt; simp only [vloc]; omega)]; exact h.vars i
  · rw [ne 0 (by decide), ne 1 (by decide), ne 2 (by decide)]; exact h.saved

/-- Copies of one byte in all lanes. -/
theorem splat_step (t : State) (d : Reg) (x : Fin 16) (b : Byte) {c : Nat} (hc : ∀ j : Fin 16, Vec.ofNat (BitVec.ofNat 32 c).toNat (.ofNat 16 (j.val % 4)) = b) :
    step (.splat x x) (step (.park x d) (step (.movi d c) t)) = (t.set32 d (.ofNat 32 c)).setQ x fun _ => b := by
  simp only [step, set32_e, State.setQ, ite_true, hc]
  congr 1
  funext y; split <;> rfl

theorem marks_eq : ∀ b : Byte, (~~~(if (0x5C : Byte) == b then 0xFF else 0) &&& (~~~(if (0x22 : Byte) == b then 0xFF else 0) &&& (if (0x1F : Byte).slt b then 0xFF else 0)) : Byte) = if plainByte b then 0xFF else 0 := by decide

theorem marks_block (h : Rel L t₀ s t) (d : Core.Reg) {b : Nat → Byte} (hb : ∀ j : Fin 16, t.q 11 j = b j.val) :
    Isa.Block (M := isa) (ok L) (marks (loc d)) t (fun u => (∃ v, Rel L t₀ (s.set d v) u) ∧ ∀ j : Fin 16, u.q 13 j = if plainByte (b j.val) then 0xFF else 0) := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  show (fun u => (∃ v, Rel L t₀ (s.set d v) u) ∧ ∀ j : Fin 16, u.q 13 j = if plainByte (b j.val) then 0xFF else 0) (step (.pandn 13 12) (step (.pcmpeqb 13 11) (step (.splat 13 13) (step (.park 13 (loc d)) (step (.movi (loc d) 0x5C5C5C5C)
    (step (.pandn 12 13) (step (.pcmpeqb 12 11) (step (.splat 12 12) (step (.park 12 (loc d)) (step (.movi (loc d) 0x22222222)
    (step (.pcmpgtb 13 12) (step (.movdqa 13 11) (step (.splat 12 12) (step (.park 12 (loc d)) (step (.movi (loc d) 0x1F1F1F1F) t)))))))))))))))
  rw [splat_step (c := 0x1F1F1F1F) _ _ 12 0x1F (by decide), splat_step (c := 0x22222222) _ _ 12 0x22 (by decide), splat_step (c := 0x5C5C5C5C) _ _ 13 0x5C (by decide)]
  refine ⟨⟨.ofNat 32 0x5C5C5C5C, ?_⟩, fun j => ?_⟩
  · rw [show s.set d (.ofNat 32 0x5C5C5C5C) = ((s.set d (.ofNat 32 0x1F1F1F1F)).set d (.ofNat 32 0x22222222)).set d (.ofNat 32 0x5C5C5C5C) by rw [Core.set_set, Core.set_set]]
    exact ((((((((((((h.set d _).vector (v := 12) (by decide) _).vector (v := 13) (by decide) _).vector (v := 13) (by decide) _).set d _).vector (v := 12) (by decide) _).vector (v := 12) (by decide) _).vector
      (v := 12) (by decide) _).set d _).vector (v := 13) (by decide) _).vector (v := 13) (by decide) _).vector (v := 13) (by decide) _)
  · rw [← marks_eq, ← hb j]; rfl

theorem count_block (h : Rel L t₀ s t) (d : Core.Reg) {b : Nat → Byte} (hb : ∀ j : Fin 16, t.q 11 j = b j.val) :
    Isa.Block (M := isa) (ok L) (count (loc d)) t (Rel L t₀ (s.set d (.ofNat 32 (run (fun k => plainByte (b k)) 16)))) := by
  refine Isa.Block.append ((marks_block h d hb).mono ?_)
  rintro u ⟨⟨v, hu⟩, hm⟩
  obtain ⟨h1, h2⟩ := lowestBit_mask (p := fun k => plainByte (b k)) hm
  have e : (step (.addi (loc d) 1) (step (.pmovmskb (loc d) 13) u)).e (loc d) = .ofNat 32 ((u.q 13).topBits 16) + .ofNat 32 1 := by
    simp only [step, set32_e, ite_true]
  refine ⟨trivial, trivial, by show State.e _ _ ≠ 0; rw [e]; exact h1, ?_⟩
  have := ((hu.set d (.ofNat 32 ((u.q 13).topBits 16))).set d (.ofNat 32 ((u.q 13).topBits 16) + .ofNat 32 1)).set d (.ofNat 32 (run (fun k => plainByte (b k)) 16))
  rw [Core.set_set, Core.set_set, Core.set_set] at this
  show Rel L t₀ _ (State.set32 (step (.addi (loc d) 1) (step (.pmovmskb (loc d) 13) u)) (loc d) (.ofNat 32 (lowestBit ((step (.addi (loc d) 1) (step (.pmovmskb (loc d) 13) u)).e (loc d)))))
  rw [e, h2]
  simp only [step, set32_e, ite_true]
  exact this

theorem sound (L : Layout 64) (t₀ : State) :
    lower.Sound Core.ok (ok L) (Rel L t₀) (Core.readable L) (fun _ => true) 1 Core.cost := by
  refine ⟨fun i s t hread hi h => ?_, fun c s t _ h => ?_, fun i => by cases i <;> simp [lower, count, marks, Core.cost], fun c => by cases c <;> simp [lower]⟩
  · cases i with
    | li d imm => exact ⟨trivial, h.set d _⟩
    | mov d a => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | addi d imm => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | subi d imm => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | add d a => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | sub d a => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | shl d k => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | shr d k => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | low d k => exact ⟨trivial, by simp only [step, h.e]; exact h.set d _⟩
    | ldsrc d i =>
      obtain ⟨e, hr⟩ := h.mem.load_src hi
      simp only [lower, Isa.Block, ok, step, h.src, h.reg, zext_eq, e]
      exact ⟨hr, h.set d _⟩
    | ldtab d i =>
      obtain ⟨e, hr⟩ := h.mem.load_tab hi
      simp only [lower, Isa.Block, ok, step, h.tab, h.reg, zext_eq, e]
      exact ⟨hr, h.set d _⟩
    | ldw d k f =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.load_out (by simpa [Core.readable, Core.noReadBack] using hread) (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega)
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, index_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨hr, ?_⟩
      show Rel L t₀ (s.set d _) (State.set32 _ _ (t.mem.load32 _))
      rw [e]; exact h.set d _
    | stw k f v =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.store32_out (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega) (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, h.e, index_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨hr, h.reg, h.out, h.src, h.tab, e, h.vars, h.keep, h.saved⟩
    | stb j off v =>
      obtain ⟨e, hr⟩ := h.mem.store8_out (i := (s.r j).toNat + off.val) hi (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.reg, h.e, zext_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ⟨hr, fun q => by rw [← zext_eq]; exact h.reg q, h.out, h.src, h.tab, by rw [← zext_eq]; exact e, h.vars, h.keep, h.saved⟩
    | ldv d i => exact ⟨trivial, by simp only [step, h.vars]; exact h.set d _⟩
    | stv i a =>
      have ne : ∀ k : Fin 16, k.val < 3 → k ≠ vloc i := by rintro k hk rfl; simp only [vloc] at hk; omega
      refine ⟨trivial, ⟨h.reg, h.out, h.src, h.tab, h.mem, fun j => ?_, h.keep, ?_⟩⟩
      · simp only [step, h.e, State.setQ]
        by_cases e : j = i
        · subst e; simp only [ite_true, low32_ofNat, Core.step, Core.State.setV]
        · have : vloc j ≠ vloc i := fun h => e (Fin.ext (by simpa [vloc] using h))
          simp only [this, ite_false, Core.step, Core.State.setV, e]; exact h.vars j
      · simp only [step, State.setQ, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ite_false]; exact h.saved
    | plain d i =>
      obtain ⟨e, hr⟩ := h.mem.load_vector hi
      have ea : t.r 6 + t.r (loc i) = L.src.base + .ofNat 64 (s.r i).toNat := by rw [h.src, h.reg, zext_eq]
      refine ⟨by simp only [ok, ea]; exact hr, ?_⟩
      exact count_block (h.vector (v := 11) (by decide) _) d (b := fun k => s.src.getD ((s.r i).toNat + k) 0) fun j => by
        show t.mem (t.r 6 + t.r (loc i) + .ofNat 64 j.val) = _
        rw [ea]; exact e j.val j.isLt
    | tick => exact h
  · cases c <;> exact ⟨h, by simp only [lower, test, Core.test, h.e]⟩

/-- What a caller sets up. The table is part of the routine. The return
    address is at the top of the stack, which the output may not overlap. -/
structure Call (L : Layout 64) (src tab : List Byte) (t : State) : Prop where
  layout : L.Valid
  /-- nothing on the stack may be written -/
  no_frame : L.frame.size = 0
  arg_out : t.r 7 = L.out.base
  arg_src : t.r 6 = L.src.base
  arg_len : t.e 2 = .ofNat 32 src.length
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab
  no_args : L.args.size = 0
  return_slot : L.ret = ⟨t.r 4, 8⟩

/-- rbx, rsp, rbp and r12–r15 are preserved, and so is the return address. -/
def Saved (t u : State) : Prop :=
  (∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 5 ∨ 12 ≤ r.val → u.r r = t.r r) ∧
  ∀ i < 8, u.mem (t.r 4 + .ofNat 64 i) = t.mem (t.r 4 + .ofNat 64 i)

/-- The portable state that the caller's registers amount to. -/
def start (L : Layout 64) (t : State) (src tab : List Byte) : Core.State :=
  { r := fun q => t.e (loc q), v := fun i => (t.q (vloc i)).low32, src := src, tab := tab, size := L.out.size,
    out := fun i => t.mem (L.out.base + .ofNat 64 i) }

theorem enter_rel {src tab : List Byte} (v : L.Valid) (h0 : t.r 7 = L.out.base) (h1 : t.r 6 = L.src.base) (h2 : t.table = L.tab.base) (h3 : L.src.size = src.length)
    (h4 : L.tab.size = tab.length) (h5 : t.mem.Holds L.src.base src) (h6 : t.mem.Holds L.tab.base tab) : Rel L t (start L t src tab) (Isa.runBlock (M := isa) enter t) := by
  refine ⟨fun q => ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun r hr => ?_, ?_⟩
  · match q with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, State.e, ite_true, ite_false, start, loc]
  · simpa +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ite_false] using h0
  · simpa +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ite_false] using h1
  · simpa +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ite_true] using h2
  · exact ⟨v, h3, h4, rfl, h5, h6, fun _ _ => rfl, fun _ _ => rfl⟩
  · have ne : ∀ k : Fin 16, k.val < 3 → vloc i ≠ k := by rintro k hk e; have := congrArg Fin.val e; simp only [vloc] at this; omega
    simp only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ite_false, start]
  · rcases hr with rfl | rfl | rfl | rfl <;>
      simp +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ite_false]
  · simp +decide only [enter, Isa.runBlock, step, State.set32, State.set, State.setQ, ite_true, ite_false, low64_ofNat, and_self]


/-- The way out gives back the borrowed registers and leaves the result in eax. -/
theorem leave_block {v : State} (h : Rel L t₀ s v) : Isa.Block (M := isa) (ok L) leave v (fun w =>
    w.mem = v.mem ∧ w.e 0 = s.r 2 ∧ ∀ r : Reg, r = 3 ∨ r = 4 ∨ r = 5 ∨ 12 ≤ r.val → w.r r = t₀.r r) := by
  obtain ⟨s1, s2, s3⟩ := h.saved
  refine ⟨trivial, trivial, trivial, trivial, rfl, ?_, fun r hr => ?_⟩
  · have : (step (.restore 12 2) (step (.restore 5 1) (step (.restore 3 0) (step (.mov 0 (loc 2)) v)))).e 0 = v.e (loc 2) := by
      simp +decide only [step, State.set32, State.set, State.e, ite_true, ite_false]
      exact narrow_zext _
    exact this.trans (h.e 2)
  · show (step (.restore 12 2) (step (.restore 5 1) (step (.restore 3 0) (step (.mov 0 (loc 2)) v)))).r r = t₀.r r
    simp only [step, State.set32, State.set, s1, s2, s3]
    by_cases r12 : r = 12
    · subst r12; rfl
    by_cases r5 : r = 5
    · subst r5; rfl
    by_cases r3 : r = 3
    · subst r3; rfl
    have r0 : r ≠ 0 := by rintro rfl; revert hr; decide
    simp only [r12, r5, r3, r0, ite_false]
    refine h.keep r ?_
    revert hr r12 r5 r3; revert r; decide

theorem routine_runs {src tab : List Byte} (h : Call L src tab t) {p : Core.P} {n : Nat} (cov : p.covered Core.cost 0 = true)
    {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.e 1 →
      Core.isa.Runs Core.ok p s n (fun u => Q u.out (u.r 2))) :
    isa.Runs (ok L) (routine p) t (n + 17) (fun u =>
      (∃ out, MemRel L t.mem src tab L.out.size out u.mem ∧ Q out (u.e 0)) ∧ Saved t u) := by
  have hr := enter_rel h.layout h.arg_out h.arg_src h.table h.src_size h.tab_size h.src_mem h.tab_mem
  have run := (sound L t).runs (Core.runs_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)) (Core.readable_all hread) cov hr
  refine Isa.Runs.mono (n := 13 + (1 * n + 4)) ?_ (by omega) (fun _ h => h)
  refine .seq (.block (Isa.block_of_run (by simp only [enter, Isa.okBlock, ok, and_self]) ?_))
  refine .seq (run.mono (Nat.le_refl _) ?_)
  rintro v ⟨u, ⟨hq, h1, h2, h3⟩, hv⟩
  have hm := hv.mem; rw [h1, h2, h3] at hm
  refine .block (Isa.Block.mono (leave_block hv) fun w ⟨w1, w2, w3⟩ => ⟨⟨u.out, w1 ▸ hm, w2 ▸ hq⟩, w3, fun i hi => ?_⟩)
  rw [w1]
  refine hm.same.region h.layout.out_ret h.layout.frame_ret ?_
  have e := addr_toNat h.layout.ret_fits (i := i) (by rw [h.return_slot]; exact hi)
  rw [h.return_slot] at e ⊢
  simp only at e
  rw [e]; constructor <;> simp only <;> omega

/-- **The parser.** From any call that respects the layout it finishes in linear
    time, touches only permitted memory, answers as the contract says and
    leaves everything else as it was. -/
theorem parse_correct {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 32) (arg_cap : t.e 1 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) parse t (parseSteps true src.length + 17) (fun u =>
      ParseOK src cap t.mem u.mem L.out.base (u.e 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parse true) (Core.parse_covered true) (Q := ParseResult src cap (L.before t.mem)) (.inl read_back) fun s e e3 =>
    Core.parse_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_self, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.parseOK out_size hq, hm.same, hs⟩

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 31) (arg_cap : t.e 1 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) strict t (strictSteps true src.length + 17) (fun u =>
      StrictOK src cap u.mem L.out.base (u.e 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parseStrict true) (Core.strict_covered true) (Q := StrictResult src cap) (.inl read_back) fun s e e3 =>
    Core.parseStrict_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_strict, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩ e.tab).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.strictOK out_size hq, hm.same, hs⟩

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput)
    (out_size : L.out.size = src.length) :
    isa.Runs (safe L) unescape t (99 * src.length + 20) (fun u =>
      UnescapeOK src t.mem u.mem L.out.base (u.e 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.unescape) Core.unescape_covered (Q := fun out r => r = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → out i = L.before t.mem i)
      (.inr Core.unescape_noReadBack) fun s e _ =>
    Core.unescape_runs (by omega) ⟨e.input, e.tab, e.size.trans out_size, e.n, e.out⟩).checked (fun _ => ()) (fun _ _ _ => rfl) (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.unescapeOK out_size (by omega) hq, hm.same, hs⟩

/-- No instruction and no comparison names a register it may not. -/
theorem confined_all : parse.all confined confinedCond = true ∧ strict.all confined confinedCond = true ∧ unescape.all confined confinedCond = true := by decide

/-- The assembler can encode every instruction. -/
theorem encodable_all : parse.all encodable encodableCond = true ∧ strict.all encodable encodableCond = true ∧ unescape.all encodable encodableCond = true := by decide

end VJson.X86
