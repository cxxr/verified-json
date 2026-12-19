import VJson.Arm.Code
import VJson.Refine

/-! The AArch64 routines meet the contract. -/

namespace VJson

namespace Arm

/-- The registers and memory represent a portable state. `t₀` is the state at entry. -/
structure Rel (L : Layout 64) (t₀ : State) (s : Core.State) (t : State) : Prop where
  reg : ∀ q, t.w (loc q) = s.r q
  out : t.x 0 = L.out.base
  src : t.x 1 = L.src.base
  tab : t.x 12 = L.tab.base
  mem : MemRel L t₀.mem s.src s.tab s.size s.out t.mem
  vars : ∀ i, (t.q (vloc i)).low32 = s.v i
  keep : ∀ r : Reg, 14 ≤ r.val → t.x r = t₀.x r

variable {L : Layout 64} {t₀ t : State} {s : Core.State}

theorem loc_inj : ∀ {a b : Core.Reg}, loc a = loc b → a = b := by decide
theorem loc_ne (d : Core.Reg) : loc d ≠ 0 ∧ loc d ≠ 1 ∧ loc d ≠ 12 ∧ loc d ≠ 13 ∧ (loc d).val < 14 := by
  revert d; decide

theorem setW_w (t : State) (d n : Reg) (v : BitVec 32) : (t.setW d v).w n = if n = d then v else t.w n := by
  simp only [State.setW, State.setX, State.w]
  split
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega
  · rfl

/-- Writing a portable register. -/
theorem Rel.set (h : Rel L t₀ s t) (d : Core.Reg) (v : BitVec 32) : Rel L t₀ (s.set d v) (t.setW (loc d) v) := by
  obtain ⟨h0, h1, h2, _, h4⟩ := loc_ne d
  refine ⟨fun q => ?_, ?_, ?_, ?_, h.mem, h.vars, fun r hr => ?_⟩
  · rw [setW_w]
    simp only [Core.State.set]
    by_cases e : q = d
    · subst e; simp
    · rw [ite_eq_right e, ite_eq_right fun e' => e (loc_inj e')]; exact h.reg q
  · simp only [State.setW, State.setX, Ne.symm h0, ite_false]; exact h.out
  · simp only [State.setW, State.setX, Ne.symm h1, ite_false]; exact h.src
  · simp only [State.setW, State.setX, Ne.symm h2, ite_false]; exact h.tab
  · have : r ≠ loc d := by rintro rfl; omega
    simp only [State.setW, State.setX, this, ite_false]; exact h.keep r hr

/-- x13 is scratch. -/
theorem Rel.scratch (h : Rel L t₀ s t) (v : BitVec 64) : Rel L t₀ s (t.setX 13 v) := by
  refine ⟨fun q => ?_, h.out, h.src, h.tab, h.mem, h.vars, fun r hr => ?_⟩
  · have := (loc_ne q).2.2.2.1
    simp only [State.w, State.setX, this, ite_false]; exact h.reg q
  · have : r ≠ 13 := by rintro rfl; exact absurd hr (by decide)
    simp only [State.setX, this, ite_false]; exact h.keep r hr

theorem Rel.index (h : Rel L t₀ s t) (q : Core.Reg) (k : Nat) :
    t.index (loc q) k = .ofNat 64 (2 ^ k * (s.r q).toNat) := by
  simp only [State.index, h.reg q, index_eq]

theorem scratch_get (t : State) (v : BitVec 64) : (t.setX 13 v).x 13 = v := by simp [State.setX]

/-- v24 and up are scratch as well. -/
theorem Rel.vector (h : Rel L t₀ s t) {v : Fin 32} (hv : 24 ≤ v.val) (x : Vec) : Rel L t₀ s (t.setQ v x) := by
  refine ⟨h.reg, h.out, h.src, h.tab, h.mem, fun i => ?_, h.keep⟩
  have : vloc i ≠ v := by rintro rfl; have := i.isLt; simp only [vloc] at hv; omega
  simp only [State.setQ, this, ite_false]; exact h.vars i

theorem setQ_get (t : State) (v u : Fin 32) (x : Vec) : (t.setQ v x).q u = if u = v then x else t.q u := rfl

theorem count_block (h : Rel L t₀ s t) (d : Core.Reg) {b : Nat → Byte} (hb : ∀ j : Fin 16, t.q 24 j = b j.val) :
    Isa.Block (M := isa) (ok L) (count (loc d)) t (Rel L t₀ (s.set d (.ofNat 32 (run (fun k => plainByte (b k)) 16)))) := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  -- the marks
  obtain ⟨q, hq⟩ : ∃ q : Vec, q = fun j => ((if (0x1F : Byte).slt (t.q 24 j) then 0xFF else 0 : Byte) &&& ~~~(if t.q 24 j == 0x22 then 0xFF else 0)) &&& ~~~(if t.q 24 j == 0x5C then 0xFF else 0) := ⟨_, rfl⟩
  have marks : ∀ j : Fin 16, q j = if plainByte (b j.val) then 0xFF else 0 := fun j => by rw [hq, plainByte_eq, ← mask_and_not, ← mask_and_not, ← hb j]
  have hrun := run_le (fun k => plainByte (b k)) 16
  -- how many there are
  have value : (BitVec.ofNat 64 (lowestBit (Vec.low64 (fun j => if j.val < 8 then ((q (.ofNat 16 (2 * j.val + 1)) ++ q (.ofNat 16 (2 * j.val))) >>> 4).setWidth 8 else 0) + .ofNat 64 1))).setWidth 32 >>> 2 =
      BitVec.ofNat 32 (run (fun k => plainByte (b k)) 16) := by
    rw [Vec.low64, squeeze_nat (fun k => plainByte (b k)) q marks, ← BitVec.ofNat_add, lowestBit_bits (w := 64) (b := 4) (n := 16) (by decide) (by decide) (.inr rfl)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  subst hq
  rw [← value]
  exact Rel.set ((((((((((((h.vector (v := 25) (by decide) _).vector (v := 25) (by decide) _).vector (v := 26) (by decide) _).vector (v := 26) (by decide) _).vector (v := 25) (by decide) _).vector
    (v := 26) (by decide) _).vector (v := 26) (by decide) _).vector (v := 25) (by decide) _).vector (v := 25) (by decide) _).scratch _).scratch _).scratch _) d _

theorem sound (L : Layout 64) (t₀ : State) :
    lower.Sound Core.ok (ok L) (Rel L t₀) (Core.readable L) (fun _ => true) 2 Core.cost := by
  refine ⟨fun i s t hread hi h => ?_, fun c s t _ h => ?_, fun i => by cases i <;> simp [lower, count, Core.cost], fun c => by cases c <;> simp [lower]⟩
  · cases i with
    | li d imm => exact ⟨trivial, h.set d _⟩
    | mov d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | addi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | subi d imm => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | add d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | sub d a => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | shl d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | shr d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | low d k => exact ⟨trivial, by simp only [step, h.reg]; exact h.set d _⟩
    | ldsrc d i =>
      obtain ⟨e, hr⟩ := h.mem.load_src hi
      simp only [lower, Isa.Block, ok, step, h.src, h.index, Nat.pow_zero, Nat.one_mul, e]
      exact ⟨hr, h.set d _⟩
    | ldtab d i =>
      obtain ⟨e, hr⟩ := h.mem.load_tab hi
      simp only [lower, Isa.Block, ok, step, h.tab, h.index, Nat.pow_zero, Nat.one_mul, e]
      exact ⟨hr, h.set d _⟩
    | ldw d k f =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.load_out (by simpa [Core.readable, Core.noReadBack] using hread) (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨trivial, hr, ?_⟩
      show Rel L t₀ (s.set d _) (State.setW _ _ (t.mem.load32 _))
      rw [e]
      exact (h.scratch _).set d _
    | stw k f v =>
      have hf := f.isLt
      obtain ⟨e, hr⟩ := h.mem.store32_out (i := 8 * (s.r k).toNat + 4 * f.val) (by simp only [Core.ok] at hi; omega) (by omega) (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add]
      have h' := h.scratch (L.out.base + .ofNat 64 (2 ^ 3 * (s.r k).toNat))
      refine ⟨trivial, hr, h'.reg, h'.out, h'.src, h'.tab, ?_, h'.vars, h'.keep⟩
      rw [h'.reg]; exact e
    | stb j off v =>
      obtain ⟨e, hr⟩ := h.mem.store8_out (i := (s.r j).toNat + off.val) hi (s.r v)
      simp only [lower, Isa.Block, ok, step, h.out, h.index, scratch_get, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.pow_zero, Nat.one_mul]
      have h' := h.scratch (L.out.base + .ofNat 64 (s.r j).toNat)
      refine ⟨trivial, hr, h'.reg, h'.out, h'.src, h'.tab, ?_, h'.vars, h'.keep⟩
      rw [h'.reg]; exact e
    | ldv d i => exact ⟨trivial, by simp only [step, h.vars]; exact h.set d _⟩
    | stv i a =>
      refine ⟨trivial, ⟨h.reg, h.out, h.src, h.tab, h.mem, fun j => ?_, h.keep⟩⟩
      simp only [step, h.reg, setQ_get]
      by_cases e : j = i
      · subst e; simp only [ite_true, low32_ofNat, Core.step, Core.State.setV]
      · have : vloc j ≠ vloc i := fun h => e (Fin.ext (by simpa [vloc] using h))
        simp only [this, ite_false, Core.step, Core.State.setV, e]; exact h.vars j
    | plain d i =>
      obtain ⟨e, hr⟩ := h.mem.load_vector hi
      have ea : t.x 1 + t.index (loc i) 0 = L.src.base + .ofNat 64 (s.r i).toNat := by rw [h.src, h.index, Nat.pow_zero, Nat.one_mul]
      refine ⟨by simp only [ok, ea]; exact hr, ?_⟩
      exact count_block (h.vector (v := 24) (by decide) _) d (b := fun k => s.src.getD ((s.r i).toNat + k) 0) fun j => by
        show t.mem (t.x 1 + t.index (loc i) 0 + .ofNat 64 j.val) = _
        rw [ea]; exact e j.val j.isLt
    | tick => exact h
  · cases c <;> exact ⟨h, by simp only [lower, test, Core.test, h.reg]⟩

/-- What a caller sets up. The table is part of the routine. -/
structure Call (L : Layout 64) (src tab : List Byte) (t : State) : Prop where
  layout : L.Valid
  /-- no use of the stack at all -/
  no_stack : L.args.size = 0 ∧ L.frame.size = 0
  arg_out : t.x 0 = L.out.base
  arg_src : t.x 1 = L.src.base
  arg_len : t.w 2 = .ofNat 32 src.length
  table : t.table = L.tab.base
  src_size : L.src.size = src.length
  tab_size : L.tab.size = tab.length
  src_mem : t.mem.Holds L.src.base src
  tab_mem : t.mem.Holds L.tab.base tab

/-- x14 and up are preserved, which include every callee-saved register, the
    link register and the platform register, and so are v0–v15. -/
def Saved (t u : State) : Prop := (∀ r : Reg, 14 ≤ r.val → u.x r = t.x r) ∧ ∀ v : Fin 32, v.val < 16 → u.q v = t.q v

/-- The vector registers no confined instruction writes. -/
def lowVectors (s : State) : Fin 32 → Vec := fun v => if v.val < 16 then s.q v else fun _ => 0

theorem lowVectors_kept (i : Instr) (s : State) (h : confined i = true) : lowVectors (step i s) = lowVectors s := by
  have key : ∀ (v : Fin 32) (x : Vec), 16 ≤ v.val → lowVectors (s.setQ v x) = lowVectors s := by
    intro v x hv
    funext u
    simp only [lowVectors, State.setQ]
    split
    · have : u ≠ v := by rintro rfl; omega
      simp only [this, ite_false]
    · rfl
  cases i <;> first
    | rfl
    | (simp only [confined, vectors, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; exact key _ _ h.2.1)

theorem lowVectors_same {t u : State} (h : lowVectors u = lowVectors t) (v : Fin 32) (hv : v.val < 16) : u.q v = t.q v := by
  have := congrFun h v
  simpa only [lowVectors, hv, ite_true] using this

/-- The portable state that the caller's registers amount to. -/
def start (L : Layout 64) (t : State) (src tab : List Byte) : Core.State :=
  { r := fun q => t.w (loc q), v := fun i => (t.q (vloc i)).low32, src := src, tab := tab, size := L.out.size, out := fun i => t.mem (L.out.base + .ofNat 64 i) }

theorem enter_rel {src tab : List Byte} (v : L.Valid) (h0 : t.x 0 = L.out.base) (h1 : t.x 1 = L.src.base) (h2 : t.table = L.tab.base) (h3 : L.src.size = src.length)
    (h4 : L.tab.size = tab.length) (h5 : t.mem.Holds L.src.base src) (h6 : t.mem.Holds L.tab.base tab) : Rel L t (start L t src tab) (step (.adr 12) t) := by
  refine ⟨fun q => ?_, h0, h1, h2, ⟨v, h3, h4, rfl, h5, h6, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun r hr => ?_⟩
  · have := (loc_ne q).2.2.1
    simp only [step, State.w, State.setX, this, ite_false, start]
  · have : r ≠ 12 := by rintro rfl; exact absurd hr (by decide)
    simp only [step, State.setX, this, ite_false]

theorem routine_runs {src tab : List Byte} (h : Call L src tab t) {p : Core.P} {n : Nat} (cov : p.covered Core.cost 0 = true)
    {Q : (Nat → Byte) → BitVec 32 → Prop}
    (hread : L.readOut = true ∨ p.all Core.noReadBack (fun _ => true) = true)
    (hp : ∀ s, Core.Entry (L.before t.mem) src tab L.out.size s → s.r 3 = t.w 3 →
      Core.isa.Runs Core.ok p s n (fun u => Q u.out (u.r 2))) :
    isa.Runs (ok L) (routine p) t (2 * n + 2) (fun u =>
      (∃ out, MemRel L t.mem src tab L.out.size out u.mem ∧ Q out (u.w 0)) ∧ ∀ r : Reg, 14 ≤ r.val → u.x r = t.x r) := by
  have hr := enter_rel h.layout h.arg_out h.arg_src h.table h.src_size h.tab_size h.src_mem h.tab_mem
  have run := (sound L t).runs (Core.runs_const (hp (start L t src tab) ⟨rfl, rfl, rfl, h.arg_len, rfl⟩ rfl)) (Core.readable_all hread) cov hr
  refine Isa.Runs.mono (n := 1 + (2 * n + 1)) ?_ (by omega) (fun _ h => h)
  refine .seq (.block ⟨trivial, ?_⟩)
  refine .seq (run.mono (Nat.le_refl _) ?_)
  rintro v ⟨u, ⟨hq, h1, h2, h3⟩, hv⟩
  refine .block ⟨trivial, ⟨u.out, ?_, ?_⟩, fun r hr => ?_⟩
  · have := hv.mem; rw [h1, h2, h3] at this; exact this
  · show Q u.out ((v.setW 0 (v.w (loc 2))).w 0)
    rw [setW_w, ite_eq_left rfl, hv.reg]; exact hq
  · have : r ≠ 0 := by rintro rfl; exact absurd hr (by decide)
    simp only [step, State.setW, State.setX, this, ite_false]; exact hv.keep r hr

/-- **The parser.** From any call that respects the layout it finishes in linear
    time, touches only permitted memory, answers as the contract says and
    leaves everything else as it was. -/
theorem parse_correct {src : List Byte} {cap : Nat} (h : Call L src parseTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 32) (arg_cap : t.w 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) parse t (2 * parseSteps true src.length + 2) (fun u =>
      ParseOK src cap t.mem u.mem L.out.base (u.w 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parse true) (Core.parse_covered true) (Q := ParseResult src cap (L.before t.mem)) (.inl read_back) fun s e e3 =>
    Core.parse_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_self, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩).checked lowVectors lowVectors_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.parseOK out_size hq, hm.same, hs, lowVectors_same hk⟩

/-- **The strict parser.** The same, but no object may repeat a key, and it takes `n log n` time. -/
theorem strict_correct {src : List Byte} {cap : Nat} (h : Call L src strictTable t) (hn : src.length ≤ maxInput)
    (hcap : cap < 2 ^ 31) (arg_cap : t.w 3 = .ofNat 32 cap) (out_size : L.out.size = 8 * cap)
    (read_back : L.readOut = true) :
    isa.Runs (safe L) strict t (2 * strictSteps true src.length + 2) (fun u =>
      StrictOK src cap u.mem L.out.base (u.w 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.parseStrict true) (Core.strict_covered true) (Q := StrictResult src cap) (.inl read_back) fun s e e3 =>
    Core.parseStrict_runs (by omega) hcap ⟨e.input, e.tab ▸ covers_strict, e.size.trans out_size, e.n, e3.trans arg_cap, e.out⟩ e.tab).checked lowVectors lowVectors_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.strictOK out_size hq, hm.same, hs, lowVectors_same hk⟩

/-- **The string decoder.** The same, and right whenever `src` is the inside of a valid string. -/
theorem unescape_correct {src : List Byte} (h : Call L src unescapeTable t) (hn : src.length ≤ maxInput)
    (out_size : L.out.size = src.length) :
    isa.Runs (safe L) unescape t (198 * src.length + 8) (fun u =>
      UnescapeOK src t.mem u.mem L.out.base (u.w 0) ∧ L.Unchanged t.mem u.mem ∧ Saved t u) := by
  unfold maxInput at hn
  refine ((routine_runs h (p := Core.unescape) Core.unescape_covered (Q := fun out r => r = .ofNat 32 (unesc src).length ∧
      (unesc src).length ≤ src.length ∧ BytesAt out (unesc src) ∧ ∀ i, (unesc src).length ≤ i → out i = L.before t.mem i)
      (.inr Core.unescape_noReadBack) fun s e _ =>
    Core.unescape_runs (by omega) ⟨e.input, e.tab, e.size.trans out_size, e.n, e.out⟩).checked lowVectors lowVectors_kept (by decide)).mono (by omega) ?_
  rintro u ⟨⟨⟨out, hm, hq⟩, hs⟩, hk⟩
  exact ⟨hm.unescapeOK out_size (by omega) hq, hm.same, hs, lowVectors_same hk⟩

/-- No instruction and no comparison names a register it may not. -/
theorem confined_all : parse.all confined confinedCond = true ∧ strict.all confined confinedCond = true ∧ unescape.all confined confinedCond = true := by decide

/-- The assembler can encode every instruction. -/
theorem encodable_all : parse.all encodable encodableCond = true ∧ strict.all encodable encodableCond = true ∧ unescape.all encodable encodableCond = true := by decide

end Arm
end VJson
