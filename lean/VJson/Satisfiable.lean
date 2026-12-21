import VJson.Regression
import VJson.Plain

/-! Each final theorem applied to an explicit call, for every input that fits. A theorem whose assumptions contradict each
    other says nothing; these show that all of them can hold at once, with alignment demanded. -/

namespace VJson.Satisfiable
open Regression

theorem dj {w : Nat} {a b : BitVec w} {m n : Nat} (h : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) : Region.Disjoint ⟨a, m⟩ ⟨b, n⟩ := by
  intro x h1 h2; have := h1.1; have := h1.2; have := h2.1; have := h2.2; simp only at *; omega

theorem len_parse : parseTable.length ≤ 4096 := by rw [parseTable_length]; decide
theorem len_unesc : unescapeTable.length ≤ 4096 := by unfold unescapeTable; rw [List.length_ofFn]; decide
theorem len_strict : strictTable.length ≤ 4096 := by
  unfold strictTable; rw [List.length_append, parseTable_length]; unfold unescapeTable; rw [List.length_ofFn]; decide

section W64
variable (src tab : List Byte) (ht : tab.length ≤ 4096) (hn : src.length ≤ maxInput) (cap size : Nat) (hs : size ≤ 2 ^ 40) (m₀ : Mem 64)
include ht hn hs m₀

/-- Any other registers `x0`, vectors and memory; the argument registers get their values. -/
theorem arm (x0 : Arm.Reg → BitVec 64) (v : Fin 32 → Vec) : ∃ L t, Arm.Call L src tab t ∧ t.w 3 = .ofNat 32 cap ∧ L.out.size = size ∧ L.readOut = true ∧ L.aligned = true := by
  unfold maxInput at hn
  let x : Arm.Reg → BitVec 64 := fun r => if r = 0 then .ofNat 64 0x100000000000 else if r = 1 then .ofNat 64 0x200000000000 else if r = 2 then (BitVec.ofNat 32 src.length).setWidth 64
    else if r = 3 then (BitVec.ofNat 32 cap).setWidth 64 else x0 r
  have e : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega
  have c := call_aarch64 (.ofNat 64 0x100000000000) (.ofNat 64 0x200000000000) (.ofNat 64 0x300000000000) src tab size true true
    (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (dj (by simp only [BitVec.toNat_ofNat]; omega)) (dj (by simp only [BitVec.toNat_ofNat]; omega)) (dj (by simp only [BitVec.toNat_ofNat]; omega)) (fun _ => by decide)
    x v m₀ rfl rfl (e _)
  exact ⟨_, _, c, e _, rfl, rfl, rfl⟩

theorem x86 (x0 : X86.Reg → BitVec 64) (v : Fin 16 → Vec) : ∃ L t, X86.Call L src tab t ∧ t.e 1 = .ofNat 32 cap ∧ L.out.size = size ∧ L.readOut = true ∧ L.aligned = true := by
  unfold maxInput at hn
  let x : X86.Reg → BitVec 64 := fun r => if r = 7 then .ofNat 64 0x100000000000 else if r = 6 then .ofNat 64 0x200000000000 else if r = 2 then (BitVec.ofNat 32 src.length).setWidth 64
    else if r = 1 then (BitVec.ofNat 32 cap).setWidth 64 else if r = 4 then .ofNat 64 0x7FFF00000000 else x0 r
  have e : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := v.isLt; omega
  have sp : x 4 = .ofNat 64 0x7FFF00000000 := rfl
  have c := call_x86_64 (.ofNat 64 0x100000000000) (.ofNat 64 0x200000000000) (.ofNat 64 0x300000000000) src tab size true true
    (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (dj (by simp only [BitVec.toNat_ofNat]; omega)) (dj (by simp only [BitVec.toNat_ofNat]; omega)) (dj (by simp only [BitVec.toNat_ofNat]; omega)) (fun _ => by decide)
    x v m₀ rfl rfl (e _) (by show (BitVec.ofNat 64 0x7FFF00000000).toNat + 8 ≤ _; decide)
    (dj (by simp only [sp, BitVec.toNat_ofNat]; omega)) (dj (by simp only [sp, BitVec.toNat_ofNat]; omega))
    (dj (by simp only [sp, BitVec.toNat_ofNat]; omega))
  exact ⟨_, _, c, e _, rfl, rfl, rfl⟩
end W64

section W32
/-- Where the output goes: after the input, at a multiple of 4. -/
def outAt (n : Nat) : Nat := 0x10000 + (n + 3) / 4 * 4
variable (src tab : List Byte) (ht : tab.length ≤ 4096) (cap size : Nat) (hs : src.length + size + 0x10004 ≤ 2 ^ 32) (m₀ : Mem 32)
include ht hs m₀

omit ht m₀ in
theorem outAt_nat : (BitVec.ofNat 32 (outAt src.length)).toNat = outAt src.length := by unfold outAt; simp only [BitVec.toNat_ofNat]; omega

theorem arm32 (x0 : Arm32.Reg → BitVec 32) (d : Fin 16 → BitVec 32 × BitVec 32) : ∃ L t, Arm32.Call L src tab t ∧ t.r 3 = .ofNat 32 cap ∧ L.out.size = size ∧ L.readOut = true ∧ L.aligned = true := by
  have eo := outAt_nat src size hs
  let x : Arm32.Reg → BitVec 32 := fun r => if r = 0 then .ofNat 32 (outAt src.length) else if r = 1 then .ofNat 32 0x10000 else if r = 2 then .ofNat 32 src.length
    else if r = 3 then .ofNat 32 cap else x0 r
  have c := call_armv7 (.ofNat 32 (outAt src.length)) (.ofNat 32 0x10000) (.ofNat 32 0x1000) src tab size true true
    (by simp only [BitVec.toNat_ofNat]; omega) (by rw [eo]; unfold outAt; omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (dj (by rw [eo]; unfold outAt; simp only [BitVec.toNat_ofNat]; omega)) (dj (by rw [eo]; unfold outAt; simp only [BitVec.toNat_ofNat]; omega))
    (dj (by simp only [BitVec.toNat_ofNat]; omega)) (fun _ => by rw [eo]; unfold outAt; omega)
    x d m₀ rfl rfl rfl
  exact ⟨_, _, c, rfl, rfl, rfl, rfl⟩

omit ht hs m₀ in
theorem wasm_tables : parseTable.length + strictTable.length + unescapeTable.length ≤ Wasm.heap := by
  unfold strictTable Wasm.heap
  rw [List.length_append, parseTable_length]
  unfold unescapeTable
  rw [List.length_ofFn]; decide

omit ht in
theorem wasm (offset : Nat) (fits : offset + tab.length ≤ Wasm.heap)
    (x0 : Wasm.Local → BitVec 32) (q : Wasm.VLocal → Vec) : ∃ L t, Wasm.Call L src tab t ∧ t.l 3 = .ofNat 32 cap ∧ L.out.size = size ∧ L.readOut = true ∧ L.aligned = true := by
  have eo := outAt_nat src size hs
  unfold Wasm.heap at fits
  let pages := (outAt src.length + size + 65535) / 65536
  let x : Wasm.Local → BitVec 32 := fun r => if r = 0 then .ofNat 32 (outAt src.length) else if r = 1 then .ofNat 32 0x10000 else if r = 2 then .ofNat 32 src.length
    else if r = 3 then .ofNat 32 cap else x0 r
  have c := call_wasm (.ofNat 32 (outAt src.length)) (.ofNat 32 0x10000) (.ofNat 32 offset) src tab size true true
    (by simp only [BitVec.toNat_ofNat]; omega) (by rw [eo]; unfold outAt; omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (dj (by rw [eo]; unfold outAt; simp only [BitVec.toNat_ofNat]; omega)) (dj (by rw [eo]; unfold outAt; simp only [BitVec.toNat_ofNat]; omega))
    (dj (by simp only [BitVec.toNat_ofNat]; omega)) (fun _ => by rw [eo]; unfold outAt; omega)
    pages (by unfold pages outAt; omega) (by decide) (by rw [eo]; unfold Wasm.heap outAt; omega)
    (by unfold pages outAt; simp only [BitVec.toNat_ofNat]; omega) (by rw [eo]; unfold pages outAt; omega)
    (by unfold Wasm.heap; simp only [BitVec.toNat_ofNat]; omega) x q m₀ rfl rfl rfl
  exact ⟨_, _, c, rfl, rfl, rfl, rfl⟩

theorem i686 (args : Nat) (ha : args = 3 ∨ args = 4) (r0 : X86_32.Reg → BitVec 32) (here : BitVec 32) : ∃ L t, X86_32.Call L args src tab t ∧
    t.mem.load32 (t.r 4 + .ofNat 32 16) = .ofNat 32 cap ∧ L.out.size = size ∧ L.readOut = true ∧ L.aligned = true := by
  have eo := outAt_nat src size hs
  obtain ⟨m, a0, a1, a2, a3⟩ := args_i686 (.ofNat 32 0x4000) (.ofNat 32 (outAt src.length)) (.ofNat 32 0x10000) (.ofNat 32 src.length) (.ofNat 32 cap) (by decide) m₀
  let r : X86_32.Reg → BitVec 32 := fun q => if q = 4 then .ofNat 32 0x4000 else r0 q
  have e4 : (BitVec.ofNat 32 0x4000).toNat = 0x4000 := by decide
  have eT : (BitVec.ofNat 32 0x1000).toNat = 0x1000 := by decide
  have eS : (BitVec.ofNat 32 0x10000).toNat = 0x10000 := by decide
  have c := call_i686 (.ofNat 32 (outAt src.length)) (.ofNat 32 0x10000) (.ofNat 32 0x1000) src tab size true true
    (by rw [eS]; omega) (by rw [eo]; unfold outAt; omega) (by rw [eT]; omega)
    (dj (by rw [eo, eS]; unfold outAt; omega)) (dj (by rw [eo, eT]; unfold outAt; omega))
    (dj (by rw [eT, eS]; omega)) (fun _ => by rw [eo]; unfold outAt; omega)
    args r here m (.ofNat 32 0x4000) rfl (by decide) (by omega) (by rw [e4]; omega) (fun _ => by decide)
    (fun a h1 h2 => by rw [e4] at h1 h2; rw [eo]; unfold outAt; omega) (fun a h1 h2 => by rw [e4] at h1 h2; rw [eS]; omega)
    (fun a h1 h2 => by rw [e4] at h1 h2; rw [eT]; omega) a0 a1 a2
  refine ⟨_, _, c, ?_, rfl, rfl, rfl⟩
  show (place _ _ src tab m).load32 ((BitVec.ofNat 32 0x4000) + _) = _
  have e16 : ((BitVec.ofNat 32 0x4000) + BitVec.ofNat 32 16).toNat = 0x4010 := by decide
  rw [place_load (by rw [e16]; decide) (fun a h => ?_) (fun a h => ?_)]
  · exact a3
  · have := h.1; have := h.2; rw [e16] at *; intro h'; have := h'.1; rw [eS] at this; omega
  · have := h.1; have := h.2; rw [e16] at *; intro h'; have := h'.2; rw [eT] at this; omega
end W32

/-! ## All fifteen theorems, applied -/

/-- End to end: with as much room as input, a positive result means a JSON text in which no object repeats a name. -/
def Decides (src : List Byte) (r : BitVec 32) : Prop := 0 < r.toInt ↔ ∃ ds, Plain .item src ds

theorem decides {w : Nat} {src : List Byte} {cap : Nat} {m : Mem w} {a : BitVec w} {r : BitVec 32} (hc : src.length ≤ cap) (h : StrictOK src cap m a r) : Decides src r :=
  (h.iff hc).trans (strict_iff src)

theorem arm_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) : ∃ L t, L.aligned = true ∧ Arm.Call L src strictTable t ∧
    Arm.isa.Runs (Arm.safe L) Arm.strict t (2 * strictSteps true src.length + 2) (fun u => (StrictOK src cap u.mem L.out.base (u.w 0) ∧ L.Unchanged t.mem u.mem ∧ (src.length ≤ cap → Decides src (u.w 0))) ∧ Arm.Saved t u) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm src strictTable len_strict hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, c, (Arm.strict_correct c hn hc h1 h2 h3).mono (Nat.le_refl _) fun u h => ⟨⟨h.1, h.2.1, fun hc => decides hc h.1⟩, h.2.2⟩⟩
theorem arm_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Arm.isa.Runs (Arm.safe L) Arm.parse t (2 * parseSteps true src.length + 2) (fun u => ParseOK src cap t.mem u.mem L.out.base (u.w 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm src parseTable len_parse hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (Arm.parse_correct c hn hc h1 h2 h3).mono (Nat.le_refl _) fun u h => h.1⟩
theorem arm_unescape (src : List Byte) (hn : src.length ≤ maxInput) : ∃ L t, L.aligned = true ∧
    Arm.isa.Runs (Arm.safe L) Arm.unescape t (198 * src.length + 8) (fun u => UnescapeOK src t.mem u.mem L.out.base (u.w 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm src unescapeTable len_unesc hn 0 src.length (by unfold maxInput at hn; omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (Arm.unescape_correct c hn h2).mono (Nat.le_refl _) fun u h => h.1⟩

theorem x86_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) : ∃ L t, L.aligned = true ∧
    X86.isa.Runs (X86.safe L) X86.strict t (strictSteps true src.length + 17) (fun u => (StrictOK src cap u.mem L.out.base (u.e 0) ∧ L.Unchanged t.mem u.mem ∧ (src.length ≤ cap → Decides src (u.e 0))) ∧ X86.Saved t u) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := x86 src strictTable len_strict hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (X86.strict_correct c hn hc h1 h2 h3).mono (Nat.le_refl _) fun u h => ⟨⟨h.1, h.2.1, fun hc => decides hc h.1⟩, h.2.2⟩⟩
theorem x86_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 32) : ∃ L t, L.aligned = true ∧
    X86.isa.Runs (X86.safe L) X86.parse t (parseSteps true src.length + 17) (fun u => ParseOK src cap t.mem u.mem L.out.base (u.e 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := x86 src parseTable len_parse hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (X86.parse_correct c hn hc h1 h2 h3).mono (Nat.le_refl _) fun u h => h.1⟩
theorem x86_unescape (src : List Byte) (hn : src.length ≤ maxInput) : ∃ L t, L.aligned = true ∧
    X86.isa.Runs (X86.safe L) X86.unescape t (99 * src.length + 20) (fun u => UnescapeOK src t.mem u.mem L.out.base (u.e 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := x86 src unescapeTable len_unesc hn 0 src.length (by unfold maxInput at hn; omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (X86.unescape_correct c hn h2).mono (Nat.le_refl _) fun u h => h.1⟩

/-- 32-bit targets: the address space has to hold everything. -/
theorem arm32_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Arm32.isa.Runs (Arm32.safe L) Arm32.strict t (2 * strictSteps false src.length + 10) (fun u => (StrictOK src cap u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ (src.length ≤ cap → Decides src (u.r 0))) ∧ Arm32.Saved t u) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm32 src strictTable len_strict cap (8 * cap) hc (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, h4, (Arm32.strict_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => ⟨⟨h.1, h.2.1, fun hc => decides hc h.1⟩, h.2.2⟩⟩
theorem arm32_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Arm32.isa.Runs (Arm32.safe L) Arm32.parse t (2 * parseSteps false src.length + 10) (fun u => ParseOK src cap t.mem u.mem L.out.base (u.r 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm32 src parseTable len_parse cap (8 * cap) hc (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, h4, (Arm32.parse_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => h.1⟩
theorem arm32_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Arm32.isa.Runs (Arm32.safe L) Arm32.unescape t (198 * src.length + 16) (fun u => UnescapeOK src t.mem u.mem L.out.base (u.r 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := arm32 src unescapeTable len_unesc 0 src.length (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, h4, (Arm32.unescape_correct c (by unfold maxInput; omega) h2).mono (Nat.le_refl _) fun u h => h.1⟩

theorem wasm_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Wasm.isa.Runs (Wasm.ok L) Wasm.strict t (strictSteps true src.length + 6) (fun u => StrictOK src cap u.mem L.out.base (u.l 0) ∧ L.Unchanged t.mem u.mem ∧ (src.length ≤ cap → Decides src (u.l 0))) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := wasm src strictTable cap (8 * cap) hc (fun _ => 0xAB) parseTable.length (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (Wasm.strict_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2, fun hc => decides hc h.1⟩⟩
theorem wasm_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Wasm.isa.Runs (Wasm.ok L) Wasm.parse t (parseSteps true src.length + 6) (fun u => ParseOK src cap t.mem u.mem L.out.base (u.l 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := wasm src parseTable cap (8 * cap) hc (fun _ => 0xAB) 0 (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (Wasm.parse_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => h.1⟩
theorem wasm_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    Wasm.isa.Runs (Wasm.ok L) Wasm.unescape t (99 * src.length + 9) (fun u => UnescapeOK src t.mem u.mem L.out.base (u.l 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := wasm src unescapeTable 0 src.length (by omega) (fun _ => 0xAB) (parseTable.length + strictTable.length) (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, h4, (Wasm.unescape_correct c (by unfold maxInput; omega) h2).mono (Nat.le_refl _) fun u h => h.1⟩

theorem i686_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    X86_32.isa.Runs (X86_32.safe L) X86_32.strict t (5 * strictSteps false src.length + 19) (fun u => (StrictOK src cap u.mem L.out.base (u.r 0) ∧ L.Unchanged t.mem u.mem ∧ (src.length ≤ cap → Decides src (u.r 0))) ∧ X86_32.Saved 4 t u) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := i686 src strictTable len_strict cap (8 * cap) hc (fun _ => 0xAB) 4 (.inr rfl) (fun _ => 7) 9
  exact ⟨L, t, h4, (X86_32.strict_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => ⟨⟨h.1, h.2.1, fun hc => decides hc h.1⟩, h.2.2⟩⟩
theorem i686_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    X86_32.isa.Runs (X86_32.safe L) X86_32.parse t (5 * parseSteps false src.length + 19) (fun u => ParseOK src cap t.mem u.mem L.out.base (u.r 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := i686 src parseTable len_parse cap (8 * cap) hc (fun _ => 0xAB) 4 (.inr rfl) (fun _ => 7) 9
  exact ⟨L, t, h4, (X86_32.parse_correct c hn (by omega) h1 h2 h3).mono (Nat.le_refl _) fun u h => h.1⟩
theorem i686_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) : ∃ L t, L.aligned = true ∧
    X86_32.isa.Runs (X86_32.safe L) X86_32.unescape t (495 * src.length + 34) (fun u => UnescapeOK src t.mem u.mem L.out.base (u.r 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, h4⟩ := i686 src unescapeTable len_unesc 0 src.length (by omega) (fun _ => 0xAB) 3 (.inl rfl) (fun _ => 7) 9
  exact ⟨L, t, h4, (X86_32.unescape_correct c (by unfold maxInput; omega) h2).mono (Nat.le_refl _) fun u h => h.1⟩

/-- On a 32-bit target a tape as long as the input cannot be laid out from about 477 MB on, so there `strict_correct` with
    `cap = n` says nothing. IMPLEMENTATION.md says so. -/
theorem arm32_limit {L : Layout 32} {src : List Byte} {t : Arm32.State} (c : Arm32.Call L src strictTable t) (h : L.out.size = 8 * src.length) :
    9 * src.length ≤ 2 ^ 32 := by
  have f1 := c.layout.src_fits; have f2 := c.layout.out_fits; have d := c.layout.out_src; have e := c.src_size
  rcases Nat.eq_zero_or_pos src.length with h0 | h0
  · omega
  · have := d (max L.src.base.toNat L.out.base.toNat)
    by_cases h1 : L.src.base.toNat ≤ L.out.base.toNat
    · rw [Nat.max_eq_right h1] at this
      have := this ⟨by omega, by omega⟩
      have : L.src.base.toNat + L.src.size ≤ L.out.base.toNat := by
        refine Nat.le_of_not_lt fun h' => this ⟨h1, by omega⟩
      omega
    · rw [Nat.max_eq_left (by omega)] at this
      have : L.out.base.toNat + L.out.size ≤ L.src.base.toNat := by
        refine Nat.le_of_not_lt fun h' => this ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
      omega

/-! ## The same for input that changes

Something else overwrites the whole input before every single instruction. -/

/-- A call of a Java method with these arrays, and any values in the other variables. -/
def javaCall (src tab : List Byte) (entries room : Nat) (x0 : Java.Local → BitVec 32) : Java.State :=
  { l := fun x => if x = 1 then .ofNat 32 src.length else if x = 3 then .ofNat 32 entries else x0 x, src := src, tab := tab,
    starts := fun _ => 7, stops := fun _ => 8, entries := entries, dst := fun _ => 0xAB, room := room }
theorem java_call {src tab : List Byte} (hn : src.length ≤ maxInput) {entries room : Nat} (he : entries < 2 ^ 31) (hr : room < 2 ^ 31) (x0 : Java.Local → BitVec 32) :
    Java.Call src tab (javaCall src tab entries room x0) := ⟨rfl, rfl, rfl, by unfold maxInput at hn; omega, he, hr⟩

theorem java_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) (x0 : Java.Local → BitVec 32) :
    Java.isa.Runs Java.ok Java.strict (javaCall src strictTable cap 0 x0) (strictSteps false src.length)
      (fun u => StrictOK src cap u.tape 0 (u.l 2) ∧ (src.length ≤ cap → Decides src (u.l 2))) :=
  (Java.strict_correct (java_call hn hc (by decide) x0) hn rfl rfl).mono (Nat.le_refl _) fun _ h => ⟨h, fun hc => decides hc h⟩
theorem java_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) (x0 : Java.Local → BitVec 32) :
    Java.isa.Runs Java.ok Java.parse (javaCall src parseTable cap 0 x0) (parseSteps false src.length)
      (fun u => ParseOK src cap (javaCall src parseTable cap 0 x0).tape u.tape 0 (u.l 2)) :=
  Java.parse_correct (java_call hn hc (by decide) x0) hn rfl rfl
theorem java_unescape (src : List Byte) (hn : src.length ≤ maxInput) (x0 : Java.Local → BitVec 32) :
    Java.isa.Runs Java.ok Java.unescape (javaCall src unescapeTable 0 src.length x0) (99 * src.length + 3)
      (fun u => UnescapeOK src (javaCall src unescapeTable 0 src.length x0).text u.text 0 (u.l 2)) :=
  Java.unescape_correct (java_call hn (by decide) (by unfold maxInput at hn; omega) x0) hn rfl

namespace Changing

noncomputable def scribble {w : Nat} (L : Layout w) (b : Nat → Byte) : Nat → Mem w → Mem w := open Classical in fun k m a => if L.Shared a then b k else m a
theorem scribble_ok {w : Nat} (L : Layout w) (b : Nat → Byte) (k : Nat) (m : Mem w) : L.InputChanged m (scribble L b k m) := by
  intro a h; simp only [scribble, h, ite_false]

theorem arm_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) (b : Nat → Byte) : ∃ L t,
    (Arm.isa.disturbed (Arm.onMem (scribble L b))).Runs (Isa.okDisturbed Arm.isa (Arm.safe L) (Arm.onMem (scribble L b))) Arm.strict (0, t) (2 * changingSteps true src.length cap + 2) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.w 0) ∧ Arm.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm src strictTable len_strict hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Arm.strict_changing c hn hc h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem arm_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Arm.isa.disturbed (Arm.onMem (scribble L b))).Runs (Isa.okDisturbed Arm.isa (Arm.safe L) (Arm.onMem (scribble L b))) Arm.parse (0, t) (2 * parseSteps true src.length + 2) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.w 0) ∧ Arm.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm src parseTable len_parse hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Arm.parse_changing c hn hc h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem arm_unescape (src : List Byte) (hn : src.length ≤ maxInput) (b : Nat → Byte) : ∃ L t,
    (Arm.isa.disturbed (Arm.onMem (scribble L b))).Runs (Isa.okDisturbed Arm.isa (Arm.safe L) (Arm.onMem (scribble L b))) Arm.unescape (0, t) (208 * src.length + 8) (fun u => UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.w 0) ∧ Arm.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm src unescapeTable len_unesc hn 0 src.length (by unfold maxInput at hn; omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Arm.unescape_changing c hn h2 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩

theorem x86_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 31) (b : Nat → Byte) : ∃ L t,
    (X86.isa.disturbed (X86.onMem (scribble L b))).Runs (Isa.okDisturbed X86.isa (X86.safe L) (X86.onMem (scribble L b))) X86.strict (0, t) (changingSteps true src.length cap + 17) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.e 0) ∧ X86.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := x86 src strictTable len_strict hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (X86.strict_changing c hn hc h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem x86_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : cap < 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (X86.isa.disturbed (X86.onMem (scribble L b))).Runs (Isa.okDisturbed X86.isa (X86.safe L) (X86.onMem (scribble L b))) X86.parse (0, t) (parseSteps true src.length + 17) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.e 0) ∧ X86.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := x86 src parseTable len_parse hn cap (8 * cap) (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (X86.parse_changing c hn hc h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem x86_unescape (src : List Byte) (hn : src.length ≤ maxInput) (b : Nat → Byte) : ∃ L t,
    (X86.isa.disturbed (X86.onMem (scribble L b))).Runs (Isa.okDisturbed X86.isa (X86.safe L) (X86.onMem (scribble L b))) X86.unescape (0, t) (104 * src.length + 20) (fun u => UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.e 0) ∧ X86.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := x86 src unescapeTable len_unesc hn 0 src.length (by unfold maxInput at hn; omega) (fun _ => 0xAB) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (X86.unescape_changing c hn h2 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩

theorem arm32_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Arm32.isa.disturbed (Arm32.onMem (scribble L b))).Runs (Isa.okDisturbed Arm32.isa (Arm32.safe L) (Arm32.onMem (scribble L b))) Arm32.strict (0, t) (2 * changingSteps false src.length cap + 10) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ Arm32.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm32 src strictTable len_strict cap (8 * cap) hc (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, (Arm32.strict_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem arm32_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Arm32.isa.disturbed (Arm32.onMem (scribble L b))).Runs (Isa.okDisturbed Arm32.isa (Arm32.safe L) (Arm32.onMem (scribble L b))) Arm32.parse (0, t) (2 * parseSteps false src.length + 10) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ Arm32.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm32 src parseTable len_parse cap (8 * cap) hc (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, (Arm32.parse_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem arm32_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Arm32.isa.disturbed (Arm32.onMem (scribble L b))).Runs (Isa.okDisturbed Arm32.isa (Arm32.safe L) (Arm32.onMem (scribble L b))) Arm32.unescape (0, t) (208 * src.length + 16) (fun u => UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.r 0) ∧ Arm32.Saved t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := arm32 src unescapeTable len_unesc 0 src.length (by omega) (fun _ => 0xAB) (fun _ => 7) (fun _ => (9, 9))
  exact ⟨L, t, (Arm32.unescape_changing c (by unfold maxInput; omega) h2 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩

theorem wasm_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Wasm.isa.disturbed (Wasm.onMem (scribble L b))).Runs (Isa.okDisturbed Wasm.isa (Wasm.ok L) (Wasm.onMem (scribble L b))) Wasm.strict (0, t) (changingSteps true src.length cap + 6) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.l 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := wasm src strictTable cap (8 * cap) hc (fun _ => 0xAB) parseTable.length (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Wasm.strict_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => h.1⟩
theorem wasm_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Wasm.isa.disturbed (Wasm.onMem (scribble L b))).Runs (Isa.okDisturbed Wasm.isa (Wasm.ok L) (Wasm.onMem (scribble L b))) Wasm.parse (0, t) (parseSteps true src.length + 6) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.l 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := wasm src parseTable cap (8 * cap) hc (fun _ => 0xAB) 0 (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Wasm.parse_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => h.1⟩
theorem wasm_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (Wasm.isa.disturbed (Wasm.onMem (scribble L b))).Runs (Isa.okDisturbed Wasm.isa (Wasm.ok L) (Wasm.onMem (scribble L b))) Wasm.unescape (0, t) (104 * src.length + 9) (fun u => UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.l 0)) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := wasm src unescapeTable 0 src.length (by omega) (fun _ => 0xAB) (parseTable.length + strictTable.length) (by have := wasm_tables; omega) (fun _ => 7) (fun _ _ => 9)
  exact ⟨L, t, (Wasm.unescape_changing c (by unfold maxInput; omega) h2 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => h.1⟩

theorem i686_strict (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (X86_32.isa.disturbed (X86_32.onMem (scribble L b))).Runs (Isa.okDisturbed X86_32.isa (X86_32.safe L) (X86_32.onMem (scribble L b))) X86_32.strict (0, t) (5 * changingSteps false src.length cap + 19) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ X86_32.Saved 4 t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := i686 src strictTable len_strict cap (8 * cap) hc (fun _ => 0xAB) 4 (.inr rfl) (fun _ => 7) 9
  exact ⟨L, t, (X86_32.strict_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem i686_parse (src : List Byte) (hn : src.length ≤ maxInput) (cap : Nat) (hc : src.length + 8 * cap + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (X86_32.isa.disturbed (X86_32.onMem (scribble L b))).Runs (Isa.okDisturbed X86_32.isa (X86_32.safe L) (X86_32.onMem (scribble L b))) X86_32.parse (0, t) (5 * parseSteps false src.length + 19) (fun u => ParseInRange src.length cap u.2.mem L.out.base (u.2.r 0) ∧ X86_32.Saved 4 t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := i686 src parseTable len_parse cap (8 * cap) hc (fun _ => 0xAB) 4 (.inr rfl) (fun _ => 7) 9
  exact ⟨L, t, (X86_32.parse_changing c hn (by omega) h1 h2 h3 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩
theorem i686_unescape (src : List Byte) (hn : 2 * src.length + 0x10004 ≤ 2 ^ 32) (b : Nat → Byte) : ∃ L t,
    (X86_32.isa.disturbed (X86_32.onMem (scribble L b))).Runs (Isa.okDisturbed X86_32.isa (X86_32.safe L) (X86_32.onMem (scribble L b))) X86_32.unescape (0, t) (520 * src.length + 34) (fun u => UnescapeInRange src.length t.mem u.2.mem L.out.base (u.2.r 0) ∧ X86_32.Saved 3 t u.2) := by
  obtain ⟨L, t, c, h1, h2, h3, _⟩ := i686 src unescapeTable len_unesc 0 src.length (by omega) (fun _ => 0xAB) 3 (.inl rfl) (fun _ => 7) 9
  exact ⟨L, t, (X86_32.unescape_changing c (by unfold maxInput; omega) h2 (scribble_ok L b)).mono (Nat.le_refl _) fun u h => ⟨h.1, h.2.2⟩⟩

end Changing

end VJson.Satisfiable
