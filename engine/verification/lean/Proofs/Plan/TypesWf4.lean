module
public import Proofs.Plan.TypesWf3

/-! `Decide.elemWf` and `Decide.tyWf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_range_of_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {r : ir.syntax.RangeOf} {R : RangeOf} (hr : RangeOfRep r R) :
    plan.types.range_of_wf rp r ⦃ b => b = true ↔ R.WF P ⦄ := by
  cases r <;> cases R <;> simp only [RangeOfRep] at hr
  · simp [plan.types.range_of_wf, RangeOf.WF]
  · unfold plan.types.range_of_wf
    exact Tt_meas_wf hP hr

theorem Tt_part_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {r : ir.syntax.Part} {R : Part} (hr : PartRep r R) :
    plan.types.part_wf rp r ⦃ b => b = true ↔ R.WF P ⦄ := by
  cases r <;> cases R <;> simp only [PartRep] at hr
  · simp [plan.types.part_wf, Part.WF]
  · simp [plan.types.part_wf, Part.WF]
  · simp [plan.types.part_wf, Part.WF]
  · unfold plan.types.part_wf
    exact Tt_meas_wf hP hr

theorem Tt_key_part_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {r : ir.syntax.KeyPart} {R : KeyPart} (hr : KeyPartRep r R) :
    plan.types.key_part_wf rp r ⦃ b => b = true ↔ R.WF P ⦄ := by
  cases r <;> cases R <;> simp only [KeyPartRep] at hr
  · unfold plan.types.key_part_wf
    exact Tt_part_wf hP hr
  · rename_i h H
    unfold plan.types.key_part_wf
    cases h <;> cases H <;> simp only [PartRep] at hr <;> simp only [KeyPart.WF]
    · simp
    · simp
    · simp
    · exact Tt_meas_wf hP hr

theorem Tt_elem_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {d : Usize} {dl : Nat} (hd : NatRep d dl) {e : ir.syntax.Elem} {E : Elem} (he : ElemRep e E) :
    plan.types.elem_wf rp d e ⦃ b => b = true ↔ E.WF P dl ⦄ := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  · simp [plan.types.elem_wf, Elem.WF]
  · simp [plan.types.elem_wf, Elem.WF]
  · simp [plan.types.elem_wf, Elem.WF]
  · unfold plan.types.elem_wf
    exact Tt_meas_wf hP he
  · unfold plan.types.elem_wf
    exact Tt_range_of_wf hP he
  · rename_i s S
    unfold plan.types.elem_wf
    step as ⟨b, hb⟩
    by_cases hbe : b = true
    · have : s.val.length = 0 := by rw [hbe] at hb; simpa using hb.symm
      simp only [hbe, ↓reduceIte, spec_ok]
      have hS : S = ∅ := by
        rw [he.2.2]; simp [ids, List.length_eq_zero_iff.mp this]
      simp [Elem.WF, hS]
    · have hne : s.val.length ≠ 0 := by
        intro h0; apply hbe; rw [hb]; simpa using h0
      simp only [hbe]
      refine spec_mono (Tt_all_defined rp (alloc.vec.Vec.deref s)) ?_
      intro r hr
      rw [hr, Elem.WF, Tt_defs_len hP]
      have hne' : S.Nonempty := by
        rw [he.2.2]
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
        exact ⟨x.val, by simp only [ids, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩⟩
      simp only [hne', true_and]
      constructor
      · intro h x hx
        rw [he.2.2] at hx
        simp only [ids, List.mem_toFinset, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact h y (by simpa [alloc.vec.Vec.deref] using hy)
      · intro h x hx
        apply h x.val
        rw [he.2.2]
        simp only [ids, List.mem_toFinset, List.mem_map]
        exact ⟨x, by simpa [alloc.vec.Vec.deref] using hx, rfl⟩
  · rename_i a n
    unfold plan.types.elem_wf
    by_cases h1 : a = d
    · have hn : n = dl := by rw [← he.1, ← hd.1, h1]
      simp only [h1, ↓reduceIte, spec_ok, Elem.WF]
      rw [← Tt_defs_len hP]
      have hv := he.1
      simp only [decide_eq_true_eq, hn, true_and]
      constructor
      · intro h; have := h; scalar_tac
      · intro h; scalar_tac
    · have hn : ¬ n = dl := by
        intro h; apply h1; apply UScalar.eq_of_val_eq; rw [he.1, hd.1, h]
      simp only [h1, ↓reduceIte, spec_ok, Elem.WF]
      simp [hn]

theorem elemWf_proof : Decide.elemWf := by
  intro rp ra P A d e dl E hin hd he
  exact PremDecides_of_spec (Tt_elem_wf hin.1 hd he)

theorem Tt_lt_len_g {α : Type} {A : List α} {k : Nat} {y : α} (h : A[k]? = some y) :
    k < A.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem Tt_mem_dropLast {α : Type} (l : List α) (p : α) :
    p ∈ l.dropLast ↔ ∃ k, k + 1 < l.length ∧ l[k]? = some p := by
  rw [List.dropLast_eq_take, List.mem_iff_getElem?]
  simp only [List.getElem?_take]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    exact ⟨k, by omega, hk⟩
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨k, by simp [show k < l.length - 1 by omega, hk2]⟩

theorem Tt_keyed_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {ps : alloc.vec.Vec ir.syntax.KeyPart} {P' : List KeyPart}
    (h : List.Forall₂ KeyPartRep ps.val P') (ok1 : Bool) :
    plan.types.ty_wf_loop rp ps ok1 0#usize ⦃ r => r = true ↔
      (ok1 = true ∧ (∀ p ∈ P', p.WF P) ∧ ∀ p ∈ P'.dropLast, ¬ p.IsRange) ⦄ := by
  refine spec_mono (Tt_ty_wf_loop rp ps (fun kp => ∀ K, KeyPartRep kp K → K.WF P) ?_ ok1) ?_
  · intro kp hkp
    obtain ⟨k, hk⟩ := List.getElem_of_mem hkp
    obtain ⟨K, hK, hrep⟩ := Tt_F2_get' h k kp (by rw [List.getElem?_eq_getElem hk.1, hk.2])
    refine spec_mono (Tt_key_part_wf hP hrep) ?_
    intro b hb
    rw [hb]
    constructor
    · intro hw K' hK'
      have := (Lemma.Link.HeapSpec.key_part_inj hrep hK').mp rfl
      rw [← this]; exact hw
    · intro hw; exact hw K hrep
  · intro r hr
    rw [hr]
    apply and_congr_right'
    constructor
    · intro hall
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨k, hk⟩ := List.getElem_of_mem hp
        obtain ⟨r', hr', hrep⟩ := Lemma.Machine.scan_forall₂_get? h k p (by rw [List.getElem?_eq_getElem hk.1, hk.2])
        have hk' : k < ps.val.length := by
          have := Tt_lt_len_g hr'; simpa using this
        have := (hall k hk').1 p (by
          rw [List.getElem?_eq_getElem hk'] at hr'
          rw [Option.some.inj hr']; exact hrep)
        exact this
      · obtain ⟨k, hk1, hk2⟩ := (Tt_mem_dropLast _ _).mp hp
        obtain ⟨r', hr', hrep⟩ := Lemma.Machine.scan_forall₂_get? h k p hk2
        have hk' : k < ps.val.length := by have := Tt_lt_len_g hr'; simpa using this
        have hn := (hall k hk').2 (by have := h.length_eq; omega)
        rw [List.getElem?_eq_getElem hk'] at hr'
        rw [Option.some.inj hr'] at hn
        intro hrange
        apply hn
        cases r' <;> cases p <;> simp only [KeyPartRep] at hrep <;> simp_all [Tt_isRange, KeyPart.IsRange]
    · rintro ⟨h1, h2⟩ k hk
      obtain ⟨K, hK, hrep⟩ := Tt_F2_get' h k _ (List.getElem?_eq_getElem hk)
      refine ⟨fun K' hK' => ?_, fun hk1 hrange => ?_⟩
      · have := (Lemma.Link.HeapSpec.key_part_inj hrep hK').mp rfl
        rw [← this]; exact h1 K (List.mem_of_getElem? hK)
      · apply h2 K ((Tt_mem_dropLast _ _).mpr ⟨k, by have := h.length_eq; omega, hK⟩)
        cases hx : ps.val[k] <;> cases K <;> simp only [hx, KeyPartRep] at hrep <;>
          simp_all [Tt_isRange, KeyPart.IsRange]

end Lemma.Link
