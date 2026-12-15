module
public import Proofs.Steps.GivenCloseSupplied
public import Proofs.Steps.GrowPrim

/-! sl-run-16: the cells `supplied_out` (units.rs) adds, relative to the objects of its outcome
(`optObjs`): the amount it interns, or the raise of `withinExactLimit`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **`supplied_out` adds no cell besides the objects of its outcome.** -/
theorem supplied_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {frame : Usize} {Φ : Frame} {n : math.rationals.Rational} {nq : ℚ} {exps : Slice I64}
    {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value} {es : List Int}
    {d : Dimension} (hp : GvPure ctx heap c)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hn : Rational.Valid n) (hq : Rational.toQ n = nq) (hexps : exps.val.map (·.val) = es)
    (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hroom : heap.cells.val.length + 8 < Usize.max) (names : List (Nat × Nat))
    (hnames : names.length = es.length) :
    eval.units.supplied_out ctx heap frame n exps dim vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (Ir.suppliedOut c Φ names nq es d xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨hP, hW, hwf, hδ, hsm, hT⟩ := hp
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.supplied_out
  rw [suppliedOut_eq]
  have hl := Slice.len_val exps
  step with sizes_of_spec hvs (Slice.len exps) as ⟨o, ho⟩
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq' : qsOf xs names.length with
  | none =>
    rw [hq'] at ho
    cases o with
    | none =>
      simp only [spec_ok]
      exact fun S _ => grow_refl _ _ _
    | some _ => exact ho.elim
  | some qs =>
    rw [hq'] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      simp only [Option.bind_some]
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq'
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [s1_deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      step with gvc_supplied_product n (alloc.vec.Vec.deref sizes) exps qs es hn hsz hexps hqe as ⟨pr, hpr⟩
      cases pr with
      | Done p1 =>
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hq] at hp1e
        rw [hp1e]
        simp only
        by_cases hes : es = []
        · have hemp : exps.val = [] := by
            apply List.eq_nil_of_length_eq_zero
            have : es.length = 0 := by rw [hes]; rfl
            omega
          have hb : core.slice.Slice.is_empty exps = ok true := by
            simp [core.slice.Slice.is_empty, hemp]
          rw [hb]
          simp only [bind_ok, ↓reduceIte, hes]
          rw [HeapSpec.number_draft_eq]
          simp only [bind_ok, eval.heap.meas_draft]
          obtain ⟨i, heap1, hint, hi, hrv⟩ := s1_amount hwf (by omega) p1 .Ratio _ .ratio hp1v rfl trivial
          rw [hint]
          simp only [bind_ok, uncurry, spec_ok]
          intro S hS
          exact grow_of_interned hi (o := .val _) hrv (hS _ (by simp [optObjs, outObjs]))
        · have hne : ¬ exps.val = [] := by
            intro h; apply hes
            apply List.eq_nil_of_length_eq_zero
            have : exps.val.length = 0 := by rw [h]; rfl
            omega
          have hb : core.slice.Slice.is_empty exps = ok false := by
            simp [core.slice.Slice.is_empty, hne]
          rw [hb]
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hes]
          step with Lists.copy_dimension_spec dim as ⟨v, hv⟩
          have hmeas : HeapSpec.MeasDraftRep (eval.heap.MeasDraft.Dimension (alloc.vec.Vec.deref v))
              (.dimension d) := by
            show DimListRep (alloc.vec.Vec.deref v).val d
            rw [s1_deref_val, hv]; exact hdim
          rw [HeapSpec.number_draft_eq]
          simp only [bind_ok, eval.heap.meas_draft]
          obtain ⟨i, heap1, hint, hi, hrv⟩ := s1_amount hwf (by omega) p1
            (eval.heap.MeasDraft.Dimension (alloc.vec.Vec.deref v)) _ (.dimension d) hp1v rfl hmeas
          rw [hint]
          simp only [bind_ok, uncurry, spec_ok]
          intro S hS
          exact grow_of_interned hi (o := .val _) hrv (hS _ (by simp [optObjs, outObjs]))
      | Fails op =>
        rw [hq] at hpr
        rw [hpr]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op) (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise_grow hP hT rfl hwf hW.1 (by omega) hfr hreq as ⟨o2, heap2, hg⟩
        intro S hS
        exact hg S fun x hx => hS x (by simpa [optObjs, outObjs_raise] using hx)

end Lemma.Link
