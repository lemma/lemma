module
public import Proofs.F1.UnitOut
public import Proofs.Steps.GivenReadsPure

/-! `supplied_product` and `supplied_out` of `engine/src/core/eval/units.rs`
(`Ir.suppliedProduct`, `Ir.suppliedOut`), like `unit_out` of F1. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

open Classical in
theorem gvc_supplied_product (n : math.rationals.Rational) (sizes : Slice math.rationals.Rational)
    (exps : Slice I64) (qs : List ℚ) (ks : List Int) (hn : Rational.Valid n)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length) :
    eval.units.supplied_product n sizes exps ⦃ p =>
      match p with
      | .Done r => Rational.Valid r ∧ suppliedProduct (Rational.toQ n) (qs.zip ks) = .ok (Rational.toQ r)
      | .Fails op => suppliedProduct (Rational.toQ n) (qs.zip ks) = .error (opIr op, .beyondExact) ⦄ := by
  unfold eval.units.supplied_product
  obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_one_ok
  rw [hr1]
  simp only [bind_ok]
  step with unit_product_spec sizes exps qs ks hs he hlen r1 hr1v as ⟨pr, hpr⟩
  cases pr with
  | Done p1 =>
    obtain ⟨hp1v, hp1e⟩ := hpr
    rw [hr1q] at hp1e
    obtain ⟨e, he1, hex⟩ := rationals_multiply_ok hn hp1v
    dsimp only
    rw [he1]
    simp only [bind_ok]
    cases e with
    | Value x =>
      simp only [spec_ok]
      obtain ⟨hxv, hxq, hxf⟩ := hex
      refine ⟨hxv, ?_⟩
      unfold suppliedProduct
      rw [hp1e]
      simp only [hxf, ↓reduceIte]
      rw [hxq]
    | TooLarge =>
      simp only [spec_ok]
      unfold suppliedProduct
      rw [hp1e]
      have hex' : ¬ Fits (Rational.toQ n * Rational.toQ p1) := hex
      dsimp only
      simp only [hex', ↓reduceIte]
      rfl
  | Fails op =>
    rw [hr1q] at hpr
    simp only [spec_ok]
    unfold suppliedProduct
    rw [hpr]

theorem suppliedOut_eq (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (n : ℚ) (es : List Int)
    (d : Dimension) (xs : List Value) (hnames : names.length = es.length) :
    suppliedOut c Φ names n es d xs = match qsOf xs names.length with
    | none => if xs.mapM numOf = none then symbolicAmount c Φ (some n) es d xs else none
    | some qs =>
      match suppliedProduct n (qs.zip es) with
      | .ok p => some (.val (.amt p (if es = [] then .ratio else .dimension d)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 xs)) := by
  unfold suppliedOut qsOf
  cases hm : xs.mapM numOf with
  | none => simp [hnames]
  | some qs =>
    simp only [Option.bind_some]
    split_ifs <;> first | contradiction | rfl

theorem gvc_supplied_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {frame : Usize} {Φ : Frame} {n : math.rationals.Rational} {nq : ℚ} {exps : Slice I64}
    {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value} {es : List Int}
    {d : Dimension} (hp : GvPure ctx heap c)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hn : Rational.Valid n) (hq : Rational.toQ n = nq) (hexps : exps.val.map (·.val) = es)
    (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hroom : heap.cells.val.length + 8 < Usize.max) (names : List (Nat × Nat))
    (hnames : names.length = es.length) (inputs : ScaleInputs xs es.length) :
    eval.units.supplied_out ctx heap frame n exps dim vs ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 8 ∧
        CellsSmall r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1
          (Ir.suppliedOut c Φ names nq es d xs) ⦄ := by
  obtain ⟨hP, hW, hwf, hδ, hsm, hT⟩ := hp
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.supplied_out
  rw [suppliedOut_eq _ _ _ _ _ _ _ hnames]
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
      obtain ⟨⟨out,w⟩,call,g,hr,_⟩ := s1_spec_exists
        (exact_amount_fallback hP hT hW hwf hsm (by omega) hfr hvs hdim
          (exps := exps) (hel.symm ▸ inputs) (n := some n) (by simpa using hn))
      simp only [call,spec_ok]
      simp only [Option.map_some,hq,hexps] at hr
      exact ⟨g.1, le_trans g.2.2.1 (by omega),g.2.2.2 hsm,g.2.1,hr⟩
    | some _ => exact ho.elim
  | some qs =>
    rw [hq'] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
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
          obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
            eval.heap.MeasDraft.Ratio _ .ratio hwf (by omega) hp1v rfl trivial)
          simp only at hg hrv
          rw [hint]
          simp only [bind_ok, uncurry]
          refine (spec_ok _).2 ?_
          exact ⟨hg.1, by have := hg.2.2.1; simp only at this ⊢; omega, hg.2.2.2 hsm, hg.2.1, OutcomeRep.val hrv⟩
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
          obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
            (eval.heap.MeasDraft.Dimension (alloc.vec.Vec.deref v)) _ (.dimension d) hwf (by omega)
            hp1v rfl hmeas)
          simp only at hg hrv
          rw [hint]
          simp only [bind_ok, uncurry]
          refine (spec_ok _).2 ?_
          exact ⟨hg.1, by have := hg.2.2.1; simp only at this ⊢; omega, hg.2.2.2 hsm, hg.2.1, OutcomeRep.val hrv⟩
      | Fails op =>
        rw [hq] at hpr
        rw [hpr]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op) (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise hP hT rfl hwf hW.1 (by omega) hsm hfr hreq
          (by simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens])
          as ⟨o2, heap2, h1, h2, h3, h4, h5⟩
        exact ⟨h1, by omega, h4, h2, h5⟩

theorem gvSuppliedOut_proof : GvSuppliedOut := by
  intro ctx heap c frame Φ n nq exps dim vs xs es d hp hfr hn hq hexps hdim hvs hroom names hnames inputs
  obtain ⟨⟨r, heap'⟩, hr, hg⟩ := s1_spec_exists
    (gvc_supplied_out_spec hp hfr hn hq hexps hdim hvs hroom names hnames inputs)
  exact ⟨r, heap', hr, hg⟩

end Lemma.Link
