module
public import Proofs.F1.ExactAmount

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem unitOut_eq (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (es : List Int) (d : Dimension)
    (xs : List Value) (hnames : names.length = es.length) :
    unitOut c Φ names es d xs = match qsOf xs names.length with
    | none => if xs.mapM numOf = none then symbolicAmount c Φ none es d xs else none
    | some qs =>
      match unitProduct 1 (qs.zip es) with
      | .ok p => some (.val (.amt p (.dimension d)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 xs)) := by
  unfold unitOut qsOf
  cases hm : xs.mapM numOf with
  | none => simp [hnames]
  | some qs =>
    simp only [Option.bind_some]
    split_ifs <;> first | contradiction | rfl

/-- The product of the sizes of units to their exponents, as an amount. -/
theorem unit_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 8 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value}
    {es : List Int} {d : Dimension} {names : List (Nat × Nat)}
    (hexps : exps.val.map (·.val) = es) (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hnames : names.length = es.length) (inputs : ScaleInputs xs es.length) :
    eval.units.unit_out ctx heap frame exps dim vs ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 7 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (unitOut c Φ names es d xs) ⦄ := by
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.unit_out
  rw [unitOut_eq _ _ _ _ _ _ hnames]
  have hl := Slice.len_val exps
  step with sizes_of_spec hvs (Slice.len exps) as ⟨o, ho⟩
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq : qsOf xs names.length with
  | none =>
    rw [hq] at ho
    cases o with
    | none =>
      obtain ⟨⟨out,w⟩,call,g,hr,_⟩ := s1_spec_exists
        (exact_amount_fallback hp hT hW hwf hsm hroom hfr hvs hdim
          (exps := exps) (hel.symm ▸ inputs) (n := none) (by simp))
      rw [call,spec_ok]
      refine ⟨g,?_⟩
      simpa only [hexps, Option.map_none] using hr
    | some _ => exact ho.elim
  | some qs =>
    rw [hq] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq
      have hqs := hqf
      obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_one_ok
      rw [hr1]
      simp only [bind_ok]
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [s1_deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      step with unit_product_spec (alloc.vec.Vec.deref sizes) exps qs es hsz hexps hqe r1 hr1v as ⟨pr, hpr⟩
      cases pr with
      | Done p1 =>
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hr1q] at hp1e
        have hmeas : HeapSpec.MeasDraftRep (.Dimension dim) (.dimension d) := hdim
        obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
          (.Dimension dim) _ (.dimension d) hwf (by omega) hp1v rfl hmeas)
        simp only at hg hrv
        simp only
        rw [HeapSpec.number_draft_eq, bind_ok, hint, hp1e]
        simp only [bind_ok]
        refine (spec_ok _).2 ?_
        exact ⟨hg.mono (by omega), OutcomeRep.val hrv⟩
      | Fails op =>
        rw [hr1q] at hpr
        rw [hpr]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op)
            (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise hp hT rfl hwf hW.1 (by omega) hsm hfr hreq
          (by simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens])
          as ⟨o2, heap2, h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, le_trans h3 (by omega), fun _ => h4⟩, h5⟩

end Lemma.Link.F1
