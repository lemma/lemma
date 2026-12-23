module
public import Proofs.Query.UnitMeasure
public import Proofs.Query.UnitSelection

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout}

/-- Each candidate adds one dimension to the reserved row buffer. -/
theorem dimension_rows_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    {rp : ir.program.Program} {P : Program} (prog : ProgramRep rp P) (fit : P.Fits)
    (units : Slice (Usize × Usize × Usize))
    (rows : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide))) (i : Usize)
    (len : rows.val.length = i.val) :
    unit_dimensions_loop (UnitBuffer.Blanket host) rp units state rows i ⦃ r =>
      WorldEnded m live prior _root_.id
        (unit_dimensions_loop Lemma_irEvalQueryGraphUnitBuffer rp units () rows i)
        (r.1,(),r.2) ⦄ := by
  unfold unit_dimensions_loop
  rw [loop.eq_1]
  conv in (loop _ ((),rows,i)) => rw [loop.eq_1]
  dsimp only
  rw [unit_dimensions_loop.body,unit_dimensions_loop.body]
  by_cases lt : i < Slice.len units
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < units.val.length := by scalar_tac
  have hn : units.val.length ≤ Usize.max := units.property
  obtain ⟨⟨a,b,c⟩,atRow⟩ : ∃ x, units.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  simp only [lt,ite_true,slice_at i atRow,bind_ok,uncurry_apply_pair,Std.bind_assoc]
  refine spec_bind (unit_dimension_checked physical native here paid prog fit b) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  have room : DimRoom P.measures.length := .of_room fit.2.2.1.2.1 (MeasureRoom.of_fits fit)
  obtain ⟨w,call,-⟩ := spec_imp_exists (dim_wide_proof prog room fit.2.2.1.2.1 fit.2.2.1.2.2.1 b)
  simp only [Lemma_irEvalQueryGraphUnitBuffer.dimension,call,bind_ok] at same
  cases ok_injective same
  obtain ⟨next,push,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec rows w (by omega))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [Lemma_irEvalQueryGraphUnitBuffer.dimension,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  refine spec_mono (dimension_rows_checked physical native active pass prog fit units next j ?_) ?_
  · simp [grown,len,hj]
  · exact fun _ h => WorldEnded.prepend h ax paid
termination_by units.val.length - i.val
decreasing_by omega

/-- Each term of the requested dimension becomes one wide coefficient. -/
theorem target_terms_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (terms : Slice (Usize × I64))
    (rows : alloc.vec.Vec (Usize × plan.measures.Wide)) (i : Usize)
    (len : rows.val.length = i.val) :
    unit_target_loop (UnitBuffer.Blanket host) terms state rows i ⦃ r =>
      WorldEnded m live prior _root_.id
        (unit_target_loop Lemma_irEvalQueryGraphUnitBuffer terms () rows i)
        (r.1,(),r.2) ⦄ := by
  unfold unit_target_loop
  rw [loop.eq_1]
  conv in (loop _ ((),rows,i)) => rw [loop.eq_1]
  dsimp only
  rw [unit_target_loop.body,unit_target_loop.body]
  by_cases lt : i < Slice.len terms
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < terms.val.length := by scalar_tac
  have hn : terms.val.length ≤ Usize.max := terms.property
  obtain ⟨⟨a,b⟩,atRow⟩ : ∃ x, terms.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  simp only [lt,ite_true,slice_at i atRow,bind_ok,uncurry_apply_pair,Std.bind_assoc]
  refine spec_bind (unit_exponent_checked physical native here paid b) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨w,call,-⟩ := spec_imp_exists (wide_of_proof b)
  simp only [Lemma_irEvalQueryGraphUnitBuffer.exponent,call,bind_ok] at same
  cases ok_injective same
  obtain ⟨next,push,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec rows (a,w) (by omega))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [Lemma_irEvalQueryGraphUnitBuffer.exponent,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  refine spec_mono (target_terms_checked physical native active pass terms next j ?_) ?_
  · simp [grown,len,hj]
  · exact fun _ h => WorldEnded.prepend h ax paid
termination_by terms.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
