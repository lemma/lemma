module
public import Proofs.Query.UnitDenseRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {state : M} {prior : List Event} {stride : Usize}

/-- Sequence checked producers whose successful results are fixed by the
direct run. The continuation must propagate a stop without another call. -/
theorem WorldEnded.stage {α β : Type}
    {run : Result (core.result.Result α storage.Stop × M)}
    {next : core.result.Result α storage.Stop × M → Result (core.result.Result β storage.Stop × M)}
    {first : Result (core.result.Result α storage.Stop × Unit)} {x : α}
    {direct : Result (core.result.Result β storage.Stop × Unit)}
    (paid : Passed m prior)
    (step : run ⦃ r => WorldEnded m live prior _root_.id first (r.1,(),r.2) ⦄)
    (value : first = ok (.Ok x,()))
    (fail : ∀ reason mid, next (.Err reason,mid) = ok (.Err reason,mid))
    (pass : ∀ mid history, live mid history → Passed m history →
      next (.Ok x,mid) ⦃ r => WorldEnded m live history _root_.id direct (r.1,(),r.2) ⦄) :
    Std.bind run next ⦃ r => WorldEnded m live prior _root_.id direct (r.1,(),r.2) ⦄ := by
  refine spec_bind step ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,passed,same⟩ | ⟨reason,rfl,stop,-⟩
  · rw [value] at same
    cases ok_injective same
    exact spec_mono (pass mid _ active passed) fun _ h => WorldEnded.prepend h ax paid
  · rw [fail,spec_ok]
    exact .stopped paid ax stop rfl

theorem dimension_buffer_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    {rp : ir.program.Program} {P : Program} (prog : ProgramRep rp P) (fit : P.Fits)
    (units : Slice (Usize × Usize × Usize))
    (room : units.val.length * layout.row.val < 2 ^ (m.bits - 1)) :
    unit_dimensions (UnitBuffer.Blanket host) rp units state ⦃ r =>
      WorldEnded m live prior _root_.id
        (unit_dimensions_loop Lemma_irEvalQueryGraphUnitBuffer rp units () (alloc.vec.Vec.new _) 0#usize)
        (r.1,(),r.2) ⦄ := by
  unfold unit_dimensions
  refine WorldEnded.stage paid (WorldEnded.reserve_row physical.dimensionRows physical.width here paid
    units.len (by simpa using room)) rfl (by
      intros
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact dimension_rows_checked physical native active pass prog fit units _ _ (by simp)

theorem target_buffer_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    (fresh : FreshHost (Usize × plan.measures.Wide) host m live stride)
    (dim : Slice (Usize × I64)) (room : dim.val.length * stride.val < 2 ^ (m.bits - 1)) :
    unit_target (UnitBuffer.Blanket host) dim state ⦃ r =>
      WorldEnded m live prior _root_.id
        (unit_target_loop Lemma_irEvalQueryGraphUnitBuffer dim () (alloc.vec.Vec.new _) 0#usize)
        (r.1,(),r.2) ⦄ := by
  unfold unit_target
  refine WorldEnded.stage paid (WorldEnded.reserve_row fresh physical.width here paid
    dim.len (by simpa using room)) rfl (by
      intros
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact target_terms_checked physical native active pass dim _ _ (by simp)

theorem vector_buffer_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    (fresh : FreshHost eval.query.hnf.Integer host m live stride)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live layout.row)
    (dims : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (columns : Slice Usize)
    (fit : ∀ w ∈ dims.val, CoefficientsFit w.deref)
    (room : columns.val.length * stride.val < 2 ^ (m.bits - 1))
    (bytes : dims.val.length * layout.row.val < 2 ^ (m.bits - 1)) :
    dense_units (UnitBuffer.Blanket host) dims columns state ⦃ r =>
      WorldEnded m live prior _root_.id
        (dense_units_loop Lemma_irEvalQueryGraphUnitBuffer dims columns () (alloc.vec.Vec.new _) 0#usize)
        (r.1,(),r.2) ⦄ := by
  unfold dense_units
  refine WorldEnded.stage paid (WorldEnded.reserve_row headers physical.width here paid
    dims.len (by simpa using bytes)) rfl (by
      intros
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact dense_rows_checked physical native fresh active pass dims columns fit room _ _ (by simp)

end Lemma.Ir.Execution
