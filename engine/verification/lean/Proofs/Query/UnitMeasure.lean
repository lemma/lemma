module
public import Proofs.Plan.MeasuresDimTop
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph Meas SC.DiscoveryWriter
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {state : M} {prior : List Event}

/-- Local inference reads fit the executing target. Their allocation
trace extends the query's history, even on a failed measure operation. -/
theorem WorldEnded.measure_read {α : Type} {run : ReadCall α} {x : α}
    (call : LocalRead run x) (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior) :
    run (plan.reports.ReportBuffer.Blanket host) state ⦃ r =>
      WorldEnded m live prior _root_.id (ok (.Ok x,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨requests,size,next,reply⟩ := call.observed physical (by simp) here paid
  have fits : Addressable m.bits requests := by
    rw [physical.width,show Usize.numBits = System.Platform.numBits by simp [Usize.numBits]]
    exact size.native rfl native
  rcases reply with ⟨done,active,pass⟩ | ⟨reason,denied,bytes,status⟩
  · dsimp only at done
    rw [done,spec_ok]
    exact .granted fits active pass rfl
  · dsimp only at denied
    rw [denied,spec_ok]
    apply WorldEnded.stopped paid fits (reason := reason) _ rfl
    rcases status with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem unit_dimension_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    {rp : ir.program.Program} {P : Program} (prog : ProgramRep rp P) (fit : P.Fits)
    (i : Usize) :
    UnitBuffer.Blanket.dimension host state rp i ⦃ r =>
      WorldEnded m live prior _root_.id (Lemma_irEvalQueryGraphUnitBuffer.dimension () rp i)
        (r.1,(),r.2) ⦄ := by
  have room : DimRoom P.measures.length := .of_room fit.2.2.1.2.1 (MeasureRoom.of_fits fit)
  obtain ⟨w,check,-⟩ := dim_wide_checked prog room fit.2.2.1.2.1 fit.2.2.1.2.2.1 i
  have direct := check.direct
  dsimp only [SC.directReports] at direct
  simp only [Lemma_irEvalQueryGraphUnitBuffer.dimension,plan.measures.dim_wide,direct,
    uncurry,bind_ok]
  exact WorldEnded.measure_read check physical native here paid

theorem unit_exponent_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    (i : I64) :
    UnitBuffer.Blanket.exponent host state i ⦃ r =>
      WorldEnded m live prior _root_.id (Lemma_irEvalQueryGraphUnitBuffer.exponent () i)
        (r.1,(),r.2) ⦄ := by
  obtain ⟨w,check,-⟩ := wide_of_checked i
  have direct := check.direct
  dsimp only [SC.directReports] at direct
  simp only [Lemma_irEvalQueryGraphUnitBuffer.exponent,plan.measures.wide_of,direct,
    uncurry,bind_ok]
  exact WorldEnded.measure_read check physical native here paid

end Lemma.Ir.Execution
