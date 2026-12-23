module
public import Proofs.Query.UnitCandidateScan
public import Proofs.Query.GlobalSiteChecked
public import Proofs.Sites.U14UnitVectors

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry header edge stride : Usize} {bound : Nat}

/-- The member's rank and the reachable sites select the same units on
both paths. The index starts after the last allocation of site discovery. -/
theorem CandidateHost.select_units (b : CandidateHost host m live word entry stride bound)
    (sites : SiteHost host m live word entry header edge)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    {d l : Usize} {units : alloc.vec.Vec (Usize × Usize × Usize)}
    (selected : CandidateRun ctx P A d l units)
    (space : defRowsFrom ctx.program.definitions.val 0 ≤ bound) :
    UnitBuffer.Blanket.candidates host state ctx d l ⦃ r =>
      WorldEnded m live prior _root_.id (ok (.Ok units,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨rank,edges,flags,first,seen,E,len,member,graph,marks,init,loopCall,-⟩ := selected
  have fit := site_edges_layout env.prog env.rep ann shape env.tables env.app sites.counting.small
    sites.headerBytes sites.edgeBytes
  rw [graph,spec_ok,← sites.counting.width] at fit
  obtain ⟨mid,status⟩ := checked_sites_of sites.counting sites.headers sites.rows sites.flags
    sites.headerBytes sites.edgeBytes here paid env.prog env.rep ann env.app shape env.tables graph marks
  unfold UnitBuffer.Blanket.candidates
  rw [member,bind_ok]
  rcases status with ⟨start,active,pass⟩ | ⟨start,denied⟩
  case inr =>
    simp only [start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit (reason := .Refused) denied rfl
  simp only [start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (b.scan active pass E flags.deref (by rw [deref_val,len]) space) ?_
  intro r result
  simp only [scan_units,Lemma_irEvalTableIndexBuffer.index,init,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,loopCall] at result
  exact WorldEnded.prepend result fit paid

end Lemma.Ir.Execution
