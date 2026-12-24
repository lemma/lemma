module
public import Proofs.Query.GlobalSiteChecked
public import Proofs.Query.SiteRunHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry header edge : Usize}
/-- Graph traversal already has its target flags. The only required events
are the counts, headers and adjacency rows, without a new flag array. -/
theorem SiteHost.adjacency (b : SiteHost host m live word entry header edge)
    (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    {edges : EdgeTable} (graph : site_edges ctx = ok edges) :
    SiteEdges.Blanket.adjacency host state ctx ⦃ r =>
      WorldEnded m live prior id (ok (.Ok edges,())) (r.1,(),r.2) ⦄ := by
  have fit := site_edges_layout env.prog env.rep ann shape env.tables env.app b.counting.small
    b.headerBytes b.edgeBytes
  rw [graph,spec_ok,siteEvents, List.length_map, ← b.counting.width] at fit
  have heads : Addressable m.bits (freshEvents edges.val.length word.val ++
      tableEvents (edges.val.map fun row => row.val.length) id header.val edge.val) :=
    ⟨fun n h => fit.1 n (List.mem_append_left _ h),
      fun n h => fit.2 n (List.mem_append_left _ h)⟩
  obtain ⟨length,cs,next,⟨rows,active,pass⟩ | ⟨rows,denied⟩⟩ :=
    checked_site_rows b.counting b.headers b.rows b.headerBytes b.edgeBytes
      here paid env.prog env.rep ann shape env.tables env.app graph
  · simp only [SiteEdges.Blanket.adjacency,rows,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact WorldEnded.granted heads active pass rfl
  · simp only [SiteEdges.Blanket.adjacency,rows,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid heads (reason := .Refused) denied rfl

end Lemma.Ir.Execution
