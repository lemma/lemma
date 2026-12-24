module
public import Proofs.Query.WorldStart
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable eval.query.graph

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize}

/-- Each new graph allocates two lookup tables and the end-node index.
    A denied reservation stops before any subsequent index is requested. -/
theorem MergeHost.first_graph (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    GraphBuilder.try_new (table.IndexBuffer.Blanket host) state ⦃ r =>
      WorldEnded m live prior id (do let g ← GraphBuilder.new; ok (.Ok g,())) (r.1,(),r.2) ⦄ := by
  have cells : (0 + 1) * 96 < 2 ^ (m.bits - 1) := by omega
  unfold GraphBuilder.new GraphBuilder.try_new
  simp only [paths.PathIndex.new,bind_ok]
  obtain ⟨xs,a,t,⟨first,run,h1,p1,firstRun⟩ | ⟨reason,run,stop⟩⟩ :=
    b.world_index (bound := 0) width here paid
  case inr =>
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (a.layout cells start) stop rfl
  simp only [run,firstRun,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes (a.layout cells start) paid ?_
  obtain ⟨xs,a,t,⟨dst,run,h2,p2,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.world_index (bound := 0) width h1 p1
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (a.layout cells start) stop rfl
  rw [firstRun] at direct
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, and_true] at direct
  subst dst
  simp only [run,uncurry,bind_ok]
  refine WorldEnded.after_writes (a.layout cells start) p1 ?_
  have fits := (MergeWrites.start (bound := 0) b.wordSize).layout cells start
  obtain ⟨next,⟨dst,run,h3,p3,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.empty_decision width h2 p2
  case inr =>
    simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p2 fits stop rfl
  simp only [run,direct_new_ids,direct,uncurry,bind_ok,plan.types.copied,spec_ok]
  exact WorldEnded.granted fits h3 p3 rfl

/-- Ending a path uses exactly the reservations of its deduplicated node set. -/
theorem MergeHost.graph_end (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {bound : Nat}
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    {g : GraphBuilder} {ends : List Nat} (rep : IdSetRep g.ends ends)
    (few : ends.length < bound) (room : ends.length + 2 ≤ Usize.max)
    {node : Usize} (valid : node.val < g.nodes.val) :
    GraphBuilder.try_end (table.IndexBuffer.Blanket host) g node state ⦃ r =>
      WorldEnded m live prior id
        (do let (added,dst) ← GraphBuilder.end g node; ok (.Ok added,dst)) r ⦄ := by
  unfold GraphBuilder.end GraphBuilder.try_end
  simp only [(massert_ok (¬ node >= g.nodes)).mpr (by scalar_tac), bind_ok]
  obtain ⟨xs,a,t,⟨added,dst,run,h1,p1,direct⟩ | ⟨reason,dst,run,stop⟩⟩ :=
    b.decision_insert width here paid rep few room node
  · simp only [run,direct_insert_id,direct,uncurry,bind_ok,plan.types.copied,spec_ok]
    exact WorldEnded.granted (a.layout cells start) h1 p1 rfl
  · simp only [run,uncurry,bind_ok,spec_ok]
    exact WorldEnded.stopped paid (a.layout cells start) stop rfl

end Lemma.Ir.Execution
