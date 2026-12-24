module
public import Proofs.Query.GraphDescent

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat} {state : M} {prior : List Event}

/-- Root registration, ascent to the longest known prefix and descent
through its remaining segments all use the same host. -/
theorem GraphHost.after_path (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {c : Nat} (h : TrieRep heap g keys c)
    {path : Usize} {κ : Key} (hp : PathRep heap path.val κ)
    (space : heap.cells.val.length + c + κ.length + 2 ≤ bound) :
    GraphBuilder.try_after (graphOps host) (paths.PathBuffer.Blanket host) g heap path state ⦃ r =>
      WorldEnded m live prior id
        (do let (answer,dst,_) ← GraphBuilder.try_after directEdges Lemma_irEvalPathsPathBuffer
              g heap path ()
            ok (answer,dst)) r ⦄ := by
  have count := h.length_le
  obtain ⟨⟨added,pi⟩,ins,more,_,zero,_,rep,_⟩ := spec_imp_exists (h.root_spec hw)
  unfold GraphBuilder.try_after
  obtain ⟨xs,a,t,⟨write,h1,p1⟩ | ⟨reason,other,write,stop⟩⟩ :=
    cache.graph_register cells here paid h.ix (by omega) ins
  case inr =>
    simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  simp only [write,Lemma_irEvalPathsPathBuffer.register,ins,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  obtain ⟨⟨decision,u⟩,call,result⟩ := spec_imp_exists (ascend_spec
    (cachePaths cache (prior ++ xs) bound) (state := t)
    ⟨[],.empty,by simpa using h1,by simpa using p1⟩ hw
    (fun p => p ∈ more.map (·.1)) (fun p v => (p,v) ∈ more)
    (ix_get_map rep.ix) (List.mem_map.mpr ⟨_,zero,rfl⟩) path κ hp (by omega))
  cases decision with
  | Err reason =>
    obtain ⟨ys,bill,stop⟩ := result
    simp only [call,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (bill.layout le_rfl cells) stop rfl
  | Ok pair =>
    obtain ⟨x,steps⟩ := pair
    obtain ⟨⟨ys,bill,active,pass⟩,direct,way,_,p0,found,_,_⟩ := result
    simp only [call,direct,uncurry,bind_ok]
    refine WorldEnded.after_writes (bill.layout le_rfl cells) p1 ?_
    have length := rep.length_le
    have ns := rep.nodes_le
    have ps := rep.pats_le
    have es := rep.edges_le
    have valid := (rep.held _ found).2
    have short := way.1
    have last : (if g.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
    dsimp only at ns ps es valid short
    exact b.descend cache cells steps way steps.val.length { g with paths := pi } more x
      steps.len (by simp) le_rfl rep.tables rep.ix valid (by dsimp; omega) (by omega)
      (by dsimp; omega) (by dsimp; omega) active pass

end Lemma.Ir.Execution
