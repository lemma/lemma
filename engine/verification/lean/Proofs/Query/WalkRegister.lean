module
public import Proofs.Query.WalkSegment
public import Proofs.Query.WalkAlong
public import Proofs.ExecutionPathCache

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec


/-- The path index and the walk vector grow in order. A failure of the
second reservation retains the first in the history. -/
theorem StrictHost.register_walk (b : StrictHost host m live)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (here : live state prior) (paid : Passed m prior)
    {keys : List Usize} (index : IxRep W.walk_index keys)
    (len : W.walks.val.length = keys.length) (few : keys.length < bound)
    (room : bound + 2 ≤ Usize.max) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {path k : Usize} (wk : eval.query.world.Walk) {ix : paths.PathIndex}
    (ins : W.walk_index.insert path 0#usize k = ok (true,ix))
    {dst : alloc.vec.Vec eval.query.world.Walk} (push : W.walks.push wk = ok dst) :
    ∃ writes, Addressable m.bits writes ∧ ∃ t,
      (paths.PathBuffer.Blanket.register host state W.walk_index path k =
        ok (.Ok true,t,ix) ∧ ∃ u,
          plan.typing.Slot.Blanket.store host t W.walks wk = ok (.Ok (),u,dst) ∧
          live u (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, GrowthStop m (prior ++ writes) reason ∧
        ((∃ other, paths.PathBuffer.Blanket.register host state W.walk_index path k =
          ok (.Err reason,t,other)) ∨
        (paths.PathBuffer.Blanket.register host state W.walk_index path k = ok (.Ok true,t,ix) ∧
          ∃ u other, plan.typing.Slot.Blanket.store host t W.walks wk = ok (.Err reason,u,other))) := by
  have ops := checkedIndex b prior bound slots size
  obtain ⟨⟨decision,t,other⟩,call,result⟩ := spec_imp_exists (ops.register state _ keys path k true ix
    ⟨[],.empty,by simpa using here,by simpa using paid⟩ index few ins)
  cases decision with
  | Err reason =>
    obtain ⟨writes,bill,stop⟩ := result
    exact ⟨_,bill.layout le_rfl cells,t,.inr ⟨reason,stop,.inl ⟨other,call⟩⟩⟩
  | Ok flag =>
  dsimp only at result
  obtain ⟨ready,rfl,rfl⟩ := result
  obtain ⟨⟨decision,u,out⟩,save,last⟩ := spec_imp_exists
    (ops.store t W.walks wk dst ready (by omega) (by omega) push)
  cases decision with
  | Err reason =>
    obtain ⟨writes,bill,stop⟩ := last
    exact ⟨_,bill.layout le_rfl cells,t,.inr ⟨reason,stop,.inr ⟨call,u,out,save⟩⟩⟩
  | Ok done =>
    dsimp only at last
    obtain ⟨⟨writes,bill,active,pass⟩,rfl⟩ := last
    exact ⟨_,bill.layout le_rfl cells,t,.inl ⟨call,u,save,active,pass⟩⟩

end Lemma.Ir.Execution
