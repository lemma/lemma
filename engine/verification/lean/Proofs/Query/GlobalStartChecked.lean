module
public import Proofs.Query.GlobalWalkChecked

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

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

variable {setSize edgeSize : Usize}

/-- The call from unit discovery starts with an empty edge and own-read buffer. -/
theorem WalkHost.global_walk (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt StepE host m live edgeSize)
    (setBytes : bound * setSize.val < 2 ^ (m.bits - 1))
    (edgeBytes : bound * edgeSize.val < 2 ^ (m.bits - 1))
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π)
    {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val) {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    (hg : globalChildren C units.val.length ≤ g)
    (capacity : C.walk + g ≤ bound) (allEdges : C.walk * g ≤ bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (R : Rest C ctx nodes c S W heap ps) (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (gw : GlobalWalk) (ix : Indexed gw.index gw.insts.val)
    (members : ∀ x ∈ gw.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
        InstanceRep nodes heap x.val I)
    (own : gw.own.val = []) (steps : gw.steps.val = [])
    (space : 18 * (owed c S P rt (fee + g) W heap ps + C.walk * g + 1) + 1 ≤ bound) :
    W.try_global_walk (RoundBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) heap units leads gw state ⦃ r =>
      WorldEnded m live prior _root_.id (do
        let (res,w,h,acc,_) ← W.try_global_walk Lemma_irEvalQueryWorldRoundBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) heap units leads gw ()
        ok (res,w,h,acc))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  exact b.global_queue layout sets edges setBytes edgeBytes V visit hm hnl hu hL hg capacity
    (by omega) here paid R hπ hpi gw 0#usize ix members (by simp [own]) (by simp [steps])
    (by simpa using space)

end Lemma.Ir.Execution
