module
public import Proofs.Query.WalkAppChecked
public import Proofs.Query.WalkWayWrites
public import Proofs.Query.WalkSteps
public import Proofs.Query.SizeWalk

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

/-- The distinct element types can have different spare capacity. -/
structure WalkHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry place flag record slot stride pair way : Usize) where
  records : RecordHost host m live word entry place flag record slot
  runtime : StrictHost host m live
  reached : SlotsAt eval.query.world.Reached host m live stride
  pairs : SlotsAt (Usize × Option outcome.Place) host m live pair
  ways : SlotsAt query.ways.Way host m live way

structure WalkLayout (m : Machine) (place flag record slot stride pair way : Usize)
    (bound : Nat) : Prop where
  arrays : RecordLayout m place flag record slot bound
  items : 65536 * 8 < 2 ^ (m.bits - 1)
  reached : bound * stride.val < 2 ^ (m.bits - 1)
  pairBytes : pair.val < 2 ^ (m.bits - 1)
  routes : bound * way.val < 2 ^ (m.bits - 1)

theorem WalkHost.child_state (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    {w : Late.World} (core : WorldCore nodes c w W heap ps)
    (small : held W heap < bound) {S : Place → Prop} {C : Instance → Place → Prop}
    {out : alloc.vec.Vec eval.query.world.Reached} (kids : Kids nodes heap ps S C out.val)
    (parent : Usize) :
    W.state_of (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      parent (alloc.vec.Vec.deref out) state ⦃ r => WorldEnded m live prior Halt.Stop (do
        let (decision,t,_) ← W.state_of directIds (Lemma_irPlanTypingSlot _) parent
          (alloc.vec.Vec.deref out) ()
        ok (decision,t)) r ⦄ := by
  unfold held at small
  rw [core.table.1.length_eq] at small
  refine b.records.merge.walk_state b.ways b.records.width here paid parent _ ?_
    (by omega) layout.arrays.room layout.routes layout.arrays.cells layout.arrays.start
  rw [deref_val]
  intro y hy
  obtain ⟨J,ρ,-,-,reads⟩ := kids.1 y hy
  exact reads.length.trans (by omega)

end Lemma.Ir.Execution
