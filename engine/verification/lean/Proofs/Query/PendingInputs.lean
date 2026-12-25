module
public import Proofs.Query.RequiredMerge
public import Proofs.Query.ClosureChecked
public import Proofs.Query.FirstWay
public import Proofs.Query.ChoiceReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

theorem RecordHost.choice_inputs (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (R : Rest C ctx nodes c S W heap ps)
    (hi : ps[i.val]? = some π) (made : Late.MadeP (wide c) c.ann S π)
    (done : WorldEnsure.Done W ps π) (choice : OneChoice π)
    (space : 2 * held W heap ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ∃ reads, W.reads_of i = ok reads ∧ IdsMade c S ps (reads.items.val.map (·.val)) ∧
      W.try_reads_of (table.IndexBuffer.Blanket host) i state ⦃ r =>
        WorldEnded m live prior id (ok (.Ok reads,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨reads,run,rs,rep,lt,exactReads⟩ := spec_imp_exists (choice_reads R.rep hi done choice)
  refine ⟨reads,run,?_,?_⟩
  · intro j mem
    rw [rep.1] at mem
    have access := List.getElem?_eq_getElem (lt j mem)
    exact ⟨_,access,(Late.kept_of (stage_wide V.setup).fam.ranked V.table).read made
      ((Late.mayRead_whole _).mpr ((exactReads _).mpr ⟨_,access,mem⟩))⟩
  · obtain ⟨j,key,finished⟩ := done
    obtain rfl := RequiredLoop.idx_uniq R.rep.table.2.1 hi key
    have len := R.rep.table.1.length_eq
    unfold held at space
    have checked := b.merge.reads_of b.width R.rep.toWorldCore hi finished
      (bound := bound) (by omega) (by omega) layout.room
    have direct := direct_copy_result (call := W.try_reads_of QueryTable.directIds i ()) run
    rw [← direct]
    exact checked.ended layout.cells layout.start active pass

/-- Selection seeds an initially empty work queue after the place index
    has been allocated. In particular a refused queue write sees that index. -/
theorem RecordHost.selection_seed (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound) (positive : 0 < bound)
    (empty : IdSetRep mach.out.places []) (work : mach.work.val = [])
    (active : live state prior) (pass : Passed m prior) (k : Usize) :
    ∃ writes, Addressable m.bits writes ∧
      ((∃ dst mid next v,
        mach.out.places.try_insert (table.IndexBuffer.Blanket host) k state = ok (.Ok true,dst,mid) ∧
        plan.typing.Slot.Blanket.store host mid mach.work k = ok (.Ok (),next,v) ∧
        mach.out.places.insert k = ok (true,dst) ∧ mach.work.push k = ok v ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
       (∃ dst next reason, mach.out.places.try_insert (table.IndexBuffer.Blanket host) k state =
          ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason) ∨
       (∃ dst mid next reason,
        mach.out.places.try_insert (table.IndexBuffer.Blanket host) k state = ok (.Ok true,dst,mid) ∧
        plan.typing.Slot.Blanket.store host mid mach.work k = ok (.Err reason,next,mach.work) ∧
        GrowthStop m (prior ++ writes) reason)) := by
  have room := layout.room
  obtain ⟨xs,bill,mid,ans⟩ := b.merge.decision_insert b.width active pass empty
    (bound := bound) (by simpa) (by simp;omega) k
  rcases ans with ⟨added,dst,inserted,here,paid,direct⟩ | ⟨reason,dst,inserted,stop⟩
  case inr =>
    exact ⟨_,bill.layout layout.cells layout.start,.inr (.inl ⟨dst,mid,reason,inserted,stop⟩)⟩
  have ins := (post_spec (idSet_insert_spec empty k (by simp;omega))).out direct
  obtain rfl : added = true := by simpa using ins.1
  obtain ⟨ys,queue,last,out⟩ := b.merge.queue_after b.width bill here paid mach.work k
    (by simpa [work]) (by omega)
  refine ⟨_,queue.layout layout.cells layout.start,?_⟩
  rcases out with ⟨v,store,push,h,p⟩ | ⟨reason,store,stop⟩
  · exact .inl ⟨dst,mid,last,v,inserted,store,direct,push,h,p⟩
  · exact .inr (.inr ⟨dst,mid,last,reason,inserted,store,stop⟩)

end Lemma.Ir.Execution
