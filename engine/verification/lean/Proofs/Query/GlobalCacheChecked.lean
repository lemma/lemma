module
public import Proofs.Query.GlobalDirect

public import Proofs.Query.WalkFunding
public import Proofs.Machine.PlaceRoom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable TableSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride : Usize}
    {bound : Nat} {W : eval.query.world.World}

/-- Registering a global read set can fail while growing the index, copying
    the reads or publishing the copy. A refusal retains all preceding events. -/
theorem RecordHost.keep_globals (b : RecordHost host m live word entry place flag record slot)
    (sets : SlotsAt IdSet host m live stride)
    (layout : RecordLayout m place flag record slot bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    (d l : Usize) (out : IdSet) (reads : out.items.val.length ≤ bound)
    (wf : WfKeyTable W.globals) (keys : W.globals.entries.val.length < bound)
    (space : W.global_sets.val.length < bound) :
    W.try_keep_globals (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) d l out state ⦃ r =>
      WorldEnded m live prior id (WorldStorage.keepGlobals W d l out) r ⦄ := by
  obtain ⟨check,test,-⟩ := spec_imp_exists (Lemma.Machine.room_spec W.global_sets.len)
  unfold WorldStorage.keepGlobals eval.query.world.World.try_keep_globals
  simp only [test,bind_ok]
  cases check
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have room := layout.room
  obtain ⟨⟨added,t⟩,ins,-⟩ := spec_imp_exists
    (insert_spec' W.globals (d,l,0#usize) W.global_sets.len wf (fun _ => by omega))
  obtain ⟨xs,bill,mid,marked⟩ := b.merge.mark b.width here paid keys ins
  have cx := bill.layout layout.cells layout.start
  rcases marked with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
  obtain ⟨ys,charge,next,result⟩ := b.merge.decision_copy b.width active pass out reads room
  have cy := charge.layout layout.cells layout.start
  rcases result with ⟨s,copy,alive,passing,direct⟩ | ⟨reason,copy,stop⟩
  case inr =>
    simp only [table.IndexBuffer.Blanket.remember,call,copy,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) cx paid
  obtain ⟨zs,cz,last,storeResult⟩ := sets.write_bounded b.width alive passing s space room bytes
  rcases storeResult with ⟨dst,store,push,finalState,finalPass⟩ | ⟨reason,store,stop⟩
  · simp only [table.IndexBuffer.Blanket.remember,call,copy,store,
      Lemma_irEvalTableIndexBuffer.remember,ins,direct,Lemma_irPlanTypingSlot.store,push,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend
      (.granted cz finalState finalPass rfl) cy pass) cx paid
  · simp only [table.IndexBuffer.Blanket.remember,call,copy,store,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend
      (.stopped passing cz stop rfl) cy pass) cx paid

end Lemma.Ir.Execution
