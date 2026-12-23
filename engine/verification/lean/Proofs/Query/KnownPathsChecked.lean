module
public import Proofs.Query.SuppliesChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {c : Ctx}
    {W : eval.query.world.World} {h : heap.Heap} {rv : Usize} {value : ReqVal}

/-- Resolve a supplied value without constructing instances. A tree size
failure precedes path collection and preserves the successful checks. -/
theorem StrictHost.known_paths (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : PathsSpec.PEnv W.ctx.program.exprs.nodes.val W.ctx h c)
    {pps : List Usize} (inv : PathsInv W.ctx h c W.paths pps)
    (rep : ReqValRep W.ctx.request.values.val h rv.val value)
    (supply : value.cost ≤ bound) (few : h.cells.val.length ≤ bound)
    (room : h.cells.val.length < Usize.max) (cells : (bound + 4) * 96 < 2 ^ (m.bits - 1)) :
    W.known_paths (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (context.SearchBuffer.Blanket host) h rv state ⦃ r =>
      WorldEnded m live prior id
        (do let (result,w,_) ← W.known_paths Lemma_irEvalPathsPathBuffer knownSlot
              amountDirect Lemma_irEvalContextSearchBuffer h rv ()
            ok (result,w)) r ⦄ := by
  have bytes : bound * 8 < 2 ^ (m.bits - 1) := by omega
  obtain ⟨decision,tree,fit⟩ := spec_imp_exists (tree_room_spec rep)
  obtain ⟨_,charge,t,run⟩ := b.tree_room width here paid rep supply tree
  have ax := charge.layout le_rfl bytes
  unfold eval.query.world.World.known_paths
  rcases run with ⟨checked,alive,passed⟩ | ⟨reason,checked,stop⟩
  case inr =>
    simp only [checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid ax stop rfl
  unfold request.Request.tree_room at tree
  obtain ⟨⟨_,⟨⟩⟩,check,eq⟩ := (bind_eq_ok ..).mp tree
  cases ok_injective eq
  simp only [checked,check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .granted ax alive passed rfl
  | Ok u =>
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨empty,new,base⟩ := KnownBase.new (c := c) (heap := h)
  obtain ⟨am,_,collect,_,_⟩ := try_amounts_ok rep fit
  have plain : W.ctx.request.amounts rv = ok am := by
    simp only [request.Request.amounts,collect,bind_ok,uncurry]
  obtain ⟨_,bill,t1,response⟩ := b.amount_ids width alive passed rep fit supply plain
  have ay := bill.layout le_rfl bytes
  simp only [new,bind_ok,paths.Paths.know_value]
  rcases response with ⟨ids,current,paid1⟩ | ⟨why,ids,stop⟩
  case inr =>
    simp only [ids,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .stopped passed ay stop rfl
  refine WorldEnded.after_writes ay passed ?_
  obtain ⟨_,charge,next,cache,more,walk⟩ := b.resolve_amounts current paid1
    env inv base room rep fit plain
  have az := charge.layout (work := bound + 1) (by omega) (by omega) (bits := m.bits)
  simp only [ids,core.result.Result.Insts.CoreOpsTry.branch,collect,bind_ok,uncurry]
  rcases walk with ⟨call,ordinary,_,ready,grants⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [call,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid1 az stop rfl
  unfold paths.Paths.know_amounts at ordinary
  obtain ⟨⟨out,dst,known,⟨⟩⟩,direct,tail⟩ := (bind_eq_ok ..).mp ordinary
  cases out with
  | Err => exact (ok_not_fail tail.symm).elim
  | Ok u =>
    cases ok_injective tail
    simp only [call,direct,uncurry,bind_ok,spec_ok]
    exact .granted az ready grants rfl

end Lemma.Ir.Execution
