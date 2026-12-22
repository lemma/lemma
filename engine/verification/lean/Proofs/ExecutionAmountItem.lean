module
public import Proofs.ExecutionTreeWalk
public import Proofs.Machine.Amounts

/-! Gathering amount IDs into the buffer shared by the path walk and
read accounting. An item adds zero, one or two IDs. Equal endpoints
give two entries. A refusal keeps all prior growth requests. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Cursor Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {limit : Nat} {rq : request.Request} {h : heap.Heap} {rv : ReqVal}
    {state : M} {prior : List Event} {id : Usize} {found out : alloc.vec.Vec Usize}

def AmountWrite (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (limit : Nat) (out : alloc.vec.Vec Usize)
    (attempt : Result (core.result.Result Unit storage.Stop × alloc.vec.Vec Usize × M)) : Prop :=
  ∃ writes, TreeWrites limit writes ∧ ∃ next,
    (attempt = ok (.Ok (),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialIds, attempt = ok (.Err reason,partialIds,next) ∧
      GrowthStop m (prior ++ writes) reason

theorem AmountWrite.unchanged (here : live state prior) (paid : Passed m prior) :
    AmountWrite m live prior limit out (ok (.Ok (),out,state)) :=
  ⟨_,.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩

theorem AmountWrite.prepend {writes call} (cost : TreeWrites limit writes)
    (rest : AmountWrite m live (prior ++ writes) limit out call) :
    AmountWrite m live prior limit out call := by
  obtain ⟨_,tail,next,run⟩ := rest
  refine ⟨_,cost.append tail,next,?_⟩
  rwa [← List.append_assoc]

private theorem StrictHost.amount_push (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (fit : found.val.length < Usize.max) (small : found.val.length < limit)
    (call : (do
      let (r,t,f) ← amountDirect.store () found id
      ok (r,f,t)) = ok (.Ok (),out,())) :
    AmountWrite m live prior limit out (do
      let (r,t,f) ← plan.typing.Slot.Blanket.store host state found id
      ok (r,f,t)) := by
  obtain ⟨g,next,run⟩ := SlotsAt.write b.idSlots width here paid id fit
  refine ⟨_,TreeWrites.record (g := g) b.collect.wordSize small,next,?_⟩
  rcases run with ⟨dst,write,push,alive,pass⟩ | ⟨reason,refused,stop⟩
  · simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
      push,uncurry,bind_ok] at call
    cases ok_injective call
    exact .inl ⟨by simp [write,uncurry],alive,pass⟩
  · exact .inr ⟨reason,found,by simp [refused,uncurry],stop⟩

private theorem StrictHost.record_amount (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : ReqValRep rq.values.val h id.val rv)
    (fit : found.val.length < Usize.max) (small : found.val.length < limit)
    (call : rq.record_amount amountDirect id found () = ok (.Ok (),out,())) :
    AmountWrite m live prior limit out
      (rq.record_amount (plan.typing.Slot.Blanket Usize host) id found state) := by
  obtain ⟨node,get⟩ := reqValRep_node rep
  simp only [request.Request.record_amount,vec_index_ok get,bind_ok] at call ⊢
  cases node with
  | Amount _ _ => exact b.amount_push width here paid fit small call
  | _ =>
    cases ok_injective call
    exact .unchanged here paid

theorem StrictHost.amount_item (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : ReqValRep rq.values.val h id.val rv)
    (fit : found.val.length + 2 ≤ Usize.max) (small : found.val.length + 2 ≤ limit)
    (call : rq.amounts_of_item amountDirect id found () = ok (.Ok (),out,())) :
    AmountWrite m live prior limit out
      (rq.amounts_of_item (plan.typing.Slot.Blanket Usize host) id found state) := by
  unfold request.Request.amounts_of_item at call ⊢
  cases rep with
  | amount eq _ _ _ =>
    simp only [vec_index_ok eq,bind_ok] at call ⊢
    exact b.amount_push width here paid (by omega) (by omega) call
  | range eq first last =>
    simp only [vec_index_ok eq,bind_ok] at call ⊢
    obtain ⟨mid,am,ys,one,len,_,_,count⟩ := record_amount_ok found first (by omega)
    have size : mid.val.length ≤ found.val.length + 1 := by rw [len,List.length_append]; omega
    obtain ⟨_,cost,next,run⟩ :=
      b.record_amount (limit := limit) width here paid first (by omega) (by omega) one
    rcases run with ⟨checked,alive,pass⟩ | ⟨reason,row,denied,stop⟩
    · simp only [one,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at call
      simp only [checked,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      exact AmountWrite.prepend cost (b.record_amount width alive pass last (by omega) (by omega) call)
    · refine ⟨_,cost,next,.inr ⟨reason,row,?_,stop⟩⟩
      simp only [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok]
  | bool eq | num eq _ _ | text eq _ | ratio eq _ _ | list eq _ | rows eq _ =>
    simp only [vec_index_ok eq,bind_ok] at call ⊢
    cases ok_injective call
    exact .unchanged here paid

end Lemma.Ir.Execution
