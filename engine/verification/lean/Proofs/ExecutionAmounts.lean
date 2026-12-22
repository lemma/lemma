module
public import Proofs.ExecutionAmountItem

/-! The shared buffer for supplied units. Every prefix holds at most
two IDs per visited item. The cost of the supplied value covers its
layout, including the first slot the host declines. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Cursor Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {limit : Nat} {rq : request.Request} {h : heap.Heap} {rv : ReqVal}
    {found out : alloc.vec.Vec Usize} {items : Slice Usize} {ys : List ReqVal}

private theorem StrictHost.amount_loop {state : M} {prior : List Event} {i : Usize}
    {found : alloc.vec.Vec Usize} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (reps : List.Forall₂ (ReqValRep rq.values.val h) (items.val.map (·.val)) ys)
    (fit : ys.length ≤ stepRoom) (small : 2 * ys.length ≤ limit)
    (prefixSize : found.val.length ≤ 2 * i.val)
    (call : rq.scan_items_loop amountDirect items found () i = ok (.Ok (),out,())) :
    AmountWrite m live prior limit out
      (rq.scan_items_loop (plan.typing.Slot.Blanket Usize host) items found state i) := by
  unfold request.Request.scan_items_loop at call ⊢
  rw [cursor_loop_eq] at call ⊢
  dsimp only at call ⊢
  rw [request.Request.scan_items_loop.body] at call ⊢
  by_cases lt : i < items.len
  case neg =>
    simp only [lt,ite_false,bind_ok] at call ⊢
    cases ok_injective call
    exact .unchanged here paid
  have inside : i.val < items.val.length := by simpa using lt
  have len : items.val.length = ys.length := by simpa using List.Forall₂.length_eq reps
  have atY : i.val < ys.length := by omega
  let id := items.val[i.val]
  have get : Slice.index_usize items i = ok id := slice_index_ok (List.getElem?_eq_getElem inside)
  have rep : ReqValRep rq.values.val h id.val ys[i.val] := by
    have := given_forall₂_getElem? reps i.val
    simp only [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some,
      List.getElem?_eq_getElem atY] at this
    exact this
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨mid,am,vs,row,added,_,_,count⟩ := amounts_of_item_spec found rep (by omega)
  obtain ⟨j,inc,step⟩ := usize_succ (k := i) (by scalar_tac)
  simp only [lt,ite_true,get,row,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc] at call
  obtain ⟨_,cost,next,run⟩ :=
    b.amount_item (limit := limit) width here paid rep (by omega) (by omega) row
  rcases run with ⟨checked,alive,pass⟩ | ⟨reason,ids,denied,stop⟩
  · have size : mid.val.length ≤ 2 * j.val := by rw [added,List.length_append]; omega
    simp only [lt,ite_true,get,checked,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc,bind_ok]
    exact AmountWrite.prepend cost (b.amount_loop width alive pass reps fit small size call)
  · refine ⟨_,cost,next,.inr ⟨reason,ids,?_,stop⟩⟩
    simp only [lt,ite_true,get,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,bind_ok]
termination_by items.val.length - i.val
decreasing_by omega

theorem StrictHost.amount_ids {state : M} {prior : List Event} {id : Usize}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : ReqValRep rq.values.val h id.val rv)
    (room : ReqStepRoom rv) (small : rv.cost ≤ limit)
    (ordinary : rq.amounts id = ok out) :
    ∃ writes, TreeWrites limit writes ∧ ∃ next,
      (rq.try_amounts (plan.typing.Slot.Blanket Usize host) id state = ok (.Ok out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, rq.try_amounts (plan.typing.Slot.Blanket Usize host) id state = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨f,vs,call,seen,meaning⟩ := try_amounts_ok rep room
  clear seen meaning
  unfold request.Request.amounts at ordinary
  rw [call] at ordinary
  simp only [bind_ok,uncurry] at ordinary
  cases ok_injective ordinary
  have positive := Lemma.Link.QueryWorld.cost_pos rv
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have empty : (alloc.vec.Vec.new Usize).val.length = 0 := rfl
  have keep := rep
  unfold request.Request.try_amounts at call ⊢
  cases rep with
  | list eq entries =>
    rename_i vi xs
    have vals : List.Forall₂ (ReqValRep rq.values.val h)
        ((alloc.vec.Vec.deref vi).val.map (·.val)) xs := by simpa [Lemma.Link.ids,alloc.vec.Vec.deref] using entries
    have fit : xs.length ≤ stepRoom := (room _ .refl).1
    obtain ⟨⟨r,am,u⟩,scan,status,_⟩ := spec_imp_exists (scan_items_spec vals fit)
    simp only at status
    subst r
    simp only [vec_index_ok eq,scan,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at call
    cases ok_injective call
    have bound : 2 * xs.length ≤ limit := by simp only [ReqVal.cost] at small; omega
    obtain ⟨_,cost,next,run⟩ := b.amount_loop (i := 0#usize) width here paid vals fit bound
      (by rw [empty]; omega) scan
    refine ⟨_,cost,next,?_⟩
    rcases run with ⟨success,alive,pass⟩ | ⟨reason,ids,denied,stop⟩
    · exact .inl ⟨by simp [vec_index_ok eq,request.Request.scan_items,success,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩
    · exact .inr ⟨reason,by simp [vec_index_ok eq,request.Request.scan_items,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩
  | bool eq | num eq _ _ | text eq _ | ratio eq _ _ | range eq _ _ | amount eq _ _ _ | rows eq _ =>
    obtain ⟨am,leftIds,ys,one,_,_,_,_⟩ :=
      amounts_of_item_spec (alloc.vec.Vec.new Usize) keep (by omega)
    simp only [vec_index_ok eq,one,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at call
    cases ok_injective call
    obtain ⟨_,cost,next,run⟩ := b.amount_item (limit := limit) width here paid keep
      (by omega) (by omega) one
    refine ⟨_,cost,next,?_⟩
    rcases run with ⟨success,alive,pass⟩ | ⟨reason,ids,denied,stop⟩
    · exact .inl ⟨by simp [vec_index_ok eq,success,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
        alive,pass⟩
    · exact .inr ⟨reason,by simp [vec_index_ok eq,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩

end Lemma.Ir.Execution
