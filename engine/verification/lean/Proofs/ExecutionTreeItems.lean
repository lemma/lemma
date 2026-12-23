module
public import Proofs.ExecutionTree
public import Proofs.Machine.TreeRoom

/-! Each item gets one slot on the pending stack. An early index failure
leaves the preceding writes in the history. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Cursor Lemma.Machine
open Lemma.Link.Encode (directSearch)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {limit : Nat} {items : Slice Usize} {result : core.result.Result Unit storage.Stop} {out : stacks.IdStack}

theorem StrictHost.tree_items {state : M} {prior : List Event} {i : Usize} {w : stacks.IdStack}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (active : IdStackOk w (heapRoom + 2))
    (few : w.top.val + (items.val.length - i.val) ≤ limit)
    (ordinary : request.push_items_loop directSearch w items () i = ok (result,out,())) :
    ∃ writes, TreeWrites limit writes ∧ ∃ next,
      (request.push_items_loop (context.SearchBuffer.Blanket host) w items state i =
        ok (result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason t, request.push_items_loop (context.SearchBuffer.Blanket host) w items state i =
        ok (.Err reason,t,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold request.push_items_loop at ordinary ⊢
  rw [cursor_loop_eq] at ordinary ⊢
  dsimp only at ordinary ⊢
  rw [request.push_items_loop.body] at ordinary ⊢
  by_cases lt : i < items.len
  case neg =>
    simp only [lt,ite_false,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨_,.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  have inside : i.val < items.val.length := by simpa using lt
  obtain ⟨decision,room,status⟩ := spec_imp_exists (room_spec w.top)
  simp only [lt,ite_true,stacks.IdStack.len,room,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
  cases decision with
  | Err reason =>
    simp only [Lemma.Link.WorldId.from_err,bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨_,.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | Ok u =>
    have bound : w.top.val ≤ heapRoom := status
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    let id := items.val[i.val]
    have row : Slice.index_usize items i = ok id := slice_index_ok (List.getElem?_eq_getElem inside)
    obtain ⟨after,push,active',top,_⟩ := spec_imp_exists
      (idstack_push_fits w (heapRoom + 2) id active (by omega) (by omega))
    obtain ⟨j,inc,step⟩ := usize_succ (k := i) (by scalar_tac)
    simp only [row,bind_ok,Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,
      push,uncurry,inc] at ordinary
    obtain ⟨writes,charge,t,run⟩ :=
      b.tree_push (limit := limit) width here paid active (by omega) push
    rcases run with ⟨call,alive,pass⟩ | ⟨reason,call,stop⟩
    · obtain ⟨_,tail,next,res⟩ := b.tree_items (i := j) width alive pass active' (by omega) ordinary
      refine ⟨_,charge.append tail,next,?_⟩
      simp only [row,bind_ok,call,uncurry,inc,
        ← List.append_assoc]
      exact res
    · refine ⟨_,charge,t,.inr ⟨reason,w,?_,stop⟩⟩
      simp only [row,call,uncurry,Lemma.Link.WorldId.from_err,bind_ok]
termination_by items.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
