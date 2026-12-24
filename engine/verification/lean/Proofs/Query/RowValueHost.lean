module
public import Proofs.Query.RowFactorHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}
open QueryWorld

/-- A list contributes its children in reverse stack order. A range stores its
upper endpoint first. Both operations preserve the exact prefix of grants. -/
theorem GraphHost.row_value (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length ≤ heapRoom) (space : heap.cells.val.length < bound)
    {ix : paths.PathIndex} {keys : List (Usize × Usize)} (index : IxMap ix keys)
    (held : ∀ q ∈ keys, ∃ k, PathRep heap q.1.val k)
    (out stack : alloc.vec.Vec Usize) (size : out.val.length ≤ keys.length)
    {vals : List request.ReqVal} {i : Nat} {rv : ReqVal} {value : request.ReqVal}
    (rep : ReqValRep vals heap i rv) (get : vals[i]? = some value)
    (budget : stack.val.length + rv.cost ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.try_row_value (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) value heap ix out stack state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,w,s,_) ← query.graph.try_row_value Lemma_irEvalPathsPathBuffer
              (Lemma_irPlanTypingSlot _) value heap ix out stack ()
            ok (a,t,w,s)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  cases rep with
  | @amount _ r v n fs h hv hq hf =>
    rw [h,Option.some.injEq] at get
    subst value
    unfold query.graph.try_row_value query.graph.try_factor_row_keys
    obtain ⟨⟨z,s,o,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.row_factors cache cells hw hroom space v.deref (Fs := fs)
        (by simpa using hf) v.val.length ix keys out 0#usize (by simp) index held size here paid)
    case inr =>
      change z = .Err reason at eq
      subst z
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨u,sn,dst,⟨⟩⟩,direct,hu,-⟩ := spec_imp_exists
      (factor_row_keys_spec hw v.deref (Fs := fs) (by simpa using hf) index held out size hroom)
    change u = .Ok () at hu
    subst u
    unfold query.graph.try_factor_row_keys at direct
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact .granted a h1 p1 rfl
  | @list _ v items h hi =>
    rw [h,Option.some.injEq] at get
    subst value
    have length := hi.length_eq
    simp only [ids,List.length_map] at length
    simp only [ReqVal.cost] at budget
    unfold query.graph.try_row_value query.graph.try_push_items_back
    obtain ⟨⟨z,w,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.row_items v.deref v.val.length stack v.deref.len (by simp)
        (by simp) (by omega) here paid)
    case inr =>
      change z = .Err reason at eq
      subst z
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨u,dst,⟨⟩⟩,direct,-⟩ := spec_imp_exists (push_items_back_spec stack v.deref)
    unfold query.graph.try_push_items_back at direct
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    cases u <;>
      simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok] <;> exact .granted a h1 p1 rfl
  | @range _ lo hi x y h _ _ =>
    rw [h,Option.some.injEq] at get
    subst value
    simp only [ReqVal.cost] at budget
    obtain ⟨r,check,-⟩ := spec_imp_exists (Lemma.Machine.room_spec stack.len)
    simp only [query.graph.try_row_value,check,bind_ok]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      obtain ⟨xs,a,t,⟨v,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
        SlotsAt.write_bounded b.merge.ids b.width here paid (v := stack) hi (by omega) b.room b.word_bytes
      case inr =>
        simp only [save,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.stopped paid a stop rfl
      simp only [save,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
      refine WorldEnded.after_writes a paid ?_
      have room := b.room
      obtain ⟨w,save1,wv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack hi (by omega))
      rw [push,ok.injEq] at save1
      subst w
      obtain ⟨ys,fit,u,⟨dst,write,put,h2,p2⟩ | ⟨reason,write,stop⟩⟩ :=
        SlotsAt.write_bounded b.merge.ids b.width h1 p1 (v := v) lo
          (by rw [wv,List.length_append,List.length_singleton]; omega) room b.word_bytes
      case inr =>
        simp only [write,uncurry,bind_ok,WorldId.from_err,spec_ok]
        exact WorldEnded.stopped p1 fit stop rfl
      simp only [write,put,uncurry,bind_ok,spec_ok]
      exact .granted fit h2 p2 rfl
  | bool h | text h | ratio h | rows h | num h =>
    rw [h,Option.some.injEq] at get
    subst value
    simp only [query.graph.try_row_value,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl

end Lemma.Ir.Execution
