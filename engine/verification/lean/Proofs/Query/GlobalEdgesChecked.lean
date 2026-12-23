module

public import Proofs.Query.GlobalMergeChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open QueryWorld (slice_index_usize_ok)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot : Usize} {bound : Nat} {ps : List Place}

/-- Marks are final before this scan. An unmarked edge makes no requests,
    and a marked edge can only add ids of the current place table. -/
theorem RecordHost.edge_reads {state : M} {prior : List Event}
    (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    (steps : Slice StepE) (wanted : Slice Bool) (out : IdSet) (i : Usize)
    (reads : ∀ e ∈ steps.val, ReadsOk ps e.2.2)
    (targets : ∀ e ∈ steps.val, e.2.1.val < wanted.val.length)
    (kept : ReadsOk ps out) (small : 2 * ps.length ≤ bound) (limit : ps.length ≤ heapRoom + 1) :
    try_step_reads_loop (table.IndexBuffer.Blanket host) steps wanted out state i ⦃ r =>
      WorldEnded m live prior id (do
        let (res,dst,_) ← try_step_reads_loop directIds steps wanted out () i
        ok (res,dst)) r ⦄ := by
  unfold try_step_reads_loop
  rw [loop.eq_1]
  conv in (loop _ (out,(),i)) => rw [loop.eq_1]
  simp only [try_step_reads_loop.body]
  by_cases lt : i < Slice.len steps
  case neg =>
    simp only [lt,ite_false,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < steps.val.length := by simpa using lt
  obtain ⟨⟨a,k,s⟩,pick⟩ : ∃ e, steps.val[i.val]? = some e := ⟨_,List.getElem?_eq_getElem hi⟩
  have member := List.mem_of_getElem? pick
  have hk : k.val < wanted.val.length := targets _ member
  obtain ⟨v,atKey⟩ : ∃ v, wanted.val[k.val]? = some v := ⟨_,List.getElem?_eq_getElem hk⟩
  have size := steps.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_usize_ok _ _ pick,uncurry,bind_ok,slice_index_usize_ok _ _ atKey]
  cases v
  · simp only [Bool.false_eq_true,ite_false,inc,bind_ok]
    exact b.edge_reads layout here paid steps wanted out j reads targets kept small limit
  obtain ⟨xs,cx,next,result⟩ := b.merge_reads layout here paid kept (reads _ member) small limit
  rcases result with ⟨changed,dst,call,active,pass,direct,valid⟩ | ⟨reason,dst,call,stop⟩
  · simp only [ite_true,call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine spec_mono (b.edge_reads layout active pass steps wanted dst j reads targets valid small limit) ?_
    exact fun _ h => WorldEnded.prepend h cx paid
  · simp only [ite_true,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact .stopped paid cx stop rfl
termination_by steps.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
