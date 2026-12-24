module
public import Proofs.Bounds.CheckedAnswer

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.Machine Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {abi : DependencyAbi} {word : Usize}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {retained : Nat}

/-- A host may have denied storage on other histories. Only decisions
extending the caller's history are used to rule out a refusal. -/
theorem CheckedFrom.granted
    (checked : CheckedFrom b abi word state prior ctx h c retained)
    (grant : ∀ history bytes, prior <+: history → m.grants history bytes = true) :
    ∃ memo out next history, eval.try_total host ctx h state = ok (.Ok memo,out) ∧
      TotalResult ctx out c memo h ∧
      eval.total_with_host host ctx h state = ok (.Ok (memo,next),out) ∧
      prior <+: history ∧ live next history ∧ Passed m history ∧
      out.cells.val.length ≤ answerBound c + retained ∧
      ∃ entries, TotalLaw c entries ∧ ∀ pi π,
        PlaceRep ctx.program.exprs.nodes.val out pi π → HasEntry entries π →
        (mustBytesBound abi c π retained < 2 ^ (m.bits - 1) →
          ∃ keys heap last writes, eval.query.try_must host ctx out memo pi next = ok (.Ok keys,heap,last) ∧
            Addressable m.bits writes ∧ live last (history ++ writes) ∧ Passed m (history ++ writes) ∧
            MustGood c π heap keys) ∧
        (∀ {g : GraphAbi} {i : InferenceLayout}, GraphVectors b g → MeasureVectors b g i → i.Native →
          queryBytesBound abi g c π retained < 2 ^ (m.bits - 1) →
          ∃ keys heap last writes, eval.query.try_query host ctx out memo pi next = ok (.Ok keys,heap,last) ∧
            Addressable m.bits writes ∧ live last (history ++ writes) ∧ Passed m (history ++ writes) ∧
            QueryGood c π keys) ∧
        (∀ {entry : Usize}, QueryVector outcome.Explained host m live entry → entry.val ≤ 56 →
          replayBytesBound c retained < 2 ^ (m.bits - 1) →
          ∃ xs replay, eval.try_explain host ctx out memo pi next = ok (.Ok xs,replay) ∧
            HeapExtends out replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
            ExplanationOk host (m.after history) next (visitLive live history)
              word.val entry.val ctx c memo entries π replay xs) := by
  obtain ⟨⟨decision,out⟩,call,post⟩ := spec_imp_exists checked
  cases decision with
  | Err reason =>
    obtain ⟨_,xs,n,pre,denied⟩ := post
    exact absurd (grant xs n pre) (by simp [denied])
  | Ok memo =>
    obtain ⟨answer,next,history,run,pre,active,paid,cells,entries,law,access⟩ := post
    refine ⟨memo,out,next,history,call,answer,run,pre,active,paid,cells,entries,law,?_⟩
    intro pi π rep found
    obtain ⟨must,query,explain⟩ := access pi π rep found
    refine ⟨?_,?_,?_⟩
    · intro fit
      obtain ⟨⟨r,heap,last⟩,exec,writes,valid,ok | denied⟩ := spec_imp_exists (must fit)
      · obtain ⟨here,passed,keys,eq,good⟩ := ok
        change r = .Ok keys at eq
        exact ⟨keys,heap,last,writes,eq ▸ exec,valid,here,passed,good⟩
      · obtain ⟨_,_,before,n,_,_,no⟩ := denied
        exact absurd (grant _ n (pre.trans (List.prefix_append _ before))) (by simp [no])
    · intro g i graph measure native fit
      obtain ⟨⟨r,heap,last⟩,exec,writes,valid,ok | denied⟩ :=
        spec_imp_exists (query graph measure native fit)
      · obtain ⟨here,passed,keys,eq,good⟩ := ok
        change r = .Ok keys at eq
        exact ⟨keys,heap,last,writes,eq ▸ exec,valid,here,passed,good⟩
      · obtain ⟨_,_,before,n,_,_,no⟩ := denied
        exact absurd (grant _ n (pre.trans (List.prefix_append _ before))) (by simp [no])
    · intro entry output size fit
      obtain ⟨r,replay,exec,ext,wf,result⟩ := explain output size fit
      cases r with
      | Ok xs => exact ⟨xs,replay,exec,ext,wf,result⟩
      | Err reason =>
        obtain ⟨_,xs,n,prior',denied⟩ := result
        exact absurd (grant xs n (pre.trans prior')) (by simp [denied])

end Lemma.Ir.Execution
