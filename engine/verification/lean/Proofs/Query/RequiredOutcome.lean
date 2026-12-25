module
public import Proofs.Query.RequiredGet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M α β E : Type} {m : Machine} {live : M → List Event → Prop}
    {prior : List Event} {failure : storage.Stop → E}

/-- Compare the returned state with the state of the direct operation. In
    the denied branch the partially written state is discarded. -/
theorem WorldEnded.outcome
    {checked : Result (core.result.Result α E × β × M)}
    {direct : Result (core.result.Result α E × β × Unit)}
    {P : core.result.Result α E × β × Unit → Prop}
    (call : checked ⦃ r => WorldEnded m live prior failure
      (do let (a,t,_) ← direct; ok (a,t)) (r.1,r.2.1,r.2.2) ⦄)
    (spec : direct ⦃ P ⦄) :
    ∃ writes, Addressable m.bits writes ∧ ∃ t next,
      (∃ result, checked = ok (result,t,next) ∧ direct = ok (result,t,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ P (result,t,())) ∨
      ∃ reason, checked = ok (.Err (failure reason),t,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨⟨a,t,s⟩,run,writes,fits,out⟩ := spec_imp_exists call
  refine ⟨writes,fits,t,s,?_⟩
  rcases out with ⟨here,pass,same⟩ | ⟨reason,err,stop,_⟩
  · obtain ⟨⟨r,u,⟨⟩⟩,directRun,post⟩ := spec_imp_exists spec
    simp only [directRun,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    exact .inl ⟨_,run,directRun,here,pass,post⟩
  · change a = _ at err
    subst a
    exact .inr ⟨reason,run,stop⟩

end Lemma.Ir.Execution
