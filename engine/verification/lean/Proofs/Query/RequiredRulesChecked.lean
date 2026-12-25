module
public import Proofs.Query.RequiredInstances
public import Proofs.Query.RequiredLacking
public import Proofs.Query.SizeRequiredRule
public import Proofs.Query.StableWideRead

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure

variable {α β γ E : Type} {failure : storage.Stop → E}

theorem WorldEnded.outcome_pair
    {checked : Result (core.result.Result α E × β × γ × M)}
    {direct : Result (core.result.Result α E × β × γ × Unit)}
    {P : core.result.Result α E × β × γ × Unit → Prop}
    (call : checked ⦃ r => WorldEnded m live prior failure
      (do let (a,t,g,_) ← direct; ok (a,t,g)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄)
    (spec : direct ⦃ P ⦄) :
    ∃ writes, Addressable m.bits writes ∧ ∃ t g next,
      (∃ result, checked = ok (result,t,g,next) ∧ direct = ok (result,t,g,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ P (result,t,g,())) ∨
      ∃ reason, checked = ok (.Err (failure reason),t,g,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨⟨a,t,g,s⟩,run,writes,fits,out⟩ := spec_imp_exists call
  refine ⟨writes,fits,t,g,s,?_⟩
  rcases out with ⟨here,pass,same⟩ | ⟨reason,err,stop,_⟩
  · obtain ⟨⟨r,u,w,⟨⟩⟩,directRun,post⟩ := spec_imp_exists spec
    simp only [directRun,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact .inl ⟨_,run,directRun,here,pass,post⟩
  · change a = _ at err
    subst a
    exact .inr ⟨reason,run,stop⟩

abbrev RuleEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (RawRule Unit)) (r : RawRule M) :=
  WorldEnded m live prior Halt.Stop (do let u ← direct; ok (ruleResult u))
    (r.1,(ruleResult r).2,r.2.2.2.2.2)

/-- The only new record that a rule may request is the projected operand.
    The host must also have room to build a member frame for each instance. -/
def OperandCalls (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat)
    (z : Sizes) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  ∀ {w : Late.World} {p : eval.outcome.Place} {π : Place} {state : M} {prior : List Event},
    Stage (requestContext c dp) w → (w.cut ↔ dp.isSome = true) →
    Calm (requestContext c dp) (dp.getD 0) w (WorldEnsure.Done W ps) →
    Lemma.Size.Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S W heap ps →
    PlaceRep nodes heap p π → Late.MadeP w c.ann z.S π →
    live state prior → Passed m prior →
    W.try_record (query.world.RoundBuffer.Blanket host) heap p state ⦃ r =>
      WorldEnded m live prior id (W.record heap p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ∧
      (∀ a, r.1 = .Ok a → 4 * Lemma.Size.held r.2.1 r.2.2.1 ≤ bound) ⦄

end Lemma.Ir.Execution
