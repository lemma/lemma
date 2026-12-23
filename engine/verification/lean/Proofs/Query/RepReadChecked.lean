module
public import Proofs.Query.OperandScan
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

theorem RecordHost.rep_read (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) {p : outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes h p ρ) (few : ps.length < bound)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound) :
    W.rep (RecordBuffer.Blanket host) p state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRep W p) r ⦄ := by
  unfold eval.query.world.World.rep directRep
  refine spec_bind (b.checked_recall here paid A hp few layout (fun i => budget i _)) ?_
  rintro ⟨result,t,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  · cases result <;> simp only [same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok] <;> exact .granted ax active pass rfl
  · simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped paid ax stop rfl

end Lemma.Ir.Execution
