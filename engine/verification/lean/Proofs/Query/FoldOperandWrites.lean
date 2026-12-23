module
public import Proofs.Query.FoldOperands
public import Proofs.Query.FoldBudget
public import Proofs.ExecutionUnitColumns

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch QueryAStep eval.query.astep Lemma.Ir.AbsStep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    {ctx : context.Ctx} {rr : ReadReps} {w : Late.World} {h : heap.Heap} {A : Annotations}
    {ps πs : List Place} {R : Place → ARec} {π : Place} {loc : outcome.Place}

/-- One reservation covers the ordered operands, including duplicates.
The resulting vector is also the one consumed by the ordinary rule. -/
theorem checked_operands (fresh : FreshHost outcome.Place host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (P : RepsAt w A ⟨ctx,rr⟩ h ps R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val h loc π)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[loc.expr.val]? = some n)
    (hfo : foldOperands w.ctx π = some πs) :
    let events := prior ++ freshEvents πs.length stride.val
    let call := try_fold_operands (plan.premises.TableBuffer.Blanket outcome.Place host)
      ctx h loc n state
    ∃ next, (∃ ops, call = ok (.Ok (some ops),next) ∧ live next events ∧ Passed m events ∧
        ops.val.length = πs.length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) ops.val πs ∧
        try_fold_operands
          (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer outcome.Place)
          ctx h loc n () = ok (.Ok (some ops),())) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m events reason := by
  obtain ⟨src,len,source,post⟩ := fold_source P Q hn hfo
  obtain ⟨ops,places,rep⟩ := spec_imp_exists post
  obtain ⟨next,run⟩ := fresh_column fresh width here paid (Slice.len src)
  have size : (Slice.len src).val = πs.length := by simpa using len
  rw [size] at run
  dsimp only
  rw [source]
  unfold fold_places
  rcases run with ⟨call,active,grants⟩ | ⟨reason,call,stop⟩
  · refine ⟨next,.inl ⟨ops,?_,active,grants,rep.length_eq,rep,?_⟩⟩
    · unfold reads.places_of at places
      simp only [call,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,places]
    · rw [source,direct_fold_places,places,bind_ok]
  · refine ⟨next,.inr ⟨reason,?_,stop⟩⟩
    simp [call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {πs : List Place} {fold : Fold}
    {N W L C U : Nat} {m : Lemma.Ir.Execution.Machine}
    {word place dense witness : Usize}

open Classical

open Aeneas.Std.Result Lemma.Link.HeapSpec

/-- The selected operands cost one fresh vector. Its allocation precedes
every search and join, including the first reservation that can be denied. -/
theorem StepAt.checked_fold_node {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {entry : Usize}
    (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (operands : foldOperands w.ctx π = some πs)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[loc.expr.val]? = some n)
    (fresh : FreshHost outcome.Place host m live place)
    (limits : SearchLimits w.ctx π m.bits word place dense witness h.cells.val.length 0 0 N L U)
    (b : MergeHost host m live word entry) (slots : SlotsAt outcome.Place host m live place)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next π n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    let call := try_fold_operands (plan.premises.TableBuffer.Blanket outcome.Place host)
      ctx h loc n state
    ∃ next, (∃ ops, call = ok (.Ok (some ops),next) ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) ops.val πs ∧
        try_fold_operands (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer outcome.Place)
          ctx h loc n () = ok (.Ok (some ops),()) ∧
        try_strict_fold (SearchBuffer.Blanket host) (SearchStep.Blanket host) ctx h rr loc
          ⟨ops,foldViolate π.expr⟩ next
          ⦃ StepEnded m live prior (fun z =>
        try_strict_fold plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
          plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep ctx h rr loc ⟨ops,foldViolate π.expr⟩ () =
          ok (z.1,z.2,()) ∧ FoldPost ctx.program.exprs.nodes.val w gv R π πs ops.val h z) ⦄) ∨
      ∃ reason, call = ok (.Err reason,next) ∧
        StepEnded m live prior (fun _ => False) (.Err (.Stop reason),h,next) := by
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right place.val
    (H.operand_bound operands limits)) limits.places
  have space : Addressable m.bits (freshEvents πs.length place.val) := by
    by_cases zero : πs.length = 0 <;> simp [Addressable,freshEvents,zero,fit]
  obtain ⟨next,run⟩ := checked_operands fresh width here paid H.reps H.place hn operands
  refine ⟨next,?_⟩
  rcases run with ⟨ops,call,active,grants,_,rep,plain⟩ | ⟨reason,call,stop⟩
  · refine .inl ⟨ops,call,rep,plain,?_⟩
    exact spec_mono (H.checked_fold (fold := ⟨ops,foldViolate π.expr⟩) operands rep rfl
      limits b slots choices strict entries width active grants physical retains)
      fun _ done => StepEnded.prepend done space paid
  · exact .inr ⟨reason,call,_,space,.inr ⟨reason,rfl,stop,stop.denied paid space⟩⟩

end Lemma.Size
