module
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.KeyedRaiseAllR

/-! Package K2: `strict` of `engine/src/core/eval/outcomes.rs` for a heap that is not known to have the
room of `HeapRoom` (`PureEnvR`): it needs room for the cell of the violation that it may intern, and
adds at most that one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem pure_strict_r (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : PureEnvR ctx heap c)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os') :
    ∃ r heap', eval.outcomes.strict heap os = .ok (r, heap') ∧
      Lists.Grew ctx.program.exprs.nodes.val heap heap' 1 ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap') (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap' (some o) (Outcome.combined os') :=
  s1_spec_exists_pair (s1_strict henv.2.2.1 hroom os h)

end Lemma.Link
