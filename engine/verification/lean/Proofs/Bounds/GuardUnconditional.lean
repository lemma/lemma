module
public import Proofs.Bounds.GuardUnconditionalIndex
public import Proofs.Bounds.GuardRestrict

/-! Completing the direct restriction pass requires no external work estimate.
Its space follows from a checked solver table and the program evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {base : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable [DecidableEq Place]

theorem direct_restricted_unconditional (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val)
    (small : ActiveRows region es) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo seeds flags b () = ok (.Ok out,h,()) ∧
      Decides es (fun x => region.split g b x k) out :=
  direct_restricted_rows input required initial length marks (fun same i y key _ q =>
    index_bound (same := same) (b := b) input required small i y key q)

end Lemma.Ir.Execution.Conditions
