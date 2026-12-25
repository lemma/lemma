module
public import Proofs.Bounds.WideGuard
public import Proofs.Query.WideSplitRegion

/-! A widening restriction only registers unseeded rows. Every such
row is finished in the widening solver, even when a later pass adds
more causes of blockage to the seed predicate. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval PatternWitness.Work plan.occurrences.Direct.Insts

variable [DecidableEq Place] {c : Ctx} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {ps : List Place} {π g : Place} {es : List Entry}
  {ctx : context.Ctx} {memo : outcome.Memo} {root : outcome.Place} {cur : heap.Heap}
  {base : Place → Bool} {b : Bool} {flags seeds : Slice Bool}

theorem WideRows.restrict_blocked {seed : Place → Prop}
    (rows : WideRows c nodes W h ms ps) (input : QueryInputs ctx cur c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ ¬ rows.region.active q ∨ seed q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx cur memo seeds flags b () = ok (.Ok out,cur,()) ∧
      Decides es (SplitBlocked c.prog (fun q => ¬ rows.region.active q ∨ seed q)
        g (.decision b)) out := by
  have unseeded : ∀ q, HasEntry es q → base q = false → rows.region.active q := by
    intro q entry off
    by_contra outside
    have yes := (required q entry).mpr (.inl outside)
    simp [off] at yes
  exact direct_restricted_closure input (fun test aligned =>
    BlockedInputs.closure (aligned := test) ⟨input.total,required,aligned⟩) initial length marks
      (fun same i y key _ q => rows.index_space (same := same) (b := b) input unseeded i y key q)

theorem WideRows.restrict_wide
    (rows : WideRows c nodes W h ms ps) (input : QueryInputs ctx cur c memo es root π)
    (required : ∀ q, HasEntry es q →
      (base q = true ↔ ¬ rows.region.active q ∨ ¬ WideCan c c.ann q))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (length : flags.val.length = es.length)
    (marks : Aligned c.prog es g flags.val) :
    ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx cur memo seeds flags b () = ok (.Ok out,cur,()) ∧
      Decides es (fun q => rows.region.active q → WideSplit c c.ann g (.decision b) q) out := by
  obtain ⟨out,call,left,counts,correct⟩ :=
    rows.restrict_blocked (b := b) input required initial length marks
  refine ⟨out,call,left,counts,fun q entry => (correct q entry).trans ?_⟩
  constructor
  · intro hit inside
    exact (SplitBlocked.active_iff inside rows.closed).mp hit
  · intro hit
    by_cases inside : rows.region.active q
    · exact (SplitBlocked.active_iff inside rows.closed).mpr (hit inside)
    · exact .base (.inl inside)

end Lemma.Ir.Execution.Conditions
