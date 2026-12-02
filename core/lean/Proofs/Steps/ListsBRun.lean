module
public import Proofs.Steps.ListsBEw

/-! Package S3 part B: what `step_elementwise` does, for the four kinds at once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

theorem lb_stepEnv_parts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    MemoRep ctx.program.exprs.nodes.val heap.cells.val memo es ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ WfExprs ctx.program.exprs.nodes.val :=
  ⟨hE.2.2.2.2.2.1, hE.2.1.2.2.1, hE.2.1.1⟩

theorem lb_pureEnv_self {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2⟩

theorem lb_ew_loop_spec (elements reads : alloc.vec.Vec eval.outcome.Place)
    (hcap : reads.val.length + elements.val.length ≤ Usize.max) :
    eval.steps_lists.step_elementwise_loop elements reads 0#usize ⦃ r =>
      r.val = reads.val ++ elements.val ⦄ := by
  unfold eval.steps_lists.step_elementwise_loop
  exact pushBody_loop_spec elements reads.val reads 0#usize (by simp) hcap (by simp)

/-- The rule of the four has no `Step` in any extension of the memo. -/
def EWNoStep (memo : Memo) (Φ : Frame) (e l body : Expr)
    (F : List Thunk → List Value → Option Outcome) : Prop :=
  ∀ (M' : Memo), (∀ x v, memo x = some v → M' x = some v) → ∀ rs' o',
    ¬ EWRule M' Φ e l body F rs' o'

/-- What the rule `step_elementwise` gives, when it does not panic. -/
def EWPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (memo : Memo)
    (Φ : Frame) (e l body : Expr) (F : List Thunk → List Value → Option Outcome)
    (r : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ WfHeap nodes r.2.cells.val ∧ CellsSmall r.2 ∧
  match r.1 with
  | .Need q => (∃ πq, PlaceRep nodes r.2.cells.val q πq) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 3 ∧
      ∀ πq, PlaceRep nodes r.2.cells.val q πq → ∀ (M' : Memo) rs' o',
        (∀ x v, memo x = some v → M' x = some v) → EWRule M' Φ e l body F rs' o' →
        ∃ pre post, rs' = pre ++ πq :: post ∧ memo πq = none ∧ ∀ r ∈ pre, memo r ≠ none
  | .Done rs o => ∃ rs' o', DoneRep nodes r.2.cells.val rs o rs' o' ∧
      EWRule memo Φ e l body F rs' o' ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
      2 * pairsMade memo rs' ⟨Φ, e⟩ o'

end Lemma.Link.Lists
