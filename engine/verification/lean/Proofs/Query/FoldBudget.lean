module
public import Proofs.Query.FoldRun
public import Proofs.Query.SearchBudget
public import Proofs.Query.SizeAStepAt

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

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

private theorem operand_count (ctx : Ctx) (operands : foldOperands ctx π = some πs) :
    πs.length ≤ π.expr.parts.length + 1 := by
  obtain ⟨frame,e⟩ := π
  cases e <;> simp [foldOperands,Expr.parts] at operands ⊢
  all_goals first
    | subst πs; simp
    | rw [Option.bind_eq_some_iff] at operands; obtain ⟨d,_,eq⟩ := operands; simp at eq; obtain ⟨_,_,rfl⟩ := eq; simp

theorem StepAt.operand_bound {bits : Nat}
    (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (operands : foldOperands w.ctx π = some πs)
    (limits : SearchLimits w.ctx π bits word place dense witness h.cells.val.length 0 0 N L U) :
    πs.length ≤ 3 * U + 5 := by
  have count := operand_count w.ctx operands
  obtain ⟨d,Γ,a,occ⟩ := good_placeTyW H.place.good
  rcases occ_hasExpr occ.1 with found | ⟨m,u,eq⟩
  · have large := ((Program.largest_spec H.reps.env.rep.1.2.2.1).2.2 _ found).1
    have total := limits.program
    unfold planWork Program.size at total
    omega
  · rw [eq] at count
    simp only [Expr.parts,List.length_nil] at count
    omega

/-- All temporary indexes for a strict fold fit the step budget. The
value join pays only for cells in the heap returned by the search. -/
theorem StepAt.checked_fold {M : Type} {host : storage.Storage M}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {entry : Usize}
    (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (operands : foldOperands w.ctx π = some πs)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr)
    (limits : SearchLimits w.ctx π m.bits word place dense witness h.cells.val.length 0 0 N L U)
    (b : MergeHost host m live word entry) (slots : SlotsAt outcome.Place host m live place)
    (choices : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (entries : FreshHost outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (physical : ∀ state prior, live state prior → StepBuffers host m state prior)
    (retains : ∀ state prior next n writes, live state prior →
      StepAction host m state prior next π n writes none → Passed m (prior ++ writes) →
      live next (prior ++ writes)) :
    try_strict_fold (SearchBuffer.Blanket host) (SearchStep.Blanket host) ctx h rr loc fold state
      ⦃ StepEnded m live prior (fun z =>
        try_strict_fold plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
          plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep ctx h rr loc fold () =
          Result.ok (z.1,z.2,()) ∧ FoldPost ctx.program.exprs.nodes.val w gv R π πs fold.operands.val h z) ⦄ := by
  have cap := limits.capacity
  have size := limits.cells
  refine b.checked_fold (bound := 3 * U + 5) (U := U) slots choices strict entries width
    here paid H.reps H.place operands ho hvio ?_ physical retains ?_ limits.count
    size (by clear * - size; omega) limits.places
  · intro ht
    let P := foldSearchAt H.reps H.place operands ht
    have seen : Searched w w₀ A S π (modeOf' .Values) gv [] :=
      ⟨H.seen,(fun h => nomatch h),H.sets,by simp⟩
    obtain ⟨finite,cost⟩ := H.bounds.runs (seen.seen.made H.made) (fixed_trial P seen)
    have tree := (treeCost_le P seen finite).trans cost
    exact ⟨H.bounds.search_space P seen H.made limits,_,node_grow P seen,
      by change 3 * (h.cells.val.length + treeCost P.loop (nodeCost w₀.ctx π [])) ≤ _; omega⟩
  · exact H.operand_bound operands limits

end Lemma.Size
