module
public import Proofs.Query.SearchRangeFind

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch

open QueryAStep HeapSpec Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep

variable {c : Ctx} {L : Limits} {es E : List Entry} {π : Place}

/-- Junctions and predicate searches execute directly in the placed machine.
The remaining non-keyed operators share the concrete search dispatcher. -/
theorem step_ranges_except_keyed {ctx h m p s hv N cells}
    (admit : StepBuffers c.prog c.ann N cells) (request : c.RequestCostWithin cells)
    (env : StepEnv ctx h c L m es) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (has : HasEntry E π)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p π) (ranges : HeapRanges h)
    (keyed : ((∃ l, π.expr = .unique l) ∨ ∃ l, π.expr = .index l) → HeapRanges hv)
    (step : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ext : HeapExtends h hv) (wf : WfHeap ctx.program.exprs.nodes.val hv)
    (small : CellsSmall hv) (fit : hv.cells.val.length * (bCell / 2) ≤ AddressWidth.w32.roomLimit) :
    HeapRanges hv := by
  by_cases direct : ConcreteVisit π.expr
  · exact step_ranges_placed admit request env ans ref all sub has rep ranges direct step ext wf small fit
  have preserve := fun write : RangeWrites h hv =>
    write.preserve env.2.1.2.2.1 (Replay.wf_room wf) ranges
  have used := (Nat.mul_le_mul_left _ (show idBytes ≤ bCell / 2 by decide)).trans fit
  unfold eval.steps.step eval.steps.step_with_reads at step
  obtain ⟨node,index,step⟩ := (bind_eq_ok ..).mp step
  have atNode := QueryCanon.vec_index_eq_ok index
  have expr := rep.2
  generalize π.expr = x at expr direct keyed
  cases expr with
  | unique => exact keyed (.inl ⟨_,rfl⟩)
  | index => exact keyed (.inr ⟨_,rfl⟩)
  | and get _ | or get _ =>
    cases Option.some.inj (atNode.symm.trans get)
    exact preserve (RangeWrites.junctionAt step small used)
  | any get _ _ | all get _ _ =>
    cases Option.some.inj (atNode.symm.trans get)
    simp only [step_list_operator,index,bind_ok] at step
    exact preserve (RangeWrites.quantifier step small used)
  | find get _ _ =>
    cases Option.some.inj (atNode.symm.trans get)
    simp only [step_list_operator,index,bind_ok] at step
    exact preserve (RangeWrites.find step)
  | _ => exact False.elim (direct trivial)

end Lemma.Link.QuerySearch
