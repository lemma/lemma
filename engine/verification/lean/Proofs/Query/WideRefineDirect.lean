module
public import Proofs.Query.WideRefine
public import Proofs.Query.FieldFilter
public import Proofs.Query.PendingRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.conditions query.machine plan.occurrences.Direct.Insts
  ScalarSchedule CloseLoop

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {target : Usize} {pending : Option Requireds} {d : Region c} {a : Answers}
  {bits : alloc.vec.Vec Bool} {ids : Indices} {guards : List Place} {before : Closed}

theorem WideColumns.marks (built : WideColumns d es a bits) :
    FlagsFor (es.map Entry.place) bits.deref.val (wideBit d) := by
  rw [deref_val]
  exact built.blocked

theorem RefinedClosed.skip (inside : d.active π)
    (why : before.givens.val = [] ∨ ∀ {y}, d.active y → singleChoice y.expr = false) :
    RefinedClosed c π es before before :=
  why.elim RefinedClosed.empty (fun plain => .plain d inside plain)

abbrev pendingDirect (W : query.world.World) (h : heap.Heap) (memo : outcome.Memo) (target : Usize)
    (before : Closed) (pending : Option Requireds) :=
  query.machine.refine Lemma_irEvalQueryMachineRequiredBuffer (Lemma_irPlanPremisesTableBuffer _)
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) W h memo target (before,pending) ()

/-- Guard order may differ across storage implementations. The set of
eligible terminals determines the ordered vector of retained givens. -/
theorem WideRows.direct_filtered (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (inside : rows.region.active π) (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (enabled : shouldFilter W ms before) :
    ∃ out : alloc.vec.Vec GivenAt,
      directRefine W h memo target before ms = ok (.Ok {before with givens := out},h,()) ∧
      RefinedClosed c π es before {before with givens := out} ∧
      out.val = before.givens.val.filter fun g => decide
        (LabelPass c c.ann π {q | Repeated rows.region es q ∧ Terminal c.prog q} (fieldOf g)) := by
  rcases rows.direct_setup input target before with ⟨off,_⟩ | ⟨_,a,bits,ids,built,picked,run⟩
  · exact (off enabled).elim
  obtain ⟨guards,mapped⟩ := picked.mapped
  obtain ⟨out,okCall,eq⟩ := rows.direct_filter (ids := ids.deref) (seeds := bits.deref)
    inside input (fun q _ => wideBit_spec _ q) built.marks atTarget
    (by rw [deref_val]; exact mapped) before.givens
  refine ⟨out,?_,.filtered _ _ _ _ inside picked mapped eq,?_⟩
  · rw [run]
    unfold directFilter
    erw [okCall]
    simp only [afterFilter,uncurry,bind_ok]
  · rw [← picked.guard_set input.total mapped]
    exact eq

theorem direct_refine
    (retained : Retained W.ctx.program.exprs.nodes.val c π W h ps pending)
    (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π) (before : Closed) :
    ∃ after, pendingDirect W h memo target before pending = ok (.Ok after,h,()) ∧
      RefinedClosed c π es before after := by
  cases pending with
  | none => exact ⟨before,rfl,.inactive retained⟩
  | some ms =>
    obtain ⟨rows,inside⟩ := retained.rows
    rcases rows.direct_setup input target before with ⟨_,why,call⟩ | ⟨enabled,_⟩
    · exact ⟨before,call,.skip (d := rows.region) inside why⟩
    obtain ⟨out,call,valid,_⟩ := rows.direct_filtered inside input atTarget enabled
    exact ⟨_,call,valid⟩

end Lemma.Ir.Execution.Conditions
