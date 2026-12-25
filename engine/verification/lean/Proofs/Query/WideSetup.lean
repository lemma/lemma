module
public import Proofs.Query.WideSetupChoice

/-! The two storage implementations enter the same filter. A fast return
retains the original closed result and the reason it is sufficient. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine plan.occurrences.Direct.Insts QueryTable

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {M : Type}

abbrev RefineCall (M : Type) := Result (core.result.Result Closed storage.Stop × heap.Heap × M)
abbrev FilterCall (M : Type) := Result (core.result.Result (alloc.vec.Vec GivenAt) storage.Stop × heap.Heap × M)

/-- Reassemble the result with precisely the filtered givens. -/
def afterFilter (out : Closed) (call : FilterCall M) : RefineCall M := do
  let (r,g,t) ← call
  match r with
  | .Ok xs => ok (.Ok {out with givens := xs},g,t)
  | .Err reason => ok (.Err reason,g,t)

def shouldFilter (W : query.world.World) (ms : Requireds) (out : Closed) : Prop :=
  out.givens.is_empty = ok false ∧ has_choice W.ctx W.table.places.deref ms.made.deref = ok true

def WideSetup (W : query.world.World) (ms : Requireds) (d : Region c) (es : List Entry) (h : heap.Heap) (out : Closed)
    (state : M) (call : RefineCall M)
    (filter : Indices → alloc.vec.Vec Bool → FilterCall M) : Prop :=
  (¬ shouldFilter W ms out ∧ (out.givens.val = [] ∨ ∀ {y}, d.active y → singleChoice y.expr = false) ∧
    call = ok (.Ok out,h,state)) ∨
  shouldFilter W ms out ∧ ∃ a bits ids, WideColumns d es a bits ∧ Selected d es ids ∧
    call = afterFilter out (filter ids bits)

theorem WideRows.start (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (out : Closed) :
    out.givens.is_empty = ok true ∧ out.givens.val = [] ∨
    out.givens.is_empty = ok false ∧ ∃ b,
      has_choice W.ctx W.table.places.deref ms.made.deref = ok b ∧
      (b = false → ∀ {y}, rows.region.active y → singleChoice y.expr = false) := by
  by_cases empty : out.givens.val = []
  · exact .inl ⟨by simp [alloc.vec.Vec.is_empty,empty],empty⟩
  have slice {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice := Slice.ext _ _ (deref_val v)
  refine .inr ⟨by simp [alloc.vec.Vec.is_empty,empty],?_⟩
  rw [slice,slice]
  exact spec_imp_exists (rows.has_choice_spec (ctx := W.ctx))

abbrev directRefine (W : query.world.World) (h : heap.Heap) (memo : outcome.Memo) (target : Usize)
    (out : Closed) (ms : Requireds) :=
  query.machine.refine Lemma_irEvalQueryMachineRequiredBuffer (Lemma_irPlanPremisesTableBuffer _)
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) W h memo target (out,some ms) ()

abbrev directFilter (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo) (target : Usize)
    (out : Closed) (ids : Indices) (bits : alloc.vec.Vec Bool) :=
  query.conditions.filter Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) directIds
    ctx h ⟨memo,target,ids.deref⟩ bits.deref out.givens ()

theorem WideRows.direct_setup (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs W.ctx h c memo es root π) (target : Usize) (out : Closed) :
    WideSetup W ms rows.region es h out () (directRefine W h memo target out ms)
      (directFilter W.ctx h memo target out) := by
  unfold directRefine query.machine.refine
  dsimp only [uncurry]
  rcases rows.start out with ⟨empty,none⟩ | ⟨someGivens,b,test,plain⟩
  · exact .inl ⟨by simp [shouldFilter,empty],.inl none,by simp only [empty,bind_ok,↓reduceIte]⟩
  simp only [someGivens,test,bind_ok,↓reduceIte,Bool.false_eq_true]
  cases b
  · exact .inl ⟨by simp [shouldFilter,test],.inr (plain rfl),rfl⟩
  obtain ⟨a,bits,run,built⟩ := rows.direct_widening input
  obtain ⟨ids,pick,selected⟩ := direct_guards_rows input built.mapped built.current
    (rows.log_capacity input.total)
  refine .inr ⟨⟨someGivens,test⟩,a,bits,ids,built,selected,?_⟩
  have slice : ms.finished.deref = ms.finished.slice := Slice.ext _ _ (deref_val _)
  unfold directWidening at run
  simp only [↓reduceIte,slice]
  erw [run]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  erw [pick]
  simp only [uncurry,bind_ok,afterFilter,directFilter]
  congr 1
  funext ⟨r,g,t⟩
  cases r <;> simp only [uncurry,bind_ok,WorldId.from_err]

end Lemma.Ir.Execution.Conditions
