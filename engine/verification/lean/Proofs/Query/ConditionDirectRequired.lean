module
public import Proofs.Query.ConditionDirectPass

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable [DecidableEq Place] {stride bit target : Usize} {ids : Slice Usize}

open plan.occurrences.Direct.Insts

omit [DecidableEq Place] in
theorem direct_guard_loop {i : Usize} {found : Bool} {gs : List Place} {goal : Prop}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (remaining : Row (es.map Entry.place) (ids.val.drop i.val) gs)
    (invariant : goal ↔ found = true ∨ ∃ g ∈ gs, Joint c π k g)
    (steps : Runs region ctx h memo es seeds k) :
    ∃ b, mandatory_loop Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ctx.program ctx.annotations ctx.tables ctx.request h memo seeds target ids () found i =
      ok (.Ok b,h,()) ∧ (b = true ↔ goal) := by
  unfold mandatory_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases yes : found = true
  · simp only [mandatory_loop.body,yes,↓reduceIte,bind_ok]
    exact ⟨_,rfl,iff_of_true rfl (invariant.mpr (.inl yes))⟩
  simp only [mandatory_loop.body,Bool.eq_false_iff.mpr yes,Bool.false_eq_true,↓reduceIte]
  by_cases lt : i.val < ids.val.length
  case neg =>
    have done : ¬ i < ids.len := by simpa using lt
    have empty := remaining.length_eq
    have nil : gs = [] := List.length_eq_zero_iff.mp (by rw [← empty,List.length_drop]; omega)
    simp only [done,↓reduceIte,bind_ok]
    exact ⟨_,rfl,by simpa [nil,yes] using invariant.symm⟩
  have more : i < ids.len := by simpa using lt
  have cap := ids.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  rw [List.drop_eq_getElem_cons lt] at remaining
  cases remaining with
  | cons pick tail =>
    obtain ⟨out,call,answer⟩ := direct_both within input atTarget pick steps
    simp only [more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),call,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
    rw [← succ] at tail
    exact direct_guard_loop (goal := goal) (found := out) within input atTarget tail
      (by rw [invariant,answer]; simp [yes]) steps
termination_by ids.val.length - i.val
decreasing_by omega

omit [DecidableEq Place] in
theorem mandatory_direct {guards : List Place}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (required : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k))
    (initial : FlagsFor (es.map Entry.place) seeds.val base)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (steps : Runs region ctx h memo es seeds k) :
    ∃ b, query.conditions.mandatory Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ctx h memo seeds target ids () = ok (.Ok b,h,()) ∧
        (b = true ↔ RefinedRequired c c.ann π {g | g ∈ guards} k) := by
  simp only [query.conditions.mandatory,slice_index_ok (initial _ _ atTarget),bind_ok]
  have first := required _ (entry_of_at atTarget)
  by_cases done : base π = true
  · simp only [done,↓reduceIte]
    exact ⟨_,rfl,iff_of_true rfl (first.mp done within).refined⟩
  obtain ⟨out,call,answer⟩ := direct_both within input atTarget atTarget steps
  simp only [Bool.eq_false_iff.mpr done,Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  have old : ¬ RequiredByForm c c.ann π k := fun hit =>
    done (first.mpr (fun _ => (ReportedRequired.bounds input.setup).1 hit))
  exact direct_guard_loop within input atTarget (gs := guards) (by simpa using mapped)
    (by rw [RefinedRequired.decisions,answer]; simp [old,Joint,or_and_right,exists_or]) steps

end Lemma.Ir.Execution.Conditions
