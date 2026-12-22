module
public import Proofs.Steps.PureJunctionLoop
public import Proofs.Steps.PureOrders

/-! `junction` of `engine/src/core/eval/outcomes.rs` against `Ir.junction`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A predicate of the Rust items that is the predicate `f` of the items they stand for. -/
theorem s1_pred_of_rep {α β : Type} {R : α → β → Prop} (hfun : ∀ a b b', R a b → R a b' → b = b')
    (f : β → Bool) :
    ∃ P : α → Bool, ∀ a b, R a b → P a = f b := by
  classical
  refine ⟨fun a => if h : ∃ b, R a b then f h.choose else false, ?_⟩
  intro a b hab
  have h : ∃ b, R a b := ⟨b, hab⟩
  simp only [h, ↓reduceDIte]
  rw [hfun a _ _ h.choose_spec hab]

/-- `junction`, for a heap with room. -/
theorem pure_junction_room (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (b : Bool)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : PureEnv ctx heap c)
    (hroom : S1Room heap)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os') :
    ∃ o heap', eval.outcomes.junction heap b os = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' (some o) (Ir.junction b os') := by
  have henv' := henv
  obtain ⟨_, hwe, hwf, _, _, hsm, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  obtain ⟨P, hP⟩ := s1_pred_of_rep (R := OutcomeRep ctx.program.exprs.nodes.val heap)
    (fun a x y hx hy => Lists.outcomeFun hx hy) (fun x => x.IsBool b)
  have hPall : ∀ o ∈ os.val, eval.outcomes.is_bool heap b o = ok (P o) := by
    intro o ho
    obtain ⟨x, hx⟩ := s1_forall₂_mem h ho
    rw [s1_is_bool heap hx, hP o x hx]
  obtain ⟨absorbed, hab, habs⟩ := s1_spec_exists
    (s1_junction_loop heap os b P hPall false 0#usize (by simp))
  have hany : (os.val.any P) = os'.any (Outcome.IsBool b) :=
    Lemma.Ir.QuerySimStepBasic.forall₂_any hP h
  unfold eval.outcomes.junction eval.outcomes.junction_value
  rw [hab]
  simp only [bind_ok]
  by_cases hA : absorbed = true
  · have hex : os'.any (Outcome.IsBool b) = true := by
      rw [← hany]
      obtain ⟨o, ho, hpo⟩ := (by simpa using habs.mp hA : ∃ o ∈ os.val, P o = true)
      exact List.any_eq_true.mpr ⟨o, ho, hpo⟩
    obtain ⟨v, heap', hv, hint, hrep⟩ := s1_value_bool hwf hroom' b
    simp only [hA, ↓reduceIte, hv, bind_ok]
    refine ⟨.Val v, heap', rfl, hint.1, hint.2.1, hint.2.2.2.1,
      s1_small_of_interned hsm hint trivial, ?_⟩
    simp only [Ir.junction, hex, ↓reduceIte]
    exact .val hrep
  · have hnot : os'.any (Outcome.IsBool b) = false := by
      rw [← hany]
      by_contra hcon
      apply hA
      apply habs.mpr
      have : os.val.any P = true := by simpa using hcon
      obtain ⟨o, ho, hpo⟩ := List.any_eq_true.mp this
      exact Or.inr ⟨o, by simpa using ho, hpo⟩
    obtain ⟨bv, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
    simp only [hA, Bool.false_eq_true, ↓reduceIte, hbk, bind_ok]
    by_cases hbb : bv = true
    · have hall : os'.all Outcome.IsVal = true := (s1_isval_rep h).mp (hb.mp hbb)
      obtain ⟨v, heap', hv, hint, hrep⟩ := s1_value_bool hwf hroom' (decide (¬ b = true))
      simp only [hbb, ↓reduceIte, hv, bind_ok]
      refine ⟨.Val v, heap', rfl, hint.1, hint.2.1, hint.2.2.2.1,
        s1_small_of_interned hsm hint trivial, ?_⟩
      simp only [Ir.junction, hnot, Bool.false_eq_true, ↓reduceIte, hall]
      have : (!b) = decide (¬ b = true) := by cases b <;> rfl
      rw [this]
      exact .val hrep
    · have hnotall : ¬ os'.all Outcome.IsVal = true := fun h' => hbb (hb.mpr ((s1_isval_rep h).mpr h'))
      have hex : ∃ o ∈ os', ¬ Outcome.IsVal o = true := by
        by_contra hcon
        apply hnotall
        simpa using hcon
      obtain ⟨o1', ho1'⟩ := s1_combined_some os' hex
      obtain ⟨r, heap1, hr, hg, hrr⟩ := s1_spec_exists_pair (s1_combined hwf hroom' os h)
      simp only [hbb, Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [hr, bind_ok]
      cases r with
      | none => simp [OptOutcomeRep, ho1'] at hrr
      | some o1 =>
        refine ⟨o1, heap1, rfl, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2 hsm, ?_⟩
        simp only [Ir.junction, hnot, Bool.false_eq_true, ↓reduceIte, hnotall]
        exact hrr

end Lemma.Link
