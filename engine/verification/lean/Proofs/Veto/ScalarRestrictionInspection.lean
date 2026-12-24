module
public import Proofs.Veto.ScalarRestrictionZero

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

variable {c : Ctx} {A : Annotations} {D : Definition} {owner : Nat}
  {Φ : Frame} {x : Expr} {uses : List Nat} {query : Query}

/-- Even if the operand is blocked, the inspection might still settle
either now or after supply. A recorded all-final inspection is a value.
This statement does not require the operand to be a scalar tree. -/
theorem inspection_open : ¬ Blocked c ⟨Φ,.isVeto x⟩ := by
  intro blocked
  cases blocked with
  | operand part => simp [Expr.strictParts,Expr.bodyOp?] at part
  | failure fixed no =>
    generalize pos : (⟨Φ,.isVeto x⟩ : Place) = π at fixed
    cases fixed with
    | recorded law entry final =>
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
      obtain ⟨_,operand,_,_,_,_,decision⟩ := law.1.inspection get pos.symm
      rw [decision,Outcome.inspectVeto_allFinal] at final
      obtain ⟨v,value⟩ := operand.outcome.inspectVeto_value.mpr final
      exact no v (decision.trans value)
    | number | reference | primitive => cases pos

theorem inspection_unchanged (query : Query) (k : Key) :
    restrict query c A ⟨Φ,.isVeto x⟩ k ↔ query c A ⟨Φ,.isVeto x⟩ k :=
  ⟨And.left,fun h => ⟨h,inspection_open⟩⟩

/-- Both polarities retain all missing inspection leaves, including
those needed solely to establish a final violation. -/
theorem inspection_inputs (base : Laws query) (tree : InspectionTree D x uses)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (k : Key) :
    let Φ := c.rootInstance.frame owner
    let used := (∃ i ∈ uses, k = [.label i]) ∧ c.req k = none
    (c.RootPlace ⟨Φ,.isVeto x⟩ → (restrict query c A ⟨Φ,.isVeto x⟩ k ↔ used)) ∧
    (c.RootPlace ⟨Φ,.prim .not [.isVeto x]⟩ →
      (restrict query c A ⟨Φ,.prim .not [.isVeto x]⟩ k ↔ used)) := by
  intro Φ used
  have upper : ∀ y, InspectionTree D y uses → restrict query c A ⟨Φ,y⟩ k → used := by
    intro y desc need
    have src := base.restricted.source need
    have labels := desc.source definition src
    obtain ⟨_,_,_,_,_,missing,_⟩ := src
    exact ⟨labels,missing⟩
  constructor
  · intro target
    exact ⟨upper _ (.probe tree),fun h => base.restricted.cover setup
      ((tree.exact_inputs setup definition target ∅ k).2.1.mpr h)⟩
  · intro target
    exact ⟨upper _ tree.negative,fun h => base.restricted.cover setup
      ((tree.negative_inputs setup definition target k).1.mpr h)⟩

end Lemma.Ir.ScalarRestriction
