module
public import Proofs.Plan.TypingMachineMain
public import Proofs.Plan.TypingMachineLiteral
public import Proofs.Plan.TypesClone
public import Proofs.Plan.TypesSame3
public import Proofs.Plan.TypesElems
public import Proofs.Plan.TypesUnion2
public import Proofs.Plan.TypesSub
public import Proofs.Plan.TypesWf5
public import Proofs.Plan.TypesWf4
public import Proofs.Plan.MeasuresDecide
public import Proofs.Plan.TypingRustBasic

/-! `TMNeeds` from the proofs of the tree: the helpers of `types.rs` are proven in `Types*.lean`,
`literal_of` in `TypingMachineLiteral.lean`, and `Typer::list_base`, `Typer::check` in
`TypingRustBasic.lean`. What is left as hypotheses is `Typer::combine` and `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- The helpers of `types.rs`, from their proofs. -/
theorem typesNeeds_of (hOp : Decide.opType) : TypesNeeds where
  cloneTy := fun t T h => ⟨t, TypesCloneTy_proof t, h⟩
  sameTy := TypesSameTy_proof
  sameElem := TypesSameElem_proof
  unionSets := by
    intro a b A B ha hb
    refine TypesUnionSets_proof a b A B ha hb ?_
    have hsub : A ∪ B ⊆ Finset.range nodeLimit := by
      intro x hx
      simp only [Finset.mem_range]
      rcases Finset.mem_union.mp hx with h | h
      · rw [ha.2.2] at h
        exact ha.2.1 x (List.mem_toFinset.mp h)
      · rw [hb.2.2] at h
        exact hb.2.1 x (List.mem_toFinset.mp h)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have := nodeLimit_room.1
    have := nodeLimit_large
    omega
  single := TypesSingle_proof
  isOrdered := by
    intro e E h
    exact TypesIsOrdered_proof e E h
  isArgument := by
    intro e E h
    exact TypesIsArgument_proof e E h
  keyPartElem := by
    intro k K h
    exact TypesKeyPartElem_proof k K h
  calleeSub := calleeSub_proof
  literalOf := literalOf_proof
  tySub := tySub_proof
  tyWf := tyWf_proof
  elemWf := elemWf_proof
  opType := hOp
  combDim := Decide.combDim_proof

/-- `TMNeeds` from the proofs of the tree and the two hypotheses that remain. -/
theorem tmNeeds_of (hOp : Decide.opType) (hComb : Typer.Combine) : TMNeeds where
  types := typesNeeds_of hOp
  combine := hComb
  listBase := listBase_proof (typesNeeds_of hOp)
  check := check_proof (typesNeeds_of hOp)

end Lemma.Link
