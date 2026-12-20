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
theorem typesNeeds_of (hp : Platform64) (hOp : Decide.opType) : TypesNeeds where
  cloneMeas := fun m M h => ⟨m, Tt_clone_meas m, h⟩
  cloneElem := fun e E h => ⟨e, TypesCloneElem_proof e, h⟩
  cloneTy := fun t T h => ⟨t, TypesCloneTy_proof t, h⟩
  cloneKeyParts := by
    intro ps qs h
    have hd : alloc.vec.Vec.deref (⟨ps⟩ : alloc.vec.Vec ir.syntax.KeyPart) = ps := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    have := TypesCloneKeyParts_proof (⟨ps⟩ : alloc.vec.Vec ir.syntax.KeyPart)
    rw [hd] at this
    exact ⟨_, this, h⟩
  sameTy := TypesSameTy_proof
  sameElem := TypesSameElem_proof
  sameKeyParts := by
    intro a b ps qs ha hb
    exact TypesSameKeyParts_proof a b ps qs ha hb
  instDefs := by
    intro e E h
    obtain ⟨o, ho, hm⟩ := TypesInstDefs_proof e E h
    refine ⟨o, ho, ?_⟩
    cases o with
    | none => exact hm
    | some v => exact hm
  unionSets := by
    intro a b A B ha hb
    refine TypesUnionSets_proof a b A B ha hb ?_
    have hsub : A ∪ B ⊆ Finset.range nameLimit := by
      intro x hx
      simp only [Finset.mem_range]
      rcases Finset.mem_union.mp hx with h | h
      · rw [ha.2.2] at h
        exact ha.2.1 x (List.mem_toFinset.mp h)
      · rw [hb.2.2] at h
        exact hb.2.1 x (List.mem_toFinset.mp h)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    rw [Lemma.Link.Meas.dim_usize_max hp]
    unfold nameLimit at this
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
  rangeElem := by
    intro r R h
    exact TypesRangeElem_proof r R h
  callee := by
    intro t T h
    exact TypesCallee_proof t T h
  keyPartOf := by
    intro e E h
    obtain ⟨o, ho, hm⟩ := TypesKeyPartOf_proof e E h
    refine ⟨o, ho, ?_⟩
    cases o with
    | none => rw [hm]; trivial
    | some k =>
      obtain ⟨K, hK, hr⟩ := hm
      rw [hK]; exact hr
  literalOf := literalOf_proof
  tySub := tySub_proof
  tyWf := tyWf_proof
  elemWf := elemWf_proof
  opType := hOp
  combDim := Decide.combDim_proof

/-- `TMNeeds` from the proofs of the tree and the two hypotheses that remain. -/
theorem tmNeeds_of (hp : Platform64) (hOp : Decide.opType) (hComb : Typer.Combine) : TMNeeds where
  types := typesNeeds_of hp hOp
  combine := hComb
  listBase := listBase_proof (typesNeeds_of hp hOp)
  check := check_proof (typesNeeds_of hp hOp)

end Lemma.Link
