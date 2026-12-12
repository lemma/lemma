module
public import Proofs.Steps.GrowReadsTop
public import Proofs.Steps.GivenFinal

/-! sl-run-16: the growth of the rule of `given` (`StepRefinesGrow.given`, `flat = 7`) with no
hypothesis: `GvRaise` is `Lists.gvRaise_proof`, `GvCopyTy` is `gvCopyTy_proof`, and
`GrowHelper.readsTop` is `growHelper_readsTop_proof` from the statements about the Rust that
`StepRefines.given_proof` uses. -/

@[expose] public section

namespace Lemma.Link

/-- **The rule of `given` adds at most 7 cells besides its objects**, with no hypothesis. -/
theorem StepRefinesGrow.given_proof : StepRefinesGrow.given := by
  have hRaise : GvRaise := Lists.gvRaise_proof
  have hFD : GvFactorsDim := gvFactorsDim_proof
  have hShapeLeaf := gvShapeLeaf_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have hShapeElem := gvShapeElem_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have hShapeTop := gvShapeTop_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have H : AmHyps := ⟨helper_classify_proof gvSite_proof gvSealed_proof,
    helper_pathRead_proof gvPathSegments_proof gvApplication_proof,
    gvClassifyGrow_proof gvSite_proof gvSealed_proof,
    gvPathReadGrow_proof gvPathSegments_proof gvApplication_proof,
    gvSizePlaces_proof, gvSuppliedOut_proof, hFD, hRaise, gvSizeSmall_proof⟩
  exact stepGrow_given hRaise
    (growHelper_readsTop_proof hRaise hShapeLeaf hShapeElem hShapeTop H gvPrimOutSBounded_proof
      gvRatioUnitSize_proof)
    gvCopyTy_proof

end Lemma.Link
