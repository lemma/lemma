module
public import Proofs.Steps.GivenStep
public import Proofs.Steps.GivenReadsTop
public import Proofs.Steps.GivenAmountMain
public import Proofs.Steps.GivenShapeElem
public import Proofs.Steps.GivenShapeLeaf
public import Proofs.Steps.GivenShapeTop
public import Proofs.Steps.GivenPathRead
public import Proofs.Steps.GivenPathReadClassify
public import Proofs.Steps.GivenCtxAgree
public import Proofs.Steps.GivenCtxRanks
public import Proofs.Steps.GivenPath
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.ListsATop
public import Proofs.Steps.GivenCloseRatio
public import Proofs.Steps.GivenCloseGrow
public import Proofs.Steps.GivenCloseSize
public import Proofs.Steps.GivenCloseSupplied
public import Proofs.Steps.GivenCloseDims

/-! Package F2: the rule of `given` (`StepRefines.given`) from the statements about the Rust that
this package does not prove. Each hypothesis is one function of the Rust that another package
proves; every other fact is proven in `Proofs/Steps/Given*.lean`. -/

@[expose] public section

namespace Lemma.Link

/-- The rule of `given` refines the Lean, with no hypothesis: `GvRaise` is `Lists.gvRaise_proof`,
`GvRatioUnitSize` is `gvRatioUnitSize_proof`, `GvFactorsDim` follows from F1's
`Helper.factorsDim_proof`, the growth of `classify` and `path_read` is `gvClassifyGrow_proof` and
`gvPathReadGrow_proof`, and `size_places` and `supplied_out` are `gvSizePlaces_proof`,
`gvSizeSmall_proof` and `gvSuppliedOut_proof`. -/
theorem StepRefines.given_proof : StepRefines.given := by
  have hRaise : GvRaise := Lists.gvRaise_proof
  have hFD : GvFactorsDim := gvFactorsDim_proof
  have hShapeLeaf := gvShapeLeaf_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have hShapeElem := gvShapeElem_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have hShapeTop := gvShapeTop_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof hFD
  have hClassify := helper_classify_proof gvSite_proof gvSealed_proof
  have hPathRead := helper_pathRead_proof gvPathSegments_proof gvApplication_proof
  have hAmount := helper_readsAmountNamed_proof hClassify hPathRead
    (gvClassifyGrow_proof gvSite_proof gvSealed_proof)
    (gvPathReadGrow_proof gvPathSegments_proof gvApplication_proof)
    gvSizePlaces_proof gvSizeSmall_proof gvSuppliedOut_proof hFD hRaise
  exact stepRefines_given hRaise
    (helper_readsTop_proof hRaise hShapeLeaf hShapeElem hShapeTop hAmount
      gvPrimOutSBounded_proof gvRatioUnitSize_proof)
    gvCopyTy_proof

end Lemma.Link
