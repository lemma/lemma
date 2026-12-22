module
public import Proofs.Steps.GivenStep
public import Proofs.Steps.GivenReadsTop
public import Proofs.Steps.GivenAmountMain
public import Proofs.Steps.GivenShapeElem
public import Proofs.Steps.GivenShapeLeaf
public import Proofs.Steps.GivenShapeTop
public import Proofs.Steps.GivenPathRead
public import Proofs.Steps.GivenCtxRanks
public import Proofs.Steps.GivenAt
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.ListsATop
public import Proofs.Steps.GivenCloseRatio
public import Proofs.Steps.GivenCloseGrow
public import Proofs.Steps.GivenCloseSize
public import Proofs.Steps.GivenCloseSupplied

/-! The rule of `given` (`StepRefines.given`) from the statements about the Rust that
this package does not prove. Each hypothesis is one function of the Rust that another package
proves; every other fact is proven in `Proofs/Steps/Given*.lean`. -/

@[expose] public section

namespace Lemma.Link

/-- The rule of `given` refines the Lean, with no hypothesis: `GvRaise` is `Lists.gvRaise_proof`,
`GvRatioUnitSize` is `gvRatioUnitSize_proof`, the dimension calls use F1,
the growth of `path_read` is `gvPathReadGrow_proof`, and `size_places`
and `supplied_out` are `gvSizePlaces_proof`, `gvSizeSmall_proof` and `gvSuppliedOut_proof`. -/
theorem StepRefines.given_proof : StepRefines.given := by
  have hRaise : GvRaise := Lists.gvRaise_proof
  have hShapeLeaf := gvShapeLeaf_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
  have hShapeElem := gvShapeElem_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
  have hShapeTop := gvShapeTop_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
  have hAmount := helper_readsAmountNamed_proof helper_pathRead_proof gvPathReadGrow_proof
    gvSizePlaces_proof gvSizeSmall_proof gvSuppliedOut_proof Helper.factorsDimNarrow_proof hRaise
  exact stepRefines_given hRaise
    (helper_readsTop_proof hRaise hShapeLeaf hShapeElem hShapeTop hAmount gvRatioUnitSize_proof)

end Lemma.Link
