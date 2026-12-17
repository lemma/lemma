module
public import Proofs.TypeSound.Main3
public import Proofs.TypeSound.P_ValTySub
public import Proofs.TypeSound.P_ValTyMonoFrame
public import Proofs.TypeSound.P_Frames
public import Proofs.TypeSound.P_OccA
public import Proofs.TypeSound.P_OccB
public import Proofs.TypeSound.P_TypedWF
public import Proofs.TypeSound.P_OccTyped
public import Proofs.TypeSound.P_Forces
public import Proofs.TypeSound.P_InstanceAt
public import Proofs.TypeSound.P_ReadsSup
public import Proofs.TypeSound.F_Leaf
public import Proofs.TypeSound.F_Read
public import Proofs.TypeSound.F_Apply
public import Proofs.TypeSound.F_Given
public import Proofs.TypeSound.F_Unit
public import Proofs.TypeSound.F_Prim
public import Proofs.TypeSound.F_Logic
public import Proofs.TypeSound.F_Iter
public import Proofs.TypeSound.F_Seek
public import Proofs.TypeSound.F_Fold
public import Proofs.TypeSound.F_Keyed

/-! Type soundness, the global part, last half: the lemmas are put together. -/

@[expose] public section

namespace Lemma.Ir

/-- The lemmas about types, values, frames and occurrences. -/
theorem infraFor (mode : LengthMode) : InfraFor mode :=
  have hS := valTySub mode
  have hM := valTyMono mode
  have hF := valTyFrame mode
  have hFo := frameOfInstance mode
  have hO := occOfOccs
  have hT := occTyped
  have hFc := forcesTyped hS hM hF
  have hD := occDefinition
  have hI := instanceAtTyped hFo hFc
  { valTySub := hS
    valTyMono := hM
    valTyFrame := hF
    frameOfInstance := hFo
    frameExtend := frameExtend mode hF
    occDefinition := hD
    occLong := occLong
    occGivenRoot := occGivenRoot
    occOfOccs := hO
    typedWF := typedWF
    occTyped := hT
    forcesTyped := hFc
    instanceAtTyped := hI
    readsSupTyped := readsSupTyped mode }

theorem infra : Infra := infraFor .bounded

/-- The local soundness lemmas of all the families. -/
theorem familiesFor (mode : LengthMode) : FamiliesFor mode where
  leaf := soundFam_leaf mode (infraFor mode)
  read := soundFam_read (infraFor mode)
  apply := soundFam_apply (infraFor mode)
  given := soundFam_given (infraFor mode)
  unit := soundFam_unit
  prim := soundFam_prim
  logic := soundFam_logic (infraFor mode)
  iter := soundFam_iter (infraFor mode)
  seek := soundFam_seek (infraFor mode)
  fold := soundFam_fold (infraFor mode)
  keyed := soundFam_keyed (infraFor mode)

theorem families : Families := familiesFor .bounded

/-- A finite answer types every element of its memo, independently of any
estimate for the length of a list or keyed table. -/
theorem StructuralSetup.sound {c : Ctx} {A : Annotations} (h : StructuralSetup c A)
    {es : List Entry} (ha : IsAnswer c es) : SoundInFor .structural c A (Memo.ofEntries es) := by
  have hs := soundIn_take (infraFor .structural) (familiesFor .structural)
    (L := ⟨0, 0⟩) h ha es.length
  rwa [List.take_length] at hs

end Lemma.Ir
