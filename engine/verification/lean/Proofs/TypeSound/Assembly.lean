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
theorem infra : Infra :=
  have hS := valTySub
  have hF := valTyFrame
  have hFo := frameOfInstance
  have hO := occOfOccs
  have hT := occTyped
  have hFc := forcesTyped hS hF
  have hD := occDefinition
  have hI := instanceAtTyped hFo hFc
  { valTySub := hS
    valTyFrame := hF
    frameOfInstance := hFo
    frameExtend := frameExtend hF
    occDefinition := hD
    occGivenRoot := occGivenRoot
    occOfOccs := hO
    typedWF := typedWF
    occTyped := hT
    forcesTyped := hFc
    instanceAtTyped := hI
    readsSupTyped := readsSupTyped }

/-- The local soundness lemmas of all the families. -/
theorem families : Families where
  leaf := soundFam_leaf (infra)
  read := soundFam_read (infra)
  apply := soundFam_apply (infra)
  given := soundFam_given (infra)
  unit := soundFam_unit
  prim := soundFam_prim
  logic := soundFam_logic (infra)
  iter := soundFam_iter (infra)
  seek := soundFam_seek (infra)
  fold := soundFam_fold (infra)
  keyed := soundFam_keyed (infra)

/-- A finite answer types every element of its memo. -/
theorem StructuralSetup.sound {c : Ctx} {A : Annotations} (h : StructuralSetup c A)
    {es : List Entry} (ha : IsAnswer c es) : SoundIn c A (Memo.ofEntries es) := by
  have hs := soundIn_take (infra) (families) h ha es.length
  rwa [List.take_length] at hs

end Lemma.Ir
