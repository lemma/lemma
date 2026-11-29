module
public import Proofs.TypeSound.Spec

/-! The lemmas of the proof of type soundness that the local lemmas use, together. -/

@[expose] public section

namespace Lemma.Ir

/-- The lemmas about types, values, frames and occurrences that the local lemmas use. -/
structure Infra : Prop where
  valTySub : ValTySub
  valTyMono : ValTyMono
  valTyFrame : ValTyFrame
  frameOfInstance : FrameOfInstance
  frameExtend : FrameExtend
  occDefinition : OccDefinition
  occLong : OccLong
  occGivenRoot : OccGivenRoot
  typedWF : TypedWF
  occOfOccs : OccOfOccs
  occTyped : OccTyped
  forcesTyped : ForcesTyped
  instanceAtTyped : InstanceAtTyped
  readsSupTyped : ReadsSupTyped

end Lemma.Ir
