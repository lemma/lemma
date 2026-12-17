module
public import Proofs.TypeSound.Spec

/-! The lemmas of the proof of type soundness that the local lemmas use, together. -/

@[expose] public section

namespace Lemma.Ir

/-- The lemmas about types, values, frames and occurrences that the local lemmas use. -/
structure InfraFor (mode : LengthMode) : Prop where
  valTySub : ValTySub mode
  valTyMono : ValTyMono mode
  valTyFrame : ValTyFrame mode
  frameOfInstance : FrameOfInstance mode
  frameExtend : FrameExtend mode
  occDefinition : OccDefinition
  occLong : OccLong
  occGivenRoot : OccGivenRoot
  typedWF : TypedWF
  occOfOccs : OccOfOccs
  occTyped : OccTyped
  forcesTyped : ForcesTyped mode
  instanceAtTyped : InstanceAtTyped mode
  readsSupTyped : ReadsSupTyped mode

theorem InfraFor.self_bound {mode : LengthMode} (I : InfraFor mode)
    {c : Ctx} {A : Annotations} {L : Limits} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Setup c A L) (occ : Occ c.prog A d Γ ns e a) :
    Expr.LongSelf c.prog A L.rows d ns a e := by
  obtain ⟨F, b, hl⟩ := I.occLong c A L d Γ ns e a h occ
  cases hl with
  | node _ localBounds _ => exact localBounds.2

abbrev Infra := InfraFor .bounded

end Lemma.Ir
