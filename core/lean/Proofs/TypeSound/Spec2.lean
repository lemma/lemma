module
public import Proofs.TypeSound.Spec

/-! The statements of the second part of the proof of type soundness: the places that a rule reads
have a well-typed frame and a typed expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The places that the rule of a place reads are places of the program in well-typed frames, for the
forms of expression in the family. -/
def FramedFam (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHyp c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o →
    ∀ r ∈ rs, ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
      FrameTy c.prog A r.frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' r.expr a' ∧
      ∃ T', Typed c.prog Γ' r.expr T'

/-- The local soundness lemmas of all the families. -/
structure Families : Prop where
  leaf : SoundFam Fam.leaf
  read : SoundFam Fam.read
  apply : SoundFam Fam.apply
  given : SoundFam Fam.given
  unit : SoundFam Fam.unit
  prim : SoundFam Fam.prim
  logic : SoundFam Fam.logic
  iter : SoundFam Fam.iter
  seek : SoundFam Fam.seek
  fold : SoundFam Fam.fold
  keyed : SoundFam Fam.keyed

/-- The framing lemmas of all the families. -/
structure FramedFamilies : Prop where
  leaf : FramedFam Fam.leaf
  read : FramedFam Fam.read
  apply : FramedFam Fam.apply
  given : FramedFam Fam.given
  unit : FramedFam Fam.unit
  prim : FramedFam Fam.prim
  logic : FramedFam Fam.logic
  iter : FramedFam Fam.iter
  seek : FramedFam Fam.seek
  fold : FramedFam Fam.fold
  keyed : FramedFam Fam.keyed

end Lemma.Ir
