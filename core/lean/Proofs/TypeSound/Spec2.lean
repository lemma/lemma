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

/-- A place of the program in a well-typed frame, or the place of the size of a unit (7.11) in the
size frame of a well-typed instance, which no type has. -/
def FramedG (c : Ctx) (A : Annotations) (r : Place) : Prop :=
  (∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
    FrameTy c.prog A r.frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' r.expr a' ∧
    ∃ T', Typed c.prog Γ' r.expr T') ∨
  ∃ (m u : Nat) (j : Instance), r = ⟨j.sizeFrame, .sizeOf m u⟩ ∧ InstTy c.prog A j ∧
    ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧ D.size m u = some e

theorem FramedG.of_typed {c : Ctx} {A : Annotations} {r : Place}
    (h : ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
      FrameTy c.prog A r.frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' r.expr a' ∧
      ∃ T', Typed c.prog Γ' r.expr T') : FramedG c A r := Or.inl h

/-- The places that the rule of a place reads are framed, for the forms of expression in the family
(the places of the sizes that a unit reads are the only that no type has). -/
def FramedFamG (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHyp c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o → ∀ r ∈ rs, FramedG c A r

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
  given : FramedFamG Fam.given
  unit : FramedFamG Fam.unit
  prim : FramedFam Fam.prim
  logic : FramedFam Fam.logic
  iter : FramedFam Fam.iter
  seek : FramedFam Fam.seek
  fold : FramedFam Fam.fold
  keyed : FramedFam Fam.keyed

end Lemma.Ir
