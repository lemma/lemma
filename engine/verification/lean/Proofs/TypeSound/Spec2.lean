module
public import Proofs.TypeSound.Spec

/-! The statements of the second part of the proof of type soundness: the places that a rule reads
have a well-typed frame and a typed expression. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

/-- A place is a place of the program in a frame well typed for a scope in which its expression is
typed. -/
def FramedFor (mode : LengthMode) (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
    FrameTyFor mode c.prog A π.frame Γ ns ∧ Occ c.prog A d Γ ns π.expr a ∧ ∃ T, Typed c.prog Γ π.expr T

abbrev Framed := FramedFor .bounded

/-- The places that the rule of a place reads are places of the program in well-typed frames, for the
forms of expression in the family. -/
def FramedFamFor (mode : LengthMode) (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHypFor mode c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o →
    ∀ r ∈ rs, FramedFor mode c A r

/-- A place of the program in a well-typed frame, or the place of the size of a unit in the
size frame of a well-typed instance, which no type has. -/
def FramedGFor (mode : LengthMode) (c : Ctx) (A : Annotations) (r : Place) : Prop :=
  FramedFor mode c A r ∨
  ∃ (m u : Nat) (j : Instance), r = ⟨j.sizeFrame, .sizeOf m u⟩ ∧ InstTyFor mode c.prog A j ∧
    ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧ D.size m u = some e

abbrev FramedG := FramedGFor .bounded

theorem FramedG.of_typed {c : Ctx} {A : Annotations} {r : Place}
    (h : FramedFor mode c A r) : FramedGFor mode c A r := Or.inl h

/-- The places that the rule of a place reads are framed, for the forms of expression in the family
(the places of the sizes that a unit reads are the only that no type has). -/
def FramedFamGFor (mode : LengthMode) (Fam : Expr → Prop) : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (Mi : Memo) (Φ : Frame) (Γ : Scope) (ns : List Nat)
    (d : Nat) (e : Expr) (a : Ann) (T : Ty) (rs : List Place) (o : Outcome),
    Fam e → LocalHypFor mode c A L Mi Φ Γ ns → Occ c.prog A d Γ ns e a → TypedP c.prog Γ e T →
    Step c Mi ⟨Φ, e⟩ rs o → ∀ r ∈ rs, FramedGFor mode c A r

/-- The local soundness lemmas of all the families. -/
structure FamiliesFor (mode : LengthMode) : Prop where
  leaf : SoundFamFor mode Fam.leaf
  read : SoundFamFor mode Fam.read
  apply : SoundFamFor mode Fam.apply
  given : SoundFamFor mode Fam.given
  unit : SoundFamFor mode Fam.unit
  prim : SoundFamFor mode Fam.prim
  logic : SoundFamFor mode Fam.logic
  iter : SoundFamFor mode Fam.iter
  seek : SoundFamFor mode Fam.seek
  fold : SoundFamFor mode Fam.fold
  keyed : SoundFamFor mode Fam.keyed

abbrev Families := FamiliesFor .bounded

/-- The framing lemmas of all the families. -/
structure FramedFamiliesFor (mode : LengthMode) : Prop where
  leaf : FramedFamFor mode Fam.leaf
  read : FramedFamFor mode Fam.read
  apply : FramedFamFor mode Fam.apply
  given : FramedFamGFor mode Fam.given
  unit : FramedFamGFor mode Fam.unit
  prim : FramedFamFor mode Fam.prim
  logic : FramedFamFor mode Fam.logic
  iter : FramedFamFor mode Fam.iter
  seek : FramedFamFor mode Fam.seek
  fold : FramedFamFor mode Fam.fold
  keyed : FramedFamFor mode Fam.keyed

abbrev FramedFam := FramedFamFor .bounded
abbrev FramedFamG := FramedFamGFor .bounded
abbrev FramedFamilies := FramedFamiliesFor .bounded

end Lemma.Ir
