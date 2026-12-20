module
public import Specification.Ir.QueryWorld
public import Specification.Ir.Soundness

/-! The definitions: the types of values in
the world (`ValTyW`, `ThunkTyW`, `InstTyW`, `FrameTyW`, `RowOfW`, `PlaceTyW`).

The world is defined in `Specification/Ir/QueryWorld.lean`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

/-! ## Types in the world

As `ValTy`, `ThunkTy`, `InstTy` and `FrameTy` (`Soundness.lean`), with three differences that the
world needs: a row may be at the position `0` (the row that a request may yet give); a binder at the
position `0` is bound to its list (the unknown element); and the parts of a key of a table are not
typed, as a key place may have any rigid value. A value that a place has out of nothing is rigid and
of no type, so the statements are about values that are not rigid. -/

/-- A place of the world is well typed: its frame is well typed for a scope in which its expression is
an occurrence. -/
def PlaceTyW (P : Program) (A : Annotations) (π : Place) (d : Nat) (Γ : Scope)
    (a : Ann) : Prop :=
  Occ P A d Γ π.expr a ∧ FrameTyW P A π.frame Γ

end QueryDepthW

end Lemma.Ir
