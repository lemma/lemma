module
public import Proofs.Machine.TypedFacts
public import Proofs.QueryFamilyBase

/-! The strict-parts vector of a good canonical place is bounded by the
program's existing expression limit. A synthetic sizeOf has no parts. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-- The strict parts of an expression are at most its parts. -/
theorem strictParts_le_parts (x : Expr) : x.strictParts.length ≤ x.parts.length := by
  cases x <;> simp [Expr.strictParts, Expr.parts, Expr.bodyOp?]

/-- The parts of an expression of a representable program are at most `2^28`. -/
theorem parts_le_28 {P : Program} (hrep : P.Representable) {x : Expr} (h : P.HasExpr x) :
    x.parts.length ≤ 2 ^ 28 :=
  hrep.2.2.1.2.2.2.2.2.2.2.1 x h

theorem goodParts {w : Late.World} {A : Annotations} {π : Place}
    (repr : w.ctx.prog.Representable) (good : Late.GoodP w A π) : π.expr.parts.length ≤ 2^28 := by
  obtain ⟨d, Γ, a, typed⟩ := good_placeTyW good
  rcases Lemma.Machine.occ_hasExpr typed.1 with h | ⟨m,u,h⟩
  · exact parts_le_28 repr h
  · rw [h]; simp [Expr.parts]

end Lemma.Link.QueryTop
