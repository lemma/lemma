module
public import Proofs.Plan.OccRep

/-! What the proofs of the scope and the ranking take from the typing (package PT), and the facts
about `Ty.Sub` and `Typed.Least` they use. -/

@[expose] public section

namespace Lemma.Ir

theorem Elem.Sub.antisymm {a b : Elem} (h1 : Elem.Sub a b) (h2 : Elem.Sub b a) : a = b := by
  cases h1 with
  | refl => rfl
  | inst h => cases h2 with
    | refl => rfl
    | inst h' => exact congrArg Elem.inst (Finset.Subset.antisymm h h')
  | row h => cases h2

theorem Ty.Sub.antisymm {a b : Ty} (h1 : Ty.Sub a b) (h2 : Ty.Sub b a) : a = b := by
  cases h1 with
  | refl => rfl
  | elem h => cases h2 with
    | refl => rfl
    | elem h' => exact congrArg Ty.elem (Elem.Sub.antisymm h h')
  | list h => cases h2 with
    | refl => rfl
    | list h' => exact congrArg Ty.list (Elem.Sub.antisymm h h')
  | keyed h => cases h2 with
    | refl => rfl
    | keyed h' => exact congrArg (fun s => Ty.keyed s _) (Finset.Subset.antisymm h h')
  | keyedList h => cases h2

/-- The least type of an expression is unique. -/
theorem Typed.Least.unique {P : Program} {Γ : Scope} {e : Expr} {T T' : Ty}
    (h : Typed.Least P Γ e T) (h' : Typed.Least P Γ e T') : T = T' :=
  Ty.Sub.antisymm (h.2 T' h'.1) (h'.2 T h.1)

end Lemma.Ir
