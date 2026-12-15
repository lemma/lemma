module
public import Proofs.Plan.TypingNarrowSub
public import Proofs.Plan.TypingFormsParts
public import Specification.Ir.Representable

/-! The positions of an expression and the scopes that the typer meets: the pairs of an
expression and a scope that the typer asks for are the pairs at the positions of the tree of the
expression, one for each position (`walk`), and the positions are numbered by the pre order index
in the tree of evidence (`idx`), which is below the size of the tree. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

theorem elemSub_antisymm {a b : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b a) : a = b := by
  cases h with
  | refl => rfl
  | inst h1 =>
    cases h' with
    | refl => rfl
    | inst h2 => rw [Finset.Subset.antisymm h1 h2]
  | row h1 => cases h'

theorem tySub_antisymm {a b : Ty} (h : Ty.Sub a b) (h' : Ty.Sub b a) : a = b := by
  cases h with
  | refl => rfl
  | elem h1 =>
    cases h' with
    | refl => rfl
    | elem h2 => rw [elemSub_antisymm h1 h2]
  | list h1 =>
    cases h' with
    | refl => rfl
    | list h2 => rw [elemSub_antisymm h1 h2]
  | keyed h1 =>
    cases h' with
    | refl => rfl
    | keyed h2 => rw [Finset.Subset.antisymm h1 h2]
  | keyedList h1 => cases h'

theorem least_unique {P : Program} {Γ : Scope} {e : Expr} {T T' : Ty} (h : Typed.Least P Γ e T)
    (h' : Typed.Least P Γ e T') : T = T' :=
  tySub_antisymm (h.2 T' h'.1) (h'.2 T h.1)

/-- The binders of the scope of the body of a list operator with the operand `l`. -/
noncomputable def bodyList (P : Program) (Γ : Scope) (l : Expr) : List Ty :=
  if h : ∃ kl E0, Typed.Least P Γ l kl ∧ Typing.listBase P Γ.definition kl = some E0 then
    .elem h.choose_spec.choose :: Γ.binders
  else Γ.binders

theorem bodyList_eq {P : Program} {Γ : Scope} {l : Expr} {kl : Ty} {E0 : Elem}
    (hl : Typed.Least P Γ l kl) (hE : Typing.listBase P Γ.definition kl = some E0) :
    bodyList P Γ l = .elem E0 :: Γ.binders := by
  have h : ∃ kl E0, Typed.Least P Γ l kl ∧ Typing.listBase P Γ.definition kl = some E0 :=
    ⟨kl, E0, hl, hE⟩
  have key : ∀ kl' E0', Typed.Least P Γ l kl' → Typing.listBase P Γ.definition kl' = some E0' →
      E0' = E0 := by
    intro kl' E0' h1 h2
    have := least_unique hl h1
    subst this
    rw [hE] at h2
    exact (Option.some.inj h2).symm
  unfold bodyList
  simp only [h, ↓reduceDIte]
  rw [key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2]

/-- The expression and the binders at the part `j` of an expression. -/
noncomputable def stepAt (P : Program) (D : Nat) (e : Expr) (bs : List Ty) (j : Nat) :
    Option (Expr × List Ty) :=
  match e.bodyOp? with
  | none => (e.parts[j]?).bind fun c => some (c, bs)
  | some (l, b) =>
    if j = 0 then some (l, bs)
    else if j = 1 then some (b, bodyList P ⟨D, bs⟩ l)
    else none

/-- The expression and the binders of the scope at a position of an expression. -/
noncomputable def walk (P : Program) (D : Nat) :
    Expr → List Ty → List Nat → Option (Expr × List Ty)
  | e, bs, [] => some (e, bs)
  | e, bs, j :: p => (stepAt P D e bs j).bind fun q => walk P D q.1 q.2 p

theorem walk_snoc (P : Program) (D : Nat) (p : List Nat) (j : Nat) :
    ∀ (e : Expr) (bs : List Ty), walk P D e bs (p ++ [j]) =
      (walk P D e bs p).bind fun q => stepAt P D q.1 q.2 j := by
  induction p with
  | nil => intro e bs; simp [walk]
  | cons i p ih =>
    intro e bs
    simp only [List.cons_append, walk]
    cases stepAt P D e bs i <;> simp [ih]

end Lemma.Ir.Typing
