module
public import Specification.Ir.Rules

/-! Two ranges of scalars have a scalar in common when the greater start is below the lesser end
(`Ir.Conflict`), and a conflict of keys is a conflict at every part. -/

@[expose] public section

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_lt_of_isLE_of_lt {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] {a b c : α}
    (hab : (cmp a b).isLE) (hbc : cmp b c = .lt) : cmp a c = .lt := by
  by_contra hac
  have hca : (cmp c a).isLE := by
    cases hh : cmp a c with
    | lt => exact absurd hh hac
    | eq => exact Ordering.isLE_of_eq_eq (Std.OrientedCmp.eq_symm hh)
    | gt => exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_gt hh)
  have hcb : (cmp c b).isLE := Std.TransCmp.isLE_trans hca hab
  exact Std.OrientedCmp.not_lt_of_isLE hcb hbc

theorem kd_lt_of_lt_of_isLE {α : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] {a b c : α}
    (hab : cmp a b = .lt) (hbc : (cmp b c).isLE) : cmp a c = .lt := by
  by_contra hac
  have hca : (cmp c a).isLE := by
    cases hh : cmp a c with
    | lt => exact absurd hh hac
    | eq => exact Ordering.isLE_of_eq_eq (Std.OrientedCmp.eq_symm hh)
    | gt => exact Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_gt hh)
  have hba : (cmp b a).isLE := Std.TransCmp.isLE_trans hbc hca
  exact Std.OrientedCmp.not_lt_of_isLE hba hab

/-- `a` is below `b` or equal to it, both of one kind. -/
def ScLE (a b : Sc) : Prop := Sc.cmp a b = some .lt ∨ Sc.cmp a b = some .eq

/-! ### Conflicts of keys, part by part -/

/-- Some scalar matches both parts. -/
def PartsConflict (x y : Value) : Prop := ∃ s : Sc, Ir.partMatches x s ∧ Ir.partMatches y s

theorem kd_conflict_iff {a b : List Value} :
    Conflict a b ↔ List.Forall₂ PartsConflict a b := by
  constructor
  · rintro ⟨vs, h1, h2⟩
    induction h1 generalizing b with
    | nil => cases h2; exact .nil
    | cons hx hr ih =>
      cases h2 with
      | cons hy hr2 =>
        exact .cons ⟨_, hx, hy⟩ (ih hr2)
  · intro h
    induction h with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons hxy hr ih =>
      obtain ⟨s, hx, hy⟩ := hxy
      obtain ⟨vs, h1, h2⟩ := ih
      exact ⟨s :: vs, .cons hx h1, .cons hy h2⟩

end Lemma.Proofs
