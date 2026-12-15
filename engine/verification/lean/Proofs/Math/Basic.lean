module
public import Aeneas
public import Generated.LemmaIr
public import Specification.Link.Numbers
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Facts about the Aeneas library used by the proofs of `engine/src/core/math`. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs

theorem spec_imp_exists {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

/-- How `a || b` is translated. -/
theorem or_eq (a b : Bool) :
    (if a = true then (ok true : Result Bool) else ok b) = ok (a || b) := by cases a <;> rfl

/-- How `a && b` is translated. -/
theorem and_eq (a b : Bool) :
    (if a = true then (ok b : Result Bool) else ok false) = ok (a && b) := by cases a <;> rfl

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- An index of a vector is a `Usize`. -/
theorem exists_index {T : Type} (v : alloc.vec.Vec T) {n : Nat} (h : n < v.val.length) :
    ∃ u : Usize, u.val = n := by
  have hm : v.val.length ≤ Usize.max := v.property
  exact ⟨UScalar.ofNatCore n (by scalar_tac), by simp⟩

theorem slice_clone {T : Type} {c : T → Result T} (h : ∀ x, c x = ok x) (s : Slice T) :
    Slice.clone c s = ok s := by
  have := Slice.clone_spec (clone := c) (s := s) (fun x _ => h x)
  cases hr : Slice.clone c s <;> simp_all

theorem vec_clone {T : Type} {c : core.clone.Clone T} (h : ∀ x, c.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone c v = ok v := by
  unfold alloc.vec.CloneVec.clone
  rw [slice_clone h]
  simp

theorem natural_clone_eq (n : math.naturals.Natural) :
    math.naturals.Natural.Insts.CoreCloneClone.clone n = ok n := by
  simp [math.naturals.Natural.Insts.CoreCloneClone.clone, vec_clone,
    core.clone.impls.CloneU32.clone]

theorem parts_clone_eq (r : math.rationals.Parts) :
    math.rationals.Parts.Insts.CoreCloneClone.clone r = ok r := by
  simp [math.rationals.Parts.Insts.CoreCloneClone.clone, natural_clone_eq, lift]

theorem rational_clone_eq (r : math.rationals.Rational) :
    math.rationals.Rational.Insts.CoreCloneClone.clone r = ok r := by
  cases r <;> simp [math.rationals.Rational.Insts.CoreCloneClone.clone, parts_clone_eq,
    math.rationals.Small.Insts.CoreCloneClone.clone]

@[step]
theorem rational_clone_spec (r : math.rationals.Rational) :
    math.rationals.Rational.Insts.CoreCloneClone.clone r ⦃ c => c = r ⦄ := by
  rw [rational_clone_eq, spec_ok]

end Lemma.Proofs
