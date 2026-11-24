import Aeneas

/-! Facts about the Aeneas library used throughout. -/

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

theorem findSome_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem zip_take {α β : Type} (l : List α) (m : List β) {n : Nat} (h : m.length = n) :
    (l.take n).zip m = l.zip m := by
  subst h
  induction l generalizing m with
  | nil => simp
  | cons a l ih => cases m with
    | nil => simp
    | cons b m => simp [ih]

/-- An index of a vector is a `Usize`. -/
theorem exists_index {T : Type} (v : alloc.vec.Vec T) {n : Nat} (h : n < v.val.length) :
    ∃ u : Usize, u.val = n := by
  have hm : v.val.length ≤ Usize.max := v.property
  exact ⟨UScalar.ofNatCore n (by scalar_tac), by simp⟩

end Lemma.Proofs
