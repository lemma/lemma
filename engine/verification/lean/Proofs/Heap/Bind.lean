module
public import Aeneas

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.HeapSpec

theorem bind_eq_ok {α β : Type} (x : Result α) (f : α → Result β) (z : β) :
    Std.bind x f = ok z ↔ ∃ a, x = ok a ∧ f a = ok z := by
  constructor
  · intro h
    cases hx : x
    all_goals simp_all
  · rintro ⟨a, rfl, h⟩; simpa using h

end Lemma.Link.HeapSpec

namespace Lemma.Proofs

theorem spec_imp_exists {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

end Lemma.Proofs
