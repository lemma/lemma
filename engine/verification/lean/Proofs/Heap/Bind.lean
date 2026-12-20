module
public import Aeneas
public import Proofs.CommonRust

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

