module
public import Aeneas

/-! A sequence of distinct IDs represents distinct values when the
representation assigns at most one ID to each value. -/
@[expose] public section

namespace Lemma.Size

theorem forall₂_mem_right_dup {α : Type} {R : Nat → α → Prop} :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → ∀ {a : α}, a ∈ A → ∃ i ∈ xs, R i a
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨i, hi, hr'⟩ := forall₂_mem_right_dup hr h
      exact ⟨i, List.mem_cons_of_mem _ hi, hr'⟩

/-- A list related one to one to a list of distinct ids, by a relation injective on the right, is
distinct. -/
theorem nodup_forall₂_inj {α : Type} {R : Nat → α → Prop}
    (hinj : ∀ i j a, R i a → R j a → i = j) :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → xs.Nodup → A.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _ :: _, _ :: _, .cons hr hrs, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun ha => ?_, nodup_forall₂_inj hinj hrs hn.2⟩
    obtain ⟨i', hi', hr'⟩ := forall₂_mem_right_dup hrs ha
    exact hn.1 (hinj _ _ _ hr hr' ▸ hi')

end Lemma.Size
