module
public import Proofs.Plan.TypesSame2
public import Proofs.CommonRust
public import Proofs.Heap.RepInj
public import Proofs.Plan.PremisesBasic

/-! Equality of representatives: `TypesSameDimension`, `TypesSameKeyParts`,
`TypesSameElem`, `TypesSameTy`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_forall₂_eq {α β : Type} {R : α → β → Prop} (hR : ∀ {a b A B}, R a A → R b B → (a = b ↔ A = B))
    {l m : List α} {L M : List β} (h1 : List.Forall₂ R l L) (h2 : List.Forall₂ R m M) :
    l = m ↔ L = M := by
  induction h1 generalizing m M with
  | nil => cases h2 <;> simp
  | cons hr _ ih =>
    cases h2 with
    | nil => simp
    | cons hr' h2' => simp [hR hr hr', ih h2']

theorem TypesSameDimension_proof : TypesSameDimension := by
  intro a b d e ha hb
  exact PremDecides_of_spec (spec_mono (Tt_same_dimension_eq a b) fun r hr => hr.trans (Lemma.Link.HeapSpec.dim_inj ha hb))

theorem TypesSameKeyParts_proof : TypesSameKeyParts := by
  intro a b ps qs ha hb
  refine PremDecides_of_spec (spec_mono (Tt_same_key_parts_eq a b) fun r hr => hr.trans ?_)
  exact Tt_forall₂_eq (fun {a b A B} h1 h2 => Lemma.Link.HeapSpec.key_part_inj h1 h2) ha hb

theorem TypesSameElem_proof : TypesSameElem := by
  intro a b E F ha hb
  exact PremDecides_of_spec (spec_mono (Tt_same_elem a b) fun r hr => hr.trans (Lemma.Link.HeapSpec.elem_inj ha hb))

theorem TypesSameTy_proof : TypesSameTy := by
  intro a b T U ha hb
  exact PremDecides_of_spec (spec_mono (Tt_same_ty a b) fun r hr => hr.trans (Lemma.Link.HeapSpec.ty_inj ha hb))

end Lemma.Link
