module
public import Proofs.Plan.TypesSame2

/-! Package PT-T: equality of representatives: `TypesSameDimension`, `TypesSameKeyParts`,
`TypesSameElem`, `TypesSameTy`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_meas_inj {a b : ir.syntax.Meas} {M N : Meas} (ha : MeasRep a M) (hb : MeasRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [MeasRep] at ha hb <;>
    simp
  rename_i v d w e
  simp only [alloc.vec.Vec.eq_iff]
  exact Tt_dim_inj ha hb

theorem Tt_range_inj {a b : ir.syntax.RangeOf} {M N : RangeOf} (ha : RangeOfRep a M)
    (hb : RangeOfRep b N) : a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [RangeOfRep] at ha hb <;>
    simp
  simpa using Tt_meas_inj ha hb

theorem Tt_part_inj {a b : ir.syntax.Part} {M N : Part} (ha : PartRep a M) (hb : PartRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [PartRep] at ha hb <;>
    simp
  simpa using Tt_meas_inj ha hb

theorem Tt_key_part_inj {a b : ir.syntax.KeyPart} {M N : KeyPart} (ha : KeyPartRep a M)
    (hb : KeyPartRep b N) : a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [KeyPartRep] at ha hb
  all_goals simp [Tt_part_inj ha hb]

theorem Tt_elem_inj {a b : ir.syntax.Elem} {M N : Elem} (ha : ElemRep a M) (hb : ElemRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [ElemRep] at ha hb <;>
    simp
  · simpa using Tt_meas_inj ha hb
  · simpa using Tt_range_inj ha hb
  · simpa using Tt_set_inj ha hb
  · rename_i x m y n
    constructor
    · intro h; rw [← ha.1, ← hb.1, h]
    · intro h; apply UScalar.eq_of_val_eq; rw [ha.1, hb.1, h]

theorem Tt_forall₂_eq {α β : Type} {R : α → β → Prop} (hR : ∀ {a b A B}, R a A → R b B → (a = b ↔ A = B))
    {l m : List α} {L M : List β} (h1 : List.Forall₂ R l L) (h2 : List.Forall₂ R m M) :
    l = m ↔ L = M := by
  induction h1 generalizing m M with
  | nil => cases h2 <;> simp
  | cons hr _ ih =>
    cases h2 with
    | nil => simp
    | cons hr' h2' => simp [hR hr hr', ih h2']

theorem Tt_ok_of_spec {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (spec_ok x).mp h⟩
  | vis i k =>
    obtain ⟨e⟩ := i
    have hk : k = PEmpty.elim := funext fun x => nomatch x
    subst hk
    rw [← Result.fail_eq_vis] at h
    simp at h
  | div => simp at h

theorem Tt_decides {r : Result Bool} {p : Prop} (h : r ⦃ b => b = true ↔ p ⦄) : Decides r p :=
  Tt_ok_of_spec h

theorem TypesSameDimension_proof : TypesSameDimension := by
  intro a b d e ha hb
  exact Tt_decides (spec_mono (Tt_same_dimension_eq a b) fun r hr => hr.trans (Tt_dim_inj ha hb))

theorem TypesSameKeyParts_proof : TypesSameKeyParts := by
  intro a b ps qs ha hb
  refine Tt_decides (spec_mono (Tt_same_key_parts_eq a b) fun r hr => hr.trans ?_)
  exact Tt_forall₂_eq (fun {a b A B} h1 h2 => Tt_key_part_inj h1 h2) ha hb

theorem TypesSameElem_proof : TypesSameElem := by
  intro a b E F ha hb
  exact Tt_decides (spec_mono (Tt_same_elem a b) fun r hr => hr.trans (Tt_elem_inj ha hb))

theorem Tt_ty_inj {a b : ir.syntax.Ty} {T U : Ty} (ha : TyRep a T) (hb : TyRep b U) :
    a = b ↔ T = U := by
  cases a <;> cases T <;> cases b <;> cases U <;> simp only [TyRep] at ha hb <;>
    simp
  · simpa using Tt_elem_inj ha hb
  · simpa using Tt_elem_inj ha hb
  · rename_i s p S P t q S' P'
    simp only [alloc.vec.Vec.eq_iff]
    rw [← alloc.vec.Vec.eq_iff, Tt_set_inj ha.1 hb.1]
    have := Tt_forall₂_eq (fun {a b A B} h1 h2 => Tt_key_part_inj h1 h2) ha.2 hb.2
    rw [this]

theorem TypesSameTy_proof : TypesSameTy := by
  intro a b T U ha hb
  exact Tt_decides (spec_mono (Tt_same_ty a b) fun r hr => hr.trans (Tt_ty_inj ha hb))

end Lemma.Link
