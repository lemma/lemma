module
public import Proofs.Common
public import Proofs.Plan.RoomCount
public import Proofs.Plan.TypesWf2

/-! The largest identifier in a type. The scans run on every node, including
unused nodes. Their bound describes each type that the node represents. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

theorem largest_set_spec (ds : alloc.vec.Vec Usize) :
    plan.room.largest_id (alloc.vec.Vec.deref ds) ⦃ r =>
      ∀ s, SetRep ds s → ∀ n, r.val ≤ n ↔ ∀ d ∈ s, d ≤ n ⦄ := by
  refine spec_mono (largest_id_spec _) ?_
  intro r hr s hs n
  rw [hr, hs.2.2, deref_val]
  simp [ids]

theorem largest_measure_spec (m : ir.syntax.Meas) :
    plan.room.largest_measure m ⦃ r => ∀ x, MeasRep m x → ∀ n, r.val ≤ n ↔ x.Below n ⦄ := by
  cases m with
  | Ratio =>
    simp only [plan.room.largest_measure, spec_ok]
    intro x h
    cases x <;> simp_all [MeasRep, Meas.Below]
  | Dimension d =>
    refine spec_mono (largest_dimension_spec d) ?_
    intro r hr x h n
    cases x with
    | ratio => cases h
    | dimension dim =>
      rw [hr, Meas.Below]
      constructor
      · intro all i hi
        obtain ⟨p, hp, rfl⟩ := (Tt_dim_support h i).mp hi
        exact all p hp
      · intro all p hp
        exact all _ ((Tt_dim_support h _).mpr ⟨p, hp, rfl⟩)

theorem largest_part_spec (p : ir.syntax.Part) :
    plan.room.largest_part p ⦃ r => ∀ x, PartRep p x → ∀ n, r.val ≤ n ↔ x.Below n ⦄ := by
  cases p <;> simp only [plan.room.largest_part, spec_ok]
  case Measure m =>
    refine spec_mono (largest_measure_spec m) ?_
    intro r hr x h
    cases x <;> first | exact hr _ h | cases h
  all_goals intro x h; cases x <;> simp_all [PartRep, Part.Below]

theorem largest_key_spec (k : ir.syntax.KeyPart) :
    (match k with
      | .Plain p => plan.room.largest_part p
      | .Range p => plan.room.largest_part p) ⦃ r =>
        ∀ x, KeyPartRep k x → ∀ n, r.val ≤ n ↔ x.Below n ⦄ := by
  cases k <;> refine spec_mono (largest_part_spec _) ?_ <;> intro r hr x h
  all_goals cases x <;> first | exact hr _ h | cases h

theorem largest_keys_spec (ks : Slice ir.syntax.KeyPart) :
    plan.room.largest_key_part ks ⦃ r => ∀ xs, List.Forall₂ KeyPartRep ks.val xs →
      ∀ n, r.val ≤ n ↔ ∀ x ∈ xs, x.Below n ⦄ := by
  unfold plan.room.largest_key_part plan.room.largest_key_part_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ks.val.length - q.2.val)
    (inv := fun q => ∀ xs, List.Forall₂ KeyPartRep ks.val xs →
      Prefix xs (fun x n => x.Below n) q.2.val q.1.val)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_key_part_loop.body
    have len : (Slice.len ks).val = ks.val.length := by simp
    by_cases h : i < Slice.len ks
    · have hlt : i.val < ks.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      simp only [h, ↓reduceIte, typ_slice_index _ i _ get, bind_ok]
      step with largest_key_spec ks.val[i.val] as ⟨part, hp⟩
      step with larger_spec m part as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      intro xs rel
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rel get
      rw [hj, hn]
      exact (prev xs rel).next hx (hp x hr)
    · have stop : ks.val.length ≤ i.val := by scalar_tac
      simp only [h, ↓reduceIte, spec_ok]
      intro xs rel
      rw [rel.length_eq] at stop
      simpa only [Prefix, List.take_of_length_le stop] using prev xs rel
  · simp [Prefix]

theorem largest_elem_spec (e : ir.syntax.Elem) :
    plan.room.largest_elem e ⦃ r => ∀ x, ElemRep e x → ∀ n, r.val ≤ n ↔ x.Below n ⦄ := by
  cases e <;> simp only [plan.room.largest_elem, spec_ok]
  case Measure m =>
    refine spec_mono (largest_measure_spec m) ?_
    intro r hr x h
    cases x <;> first | exact hr _ h | cases h
  case Range ro =>
    cases ro with
    | Number =>
      simp only [spec_ok]
      intro x h
      cases x <;> try cases h
      case range y => cases y <;> simp_all [ElemRep, RangeOfRep, Elem.Below, RangeOf.Below]
    | Measure m =>
      refine spec_mono (largest_measure_spec m) ?_
      intro r hr x h
      cases x <;> try cases h
      case range y => cases y <;> first | exact hr _ h | cases h
  case Inst ds =>
    refine spec_mono (largest_set_spec ds) ?_
    intro r hr x h
    cases x <;> first | exact hr _ h | cases h
  case Row d =>
    intro x h
    cases x with
    | row y => simp [Elem.Below, show d.val = y from h.1]
    | _ => cases h
  all_goals intro x h; cases x <;> simp_all [ElemRep, Elem.Below]

theorem largest_ty_spec (t : ir.syntax.Ty) :
    plan.room.largest_ty t ⦃ r => ∀ x, TyRep t x → ∀ n, r.val ≤ n ↔ x.Below n ⦄ := by
  cases t with
  | Elem e | List e =>
    refine spec_mono (largest_elem_spec e) ?_
    intro r hr x h
    cases x <;> first | exact hr _ h | cases h
  | Keyed ds ps =>
    unfold plan.room.largest_ty
    step with largest_set_spec ds as ⟨d, hd⟩
    step with largest_keys_spec (alloc.vec.Vec.deref ps) as ⟨k, hk⟩
    refine spec_mono (larger_spec d k) ?_
    intro r hr x h n
    cases x with
    | keyed s qs =>
      rw [hr, max_le_iff, hd s h.1, hk qs (by rw [deref_val]; exact h.2)]
      rfl
    | _ => cases h

end Lemma.Link.PlanRoom
