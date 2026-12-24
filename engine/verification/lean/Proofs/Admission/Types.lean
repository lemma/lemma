module
public import Proofs.Admission.Ordered
public import Proofs.Plan.TypesWf2

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem labelFit {x : Usize} (small : x.val ≤ stepRoom / 2)
    (named : x.val < nameLimit) : x.val < measureLimit :=
  lt_measureLimit named (by omega)

theorem decode_set {xs : alloc.vec.Vec Usize} {n : Usize}
    (valid : plan.admission.ids (alloc.vec.Vec.deref xs) = ok true)
    (max : plan.room.largest_id (alloc.vec.Vec.deref xs) = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    ∃ ds, SetRep xs ds ∧ (∀ d ∈ ds, d < nameLimit) ∧ ds.card < nameLimit := by
  unfold plan.admission.ids at valid
  simp only [input_named,bind_ok] at valid
  obtain ⟨len,order⟩ := ordered_ids valid
  have info := OrderedAt.all (xs := (alloc.vec.Vec.deref xs).val) (id := (·.val))
    (good := fun _ => True) (by simpa using order)
  obtain ⟨top,call,covers⟩ := spec_imp_exists (largest_id_spec (alloc.vec.Vec.deref xs))
  cases ok_injective (call.symm.trans max)
  rw [deref_val] at info covers
  have all : ∀ x ∈ ids xs, x < nodeLimit := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (labelFit ((covers _).mp bound j hj) (info.2 j hj).1).trans_le measureLimit_le_nodeLimit
  refine ⟨(ids xs).toFinset,⟨info.1,all,rfl⟩,?_,?_⟩
  · intro j hj
    exact (all j (List.mem_toFinset.mp hj)).trans_le (Nat.min_le_left _ _)
  · apply lt_of_le_of_lt (List.toFinset_card_le _)
    simpa [ids] using of_decide_eq_true len

theorem decode_dimension {xs : alloc.vec.Vec (Usize × I64)} {n : Usize}
    (valid : plan.admission.measure (.Dimension xs) = ok true)
    (max : plan.room.largest_measure (.Dimension xs) = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    ∃ d, DimRep xs d ∧ (Meas.dimension d).Named ∧ (Meas.dimension d).Counted := by
  unfold plan.admission.measure at valid
  simp only [input_named,bind_ok] at valid
  obtain ⟨len,order⟩ := ordered_dim valid
  have info := OrderedAt.all (xs := xs.val) (id := (·.1.val))
    (good := fun p => p.2.val ≠ 0) (by simpa using order)
  obtain ⟨top,call,covers⟩ := spec_imp_exists (largest_dimension_spec xs)
  cases ok_injective (call.symm.trans max)
  have shape : DimShape xs.val :=
    ⟨List.pairwise_map.mp info.1,fun p hp => (info.2 p hp).2⟩
  have rep : DimListRep xs.val (dimOf xs.val) := Tt_dimRep_iff.mpr
    ⟨shape,fun p hp => labelFit ((covers _).mp bound p hp) (info.2 p hp).1,rfl⟩
  refine ⟨_,rep,⟨?_,?_⟩,?_⟩
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := (Tt_dim_support rep m).mp hm
    exact (info.2 p hp).1
  · intro m
    rw [rep.2.2 m]
    cases xs.val.find? (fun p => p.1.val == m) with
    | none => simp
    | some p =>
      simp only [Option.map_some,Option.getD_some]
      scalar_tac
  · have subset : (dimOf xs.val).support ⊆ (xs.val.map (·.1.val)).toFinset := by
      intro m hm
      exact List.mem_toFinset.mpr (List.mem_map.mpr ((Tt_dim_support rep m).mp hm))
    apply lt_of_le_of_lt ((Finset.card_le_card subset).trans (List.toFinset_card_le _))
    simpa using of_decide_eq_true len

theorem decode_measure {m : ir.syntax.Meas} {n : Usize}
    (valid : plan.admission.measure m = ok true)
    (max : plan.room.largest_measure m = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    ∃ d, MeasRep m d ∧ d.Named ∧ d.Counted := by
  cases m with
  | Ratio => exact ⟨.ratio,True.intro,True.intro,True.intro⟩
  | Dimension xs =>
    obtain ⟨d,h,n,c⟩ := decode_dimension valid max bound
    exact ⟨.dimension d,h,n,c⟩

theorem decode_element {e : ir.syntax.Elem} {n : Usize}
    (valid : plan.admission.element e = ok true)
    (max : plan.room.largest_elem e = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    ∃ d, ElemRep e d ∧ d.Named ∧ d.Counted := by
  cases e with
  | Boolean => exact ⟨.boolean,True.intro,True.intro,True.intro⟩
  | Text => exact ⟨.text,True.intro,True.intro,True.intro⟩
  | Number => exact ⟨.number,True.intro,True.intro,True.intro⟩
  | Measure m =>
    obtain ⟨d,h,n,c⟩ := decode_measure (m := m) valid max bound
    exact ⟨.measure d,h,n,c⟩
  | Range r =>
    cases r with
    | Number => exact ⟨.range .number,True.intro,True.intro,True.intro⟩
    | Measure m =>
      obtain ⟨d,h,n,c⟩ := decode_measure (m := m) valid max bound
      exact ⟨.range (.measure d),h,n,c⟩
  | Inst xs =>
    obtain ⟨d,h,n,c⟩ := decode_set (xs := xs) valid max bound
    exact ⟨.inst d,h,n,c⟩
  | Row d =>
    have named : d.val < nameLimit := by
      simpa [plan.admission.element,input_named,ok.injEq] using valid
    cases ok_injective (show ok d = ok n from max)
    exact ⟨.row n.val,⟨rfl,(labelFit bound named).trans_le measureLimit_le_nodeLimit⟩,named,True.intro⟩

end Lemma.Link.Admission
