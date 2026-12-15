module
public import Proofs.Plan.TypesSame3
public import Proofs.Plan.TypesBuiltin

/-! Package PT-T: the clones of `engine/src/core/plan/types.rs` return their argument
(`TypesCloneElem`, `TypesCloneTy`, `TypesCloneKeyParts`), and `single`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_to_vec {α : Type} (inst : core.clone.Clone α) (h : ∀ x, inst.clone x = ok x)
    (v : alloc.vec.Vec α) :
    alloc.slice.Slice.to_vec inst (alloc.vec.Vec.deref v) = ok v := by
  have := alloc.slice.Slice.to_vec_spec inst (alloc.vec.Vec.deref v) (fun x _ => h x)
  obtain ⟨r, hr, hs⟩ := Tt_ok_of_spec this
  rw [hr]
  congr 1
  apply alloc.vec.Vec.ext
  have := congrArg Slice.val hs
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm

theorem Tt_clone_meas (m : ir.syntax.Meas) : plan.types.clone_meas m = ok m := by
  cases m with
  | Ratio => simp [plan.types.clone_meas]
  | Dimension d =>
    simp only [plan.types.clone_meas]
    rw [Tt_to_vec (BuiltinClone (Usize × I64)) (Tt_builtin_clone _) d]
    simp

theorem Tt_clone_range_of (r : ir.syntax.RangeOf) : plan.types.clone_range_of r = ok r := by
  cases r with
  | Number => simp [plan.types.clone_range_of]
  | Measure m => simp [plan.types.clone_range_of, Tt_clone_meas]

theorem Tt_clone_part (p : ir.syntax.Part) : plan.types.clone_part p = ok p := by
  cases p <;> simp [plan.types.clone_part, Tt_clone_meas]

theorem Tt_clone_key_part (p : ir.syntax.KeyPart) : plan.types.clone_key_part p = ok p := by
  cases p <;> simp [plan.types.clone_key_part, Tt_clone_part]

theorem Tt_eq_of_spec {α : Type} {r : Result α} {a : α} (h : r ⦃ y => y = a ⦄) : r = ok a := by
  obtain ⟨x, hx, rfl⟩ := Tt_ok_of_spec h
  exact hx

theorem TypesCloneKeyParts_proof : TypesCloneKeyParts := by
  intro ps
  unfold plan.types.clone_key_parts plan.types.clone_key_parts_loop
  apply Tt_eq_of_spec
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec ir.syntax.KeyPart × Usize) => ps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ps.val.length ∧ q.1.val = ps.val.take q.2.val)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    unfold plan.types.clone_key_parts_loop.body
    simp only at hi ho ⊢
    split_ifs with h
    · have hl : i.val < ps.val.length := by simpa [alloc.vec.Vec.deref] using h
      step as ⟨kp, hkp⟩
      rw [Tt_clone_key_part]
      have hlen : out.val.length < Usize.max := by
        rw [ho, List.length_take]; have := ps.property; omega
      step as ⟨out', hout'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hout', ho, hi', List.take_succ_eq_append_getElem hl]
      have : kp = ps.val[i.val] := by
        rw [hkp]; simp [alloc.vec.Vec.deref]
      simp [this]
    · simp only [spec_ok]
      have : i.val = ps.val.length := by
        have : ¬ i.val < ps.val.length := by simpa [alloc.vec.Vec.deref] using h
        omega
      apply alloc.vec.Vec.ext
      rw [ho, this]
      simp
  · simp [alloc.vec.Vec.new]

theorem Tt_clone_usize (x : Usize) : core.clone.CloneUsize.clone x = ok x := by
  simp

theorem TypesCloneElem_proof : TypesCloneElem := by
  intro e
  cases e with
  | Boolean => simp [plan.types.clone_elem]
  | Number => simp [plan.types.clone_elem]
  | Text => simp [plan.types.clone_elem]
  | Measure m => simp [plan.types.clone_elem, Tt_clone_meas]
  | Range r => simp [plan.types.clone_elem, Tt_clone_range_of]
  | Inst s =>
    simp only [plan.types.clone_elem]
    rw [Tt_to_vec core.clone.CloneUsize Tt_clone_usize s]
    simp
  | Row d => simp [plan.types.clone_elem]

theorem TypesCloneTy_proof : TypesCloneTy := by
  intro t
  cases t with
  | Elem e => simp [plan.types.clone_ty, TypesCloneElem_proof e]
  | List e => simp [plan.types.clone_ty, TypesCloneElem_proof e]
  | Keyed s ps =>
    simp only [plan.types.clone_ty]
    rw [Tt_to_vec core.clone.CloneUsize Tt_clone_usize s, TypesCloneKeyParts_proof ps]
    simp

theorem Tt_extend_usize (v : alloc.vec.Vec Usize) (s : Slice Usize)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := core.clone.CloneUsize.clone) (l := s.val)
    (fun x _ => Tt_clone_usize x)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

theorem TypesSingle_proof : TypesSingle := by
  intro d n hd
  have h := Tt_extend_usize (alloc.vec.Vec.new Usize) (Array.make 1#usize [d] (by simp)).to_slice
    (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := Tt_ok_of_spec h
  have h1 : plan.types.single d = .ok v := by
    unfold plan.types.single
    simpa [lift] using hv
  have h2 : v.val = [d] := by simpa using hp
  refine ⟨v, h1, ?_, ?_, ?_⟩
  · simp [ids, h2]
  · intro x hx; simp [ids, h2] at hx; rw [hx, hd.1]; exact hd.2
  · simp [ids, h2, hd.1]

end Lemma.Link
