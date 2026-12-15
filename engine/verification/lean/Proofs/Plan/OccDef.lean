module
public import Proofs.Plan.OccWalk
public import Proofs.Plan.Pl2Roots

/-! `definition_occurrences` and `applications` of `engine/src/core/plan/occurrences.rs`: the occurrences
of the roots of a definition, one root after the other, and the applications among the occurrences
of the definitions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The loop that copies the occurrences of one root to the end of the output. -/
theorem copy_occ_loop_spec (occ out : alloc.vec.Vec plan.occurrences.Occurrence) (k : Usize)
    (hk : k.val ≤ occ.val.length) (hb : out.val.length + (occ.val.length - k.val) < Usize.max) :
    plan.occurrences.definition_occurrences_loop0_loop0 out occ k ⦃ r =>
      r.val = out.val ++ occ.val.drop k.val ⦄ := by
  unfold plan.occurrences.definition_occurrences_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Occurrence × Usize) =>
      occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧
      q.1.val.length + (occ.val.length - q.2.val) = out.val.length + (occ.val.length - k.val) ∧
      out.val ++ occ.val.drop k.val = q.1.val ++ occ.val.drop q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    unfold plan.occurrences.definition_occurrences_loop0_loop0.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < occ.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hg : occ[j.val]? = some occ.val[j.val] := List.getElem?_eq_getElem hj'
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hg, bind_ok]
      have hol : o.val.length < Usize.max := by omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ho1]; simp; omega
      · rw [ho1, hj1, he, List.drop_eq_getElem_cons hj']
        simp
    · rename_i hc
      have h1 : occ.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      simp only [spec_ok]
      rw [he, List.drop_of_length_le h1]
      simp
  · exact ⟨hk, rfl, rfl⟩


/-- The occurrences of the roots are no more than the nodes of the evidence of the roots. -/
theorem rootsOcc_length_le (Rs : List (Option Nat × Expr × Ann)) (F : Nat) :
    (Rs.flatMap fun x => Expr.occ F x.2.2 x.2.1).length ≤ (Rs.map fun x => x.2.2.size).sum := by
  rw [List.length_flatMap]
  apply List.sum_le_sum
  intro x _
  exact occ_length_le F x.2.2 x.2.1

theorem rootsOcc_take_length_le (Rs : List (Option Nat × Expr × Ann)) (F j : Nat) :
    ((Rs.take j).flatMap fun x => Expr.occ F x.2.2 x.2.1).length ≤
      (Rs.map fun x => x.2.2.size).sum := by
  have h1 := rootsOcc_length_le (Rs.take j) F
  have h2 := congrArg (fun l : List (Option Nat × Expr × Ann) => (l.map fun x => x.2.2.size).sum)
    (List.take_append_drop j Rs)
  simp only [List.map_append, List.sum_append] at h2
  omega

/-- The loop over the roots of a definition. -/
theorem def_occ_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (F : Nat) (frames : U128)
    (hF : frames.val = Nat.min F planCap) (roots : alloc.vec.Vec plan.occurrences.Root)
    (Rs : List (Option Nat × Expr × Ann))
    (hR : List.Forall₂ (RootEntryRep rp ra) roots.val Rs) (hH : ∀ x ∈ Rs, P.HasExpr x.2.1)
    (hB : (Rs.map fun x => x.2.2.size).sum < Usize.max)
    (out : alloc.vec.Vec plan.occurrences.Occurrence) (i : Usize)
    (hi : i.val ≤ roots.val.length)
    (hout : List.Forall₂ (OccurrenceRep rp ra) out.val
      ((Rs.take i.val).flatMap fun x => Expr.occ F x.2.2 x.2.1)) :
    plan.occurrences.definition_occurrences_loop0 rp ra frames roots out i ⦃ r =>
      List.Forall₂ (OccurrenceRep rp ra) r.val (Rs.flatMap fun x => Expr.occ F x.2.2 x.2.1) ⦄ := by
  have hRl : roots.val.length = Rs.length := hR.length_eq
  unfold plan.occurrences.definition_occurrences_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Occurrence × Usize) =>
      roots.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ roots.val.length ∧
      List.Forall₂ (OccurrenceRep rp ra) q.1.val
        ((Rs.take q.2.val).flatMap fun x => Expr.occ F x.2.2 x.2.1))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.occurrences.definition_occurrences_loop0.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < roots.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hg : roots[j.val]? = some roots.val[j.val] := List.getElem?_eq_getElem hj'
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hg, bind_ok]
      have hjR : j.val < Rs.length := by omega
      have hrep := forall₂_getElem hR hj' hjR
      have hxm : Rs[j.val] ∈ Rs := List.getElem_mem hjR
      obtain ⟨v, hv, hvrel⟩ := Produce.occurrences_proof rp ra P A frames roots.val[j.val].expr
        roots.val[j.val].ann F Rs[j.val].2.1 Rs[j.val].2.2 hin (hH _ hxm) hF hrep.1 hrep.2
      rw [hv]
      simp only [bind_ok]
      have hl1 := hvrel.length_eq
      have hl2 := ho.length_eq
      have hsum := rootsOcc_take_length_le Rs F (j.val + 1)
      have hxtake : Rs.take (j.val + 1) = Rs.take j.val ++ [Rs[j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjR]; simp
      have hflat : ((Rs.take (j.val + 1)).flatMap fun x => Expr.occ F x.2.2 x.2.1) =
          ((Rs.take j.val).flatMap fun x => Expr.occ F x.2.2 x.2.1) ++
            Expr.occ F Rs[j.val].2.2 Rs[j.val].2.1 := by
        rw [hxtake, List.flatMap_append, List.flatMap_singleton]
      have hcopy := copy_occ_loop_spec v o 0#usize (Nat.zero_le _) (by
        rw [hflat] at hsum
        simp only [List.length_append] at hsum
        have : (0#usize).val = 0 := rfl
        omega)
      step with hcopy as ⟨out1, hout1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1, hflat, hout1]
      exact List.rel_append ho (by simpa using hvrel)
    · rename_i hc
      have h1 : roots.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjn : j.val = roots.val.length := by omega
      simp only [spec_ok]
      rw [hjn, hRl, List.take_length] at ho
      exact ho
  · exact ⟨hi, hout⟩


theorem sum_flatMap_nat {α β : Type _} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

/-- The nodes of the evidence of the roots of one definition are among those of the program. -/
theorem rootsOf_size_le_spot {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) :
    ((D.rootsOf A dl).map fun x => x.2.2.size).sum ≤ Annotations.spotNodes P A := by
  have hmem : (D, dl) ∈ P.definitions.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hD
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : Definition × Nat =>
    (p.1.members.map fun m => (A.member p.2 m.label).size).sum +
      (p.1.tables.map fun t => (t.rows.map fun r => (A.size p.2 t.measure r.name).size).sum).sum)
    hmem)
  refine le_trans (le_of_eq ?_) hle
  simp only [Definition.rootsOf, List.map_append, List.sum_append, List.map_map]
  rw [sum_flatMap_nat]
  simp [List.map_map, Function.comp_def]

theorem rootsOf_hasExpr {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) : ∀ x ∈ D.rootsOf A dl, P.HasExpr x.2.1 := by
  intro x hx
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  unfold Definition.rootsOf at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inl ⟨m, hm, Relation.ReflTransGen.refl⟩⟩
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inr ⟨t, ht, r, hr, Or.inl Relation.ReflTransGen.refl⟩⟩

/-- `Produce.definitionOccurrences`, as it is stated. -/
theorem Produce.definitionOccurrences_proof : Produce.definitionOccurrences := by
  intro rp ra P A d frames F dl D hin hd hD hF
  have hspot := rootsOf_size_le_spot (A := A) hD
  have hrep := hin.2.2.2.2.1
  have hsn := hin.2.2.2.2.2.2
  have hmax := pl2_usize_max_64 hrep.1
  have hB : ((D.rootsOf A dl).map fun x => x.2.2.size).sum < Usize.max := by
    unfold nameLimit at hsn
    omega
  have key : plan.occurrences.definition_occurrences rp ra d frames ⦃ r =>
      List.Forall₂ (OccurrenceRep rp ra) r.val (D.occs A dl F) ⦄ := by
    unfold plan.occurrences.definition_occurrences
    step with roots_of_spec rp ra P A hin d dl D hd hD as ⟨roots, hroots⟩
    have := def_occ_loop_spec hin F frames hF roots (D.rootsOf A dl) hroots
      (rootsOf_hasExpr hD) hB (alloc.vec.Vec.new plan.occurrences.Occurrence) 0#usize
      (Nat.zero_le _) (by simp)
    unfold Definition.occs Definition.roots
    rw [List.flatMap_map]
    exact this
  exact spec_ex key

end Lemma.Link
