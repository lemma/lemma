module
public import Proofs.Plan.OccApps
public import Proofs.Plan.OccurrenceStorage
public import Specification.Ir.ApplicationStorage

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open plan.occurrences

theorem apps_names_length (dl : Nat) (O : List (Expr × Bool × Ann)) :
    (appsOf dl O).length = (O.filterMap fun o => scopeA_nameOf o.1).length := by
  unfold appsOf
  induction O with
  | nil => rfl
  | cons o os ih =>
    rcases o with ⟨e,b,a⟩
    rw [List.filterMap_cons,List.filterMap_cons]
    cases e <;> first | exact ih | exact congrArg Nat.succ ih

theorem application_layout {P : Program} {A : Annotations} {stride : Nat}
    (fit : Annotations.Fits P A) (small : stride ≤ 6 * (Usize.numBits / 8)) :
    (P.applications A).length * stride < 2 ^ (Usize.numBits - 1) := by
  have bound := lt_of_le_of_lt (apps_total_le P A) fit.2.1
  have width : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rcases System.Platform.numBits_eq with bits | bits
  · have room := nodeLimit_room.1
    rw [width,bits] at small
    apply layout_of_room _ (by omega)
    unfold nodeLimit at bound
    rw [wordLimit_usize] at bound
    omega
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
    rw [width,bits]
    unfold nodeLimit nameLimit at bound
    omega

theorem count_applications {rp ra P A} (hin : PlanInputs rp ra P A)
    (occurrences : Slice CheckedWalk)
    (stored : OccsRep rp ra P A occurrences.val P.definitions.length) :
    application_count rp occurrences ⦃ r => r.val = (P.applications A).length ⦄ := by
  have hlenD := hin.1.1.length_eq
  have hfit := hin.2.2.2.2.2.1.2.1
  have hroom := nodeLimit_room.1
  unfold application_count application_count_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = ((P.definitions.zipIdx.take q.2.val).flatMap fun p =>
        appsOf p.2 (p.1.occs A p.2)).length)
  · rintro ⟨o,j⟩ ⟨hj,ho⟩
    dsimp only at hj ho ⊢
    unfold application_count_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < rp.definitions.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hjP : j.val < P.definitions.length := by omega
      obtain ⟨D,hD⟩ : ∃ D, P.definitions[j.val]? = some D := ⟨_,List.getElem?_eq_getElem hjP⟩
      have length := stored.length_eq
      rw [List.length_range] at length
      have valid : j.val < occurrences.val.length := by omega
      let occ := occurrences.val[j.val]
      have hOrel : occ.count.val = (appsOf j.val (D.occs A j.val)).length := by
        have rel := forall₂_getElem stored valid (by simp [hjP])
        simp only [List.getElem_range] at rel
        rw [apps_names_length,← scopeA_names_eq]; exact (rel D hD).2.1
      have item : occurrences.val[j.val]? = some occ := List.getElem?_eq_getElem valid
      simp only [slice_at j item,bind_ok]
      obtain ⟨hflat,_,hB⟩ := application_prefix A hfit hD
      rw [List.length_append] at hB
      step as ⟨out,hout⟩
      step as ⟨d1,hd1⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hd1,hflat,List.length_append,hout,ho,hOrel]
    · rename_i hc
      have h1 : rp.definitions.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjn : j.val = P.definitions.length := by omega
      simp only [spec_ok]
      rw [hjn,List.take_of_length_le (by simp)] at ho
      rw [applications_eq]
      exact ho
  · simp

/-- The measured length bounds every intermediate write, and the final
length equals it. A non-application leaves the vector untouched. -/
theorem application_storage {rp ra P A} (hin : PlanInputs rp ra P A)
    (occurrences : Slice CheckedWalk)
    (stored : OccsRep rp ra P A occurrences.val P.definitions.length) :
    ∃ n, application_count rp occurrences = ok n ∧ n.val = (P.applications A).length ∧
      ∃ result, applications_of rp occurrences (alloc.vec.Vec.new _) = ok result ∧
        AppHistory rp occurrences n.val (alloc.vec.Vec.new _,0#usize) result ∧
        result.val.length = n.val ∧ List.Forall₂ (ApplicationRep rp ra) result.val (P.applications A) := by
  obtain ⟨n,count,exactCount⟩ := spec_imp_exists (count_applications hin occurrences stored)
  obtain ⟨out,run,history,rel⟩ := spec_imp_exists
    (apps_outer_spec hin hin.2.2.2.2.2.1.2.1 (alloc.vec.Vec.new _) 0#usize (Nat.zero_le _)
      (by simp) occurrences stored)
  exact ⟨n,count,exactCount,out,run,exactCount.symm ▸ history,rel.length_eq.trans exactCount.symm,rel⟩

end Lemma.Link
