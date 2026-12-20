module
public import Proofs.Plan.OccApps
public import Proofs.Plan.OccurrenceStorage
public import Specification.Ir.ApplicationStorage

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open plan.occurrences

/-- The count and the emission loop select precisely the same operands.
Only the presence of the target matters for the reservation. -/
private theorem contributes {rp ra} {o : Occurrence} {e : Expr × Bool × Ann}
    (dl : Nat) (rep : OccurrenceRep rp ra o e) :
    ∃ r, applied_definition rp o.expr = ok r ∧
      (appsOf dl [e]).length = if r.isSome then 1 else 0 := by
  obtain ⟨r,call,post⟩ := applied_definition_spec rp o.expr rep.1
  refine ⟨r,call,?_⟩
  rcases e with ⟨x,b,a⟩
  cases x with
  | apply =>
    obtain ⟨w,rfl,_⟩ := post
    simp [appsOf]
  | _ => simp [appsOf,show r = none from post]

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

theorem count_inner {rp ra} (dl : Nat) (occ : alloc.vec.Vec Occurrence)
    (O : List (Expr × Bool × Ann)) (rel : List.Forall₂ (OccurrenceRep rp ra) occ.val O)
    (pre : Nat) (fits : pre + (appsOf dl O).length ≤ Usize.max)
    (start : Usize) (hstart : start.val = pre) :
    application_count_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root start occ 0#usize
      ⦃ r => r.val = pre + (appsOf dl O).length ⦄ := by
  have length := rel.length_eq
  unfold application_count_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧
      q.1.val = pre + (appsOf dl (O.take q.2.val)).length)
  · rintro ⟨n,i⟩ ⟨valid,count⟩
    dsimp only at valid count ⊢
    unfold application_count_loop0_loop0.body
    by_cases h : i < alloc.vec.Vec.len occ
    · have lt : i.val < occ.val.length := by scalar_tac
      have inside : i.val < O.length := by omega
      obtain ⟨r,call,inc⟩ := contributes dl (forall₂_getElem rel lt inside)
      have next : (appsOf dl (O.take (i.val + 1))).length =
          (appsOf dl (O.take i.val)).length + (appsOf dl [O[i.val]]).length := by
        rw [List.take_add_one,List.getElem?_eq_getElem inside]
        simp [appsOf,List.filterMap_append]
      have bound : pre + (appsOf dl (O.take (i.val + 1))).length ≤ Usize.max := by
        have eq := congrArg (fun xs => (appsOf dl xs).length) (List.take_append_drop (i.val + 1) O)
        simp only [appsOf,List.filterMap_append,List.length_append] at eq fits ⊢
        omega
      have get : occ[i.val]? = some occ.val[i.val] := List.getElem?_eq_getElem lt
      simp only [h,↓reduceIte,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,get,bind_ok]
      rw [call]
      simp only [bind_ok]
      cases r with
      | none =>
        simp at inc
        simp [core.option.Option.is_some]
        step as ⟨j,hj⟩
        exact ⟨by omega,by rw [hj,next,inc]; omega,by omega⟩
      | some x =>
        simp at inc
        simp [core.option.Option.is_some]
        step as ⟨n',hn⟩
        step as ⟨j,hj⟩
        exact ⟨by omega,by rw [hj,next,inc]; omega,by omega⟩
    · have done : i.val = O.length := by scalar_tac
      simp only [h,↓reduceIte,spec_ok]
      simpa [done] using count
  · simp [appsOf,hstart]

theorem count_applications {rp ra P A} (hin : PlanInputs rp ra P A)
    (occurrences : Slice (alloc.vec.Vec Occurrence))
    (stored : OccsRep rp ra P A occurrences.val P.definitions.length) :
    application_count rp occurrences ⦃ r => r.val = (P.applications A).length ⦄ := by
  have hlenD := hin.1.1.length_eq
  have hfit := hin.2.2.2.2.2.1.2.1
  have hroom := nodeLimit_room.1
  unfold application_count application_count_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = ((P.definitions.zipIdx.take q.2.val).flatMap fun p =>
        appsOf p.2 (p.1.occs A p.2)).length)
  · rintro ⟨o,j⟩ ⟨hj,ho⟩
    dsimp only at hj ho ⊢
    unfold application_count_loop0.body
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
      have hOrel : List.Forall₂ (OccurrenceRep rp ra) occ.val (D.occs A j.val) := by
        have rel := forall₂_getElem stored valid (by simp [hjP])
        simpa [List.getElem_range,occsAt,hD,occ] using rel
      have item : occurrences.val[j.val]? = some occ := List.getElem?_eq_getElem valid
      simp only [slice_at j item,bind_ok]
      obtain ⟨hflat,_,hB⟩ := application_prefix A hfit hD
      rw [List.length_append] at hB
      step with count_inner j.val occ _ hOrel _ hB o ho as ⟨out,hout⟩
      step as ⟨d1,hd1⟩
      refine ⟨by omega,?_,by omega⟩
      rw [hd1,hflat,List.length_append,hout]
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
    (occurrences : Slice (alloc.vec.Vec Occurrence))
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
