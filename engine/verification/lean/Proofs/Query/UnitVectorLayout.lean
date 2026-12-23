module
public import Proofs.Query.UnitVectorStages
public import Proofs.Heap.Draft

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

theorem site_rows_le (flags : List Bool) (defs : List ir.program.Definition) (k : Nat) :
    (siteRest flags defs k).length ≤ defRowsFrom defs k := by
  by_cases lt : k < defs.length
  case neg => simp [siteRest,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lt)]
  have tail := site_rows_le flags defs (k + 1)
  have size : defs.length - k = (defs.length - (k + 1)) + 1 := by omega
  unfold siteRest
  rw [size,List.range'_succ,List.flatMap_cons,List.length_append,List.getElem?_eq_getElem lt]
  rw [defRowsFrom,List.drop_eq_getElem_cons lt,List.map_cons,List.sum_cons]
  refine Nat.add_le_add ?_ tail
  split
  · exact (flatMap_rowUnits_length k defs[k]).le
  · simp
termination_by defs.length - k
decreasing_by omega

theorem candidate_rows_le {ctx : context.Ctx} {P : Program} {A : Annotations}
    {d l : Usize} {units : alloc.vec.Vec (Usize × Usize × Usize)}
    (selected : CandidateRun ctx P A d l units) :
    units.val.length ≤ defRowsFrom ctx.program.definitions.val 0 := by
  obtain ⟨_,_,flags,_,_,-,-,-,-,-,-,-,inv⟩ := selected
  exact inv.2.2.2.1.trans (site_rows_le flags _ 0)

theorem measure_vector_room {bits stride count : Nat} (width : bits = Usize.numBits)
    (len : count ≤ measureLimit) (size : stride ≤ 48) :
    count * stride < 2 ^ (bits - 1) := by
  have bound : measureLimit ≤ measuresRoom + 1 := Nat.min_le_right _ _
  have lim : Usize.max = 2 ^ bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have sizes : bits = 32 ∨ bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  refine lt_of_le_of_lt (Nat.mul_le_mul len size) ?_
  rcases sizes with eq | eq <;> rw [eq] at lim ⊢ <;> omega

theorem dimension_coefficients {P : Program} {dims : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide))}
    {units : alloc.vec.Vec (Usize × Usize × Usize)}
    (space : DimRoom P.measures.length) (ok : List.Forall₂ (DimOk P) dims.val units.val) :
    (∀ w ∈ dims.val, ∀ p ∈ w.val, p.1.val < measureLimit) ∧
    ∀ w ∈ dims.val, CoefficientsFit w.deref := by
  constructor
  · intro w hw p hp
    obtain ⟨_,_,dim⟩ := dimOk_mem ok hw
    exact ((dim.1.2 p hp).1).trans_le space.2.2
  · intro w hw
    obtain ⟨_,_,dim⟩ := dimOk_mem ok hw
    unfold CoefficientsFit
    rw [deref_val]
    exact ⟨fun p hp => ⟨(dim.1.2 p hp).2.1,small_wide space dim.1 p hp⟩,
      dim.1.1.imp (fun h => Nat.ne_of_lt h)⟩

theorem target_coefficients {dim : Slice (Usize × I64)} {D : Dimension}
    {target : alloc.vec.Vec (Usize × plan.measures.Wide)}
    (h : DimListRep dim.val D) (ok : List.Forall₂ TgtOk target.val dim.val) :
    (∀ p ∈ target.val, p.1.val < measureLimit) ∧ CoefficientsFit target.deref := by
  unfold CoefficientsFit
  rw [deref_val]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,eq⟩ := tgt_mem ok hp
    rw [eq.1]
    exact (h.2.1 q hq).1
  · intro p hp
    obtain ⟨q,hq,eq⟩ := tgt_mem ok hp
    refine ⟨eq.2.1,?_⟩
    rw [← wint_natAbs,eq.2.2]
    apply small_of_le (e := 63)
    · scalar_tac
    · have := wideLimbs_bounds
      omega
  · rw [keysN_tgt ok]
    exact h.1.imp (fun h => Nat.ne_of_lt h)

end Lemma.Ir.Execution
