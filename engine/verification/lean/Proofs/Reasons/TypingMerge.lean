module
public import Proofs.Reasons.ReportSlots
public import Proofs.Reasons.TypingSizeAdd

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Ir.Execution

namespace Lemma.Link

/-- Updating the secondary flag of a repeated size failure preserves
every occupied slot. The original path and the order stay unchanged. -/
theorem merge_occupied {scan : List plan.reports.Report} {j : Nat} {r : plan.reports.Report}
    (atIndex : scan[j]? = some r) (path : List Usize) (secondary : Bool) :
    (scan.set j (bumpR path secondary r)).map occupiedReport = scan.map occupiedReport := by
  have same : occupiedReport (bumpR path secondary r) = occupiedReport r := by
    unfold bumpR
    split
    · split
      · simp_all [occupiedReport]
      · rfl
    · rfl
  rw [List.map_set,same]
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have fits : j < (scan.map occupiedReport).length := by simpa
  rw [← List.getElem_map (f := occupiedReport) (h := fits)]
  exact List.set_getElem_self fits

/-- The actual scan finds exactly the already reported paths in the suffix.
Whether it succeeds or exhausts the suffix, it consumes no output slot. -/
theorem merge_storage (out : alloc.vec.Vec plan.reports.Report)
    (start : Usize) (path : alloc.vec.Vec Usize) (secondary : Bool)
    (inside : start.val ≤ out.val.length) :
    Spec' (plan.typing_reasons.add_path_loop path secondary out false start)
      (fun result => result.1.val.map occupiedReport = out.val.map occupiedReport ∧
        (result.2 = true ↔ ∃ r ∈ out.val.drop start.val, HasPath path.val r)) := by
  refine Spec'.mono (add_path_loop_spec path secondary (out.val.take start.val)
    (out.val.drop start.val) out (List.take_append_drop ..).symm start
    (by rw [List.length_take, Nat.min_eq_left inside])) ?_
  rintro ⟨after,found⟩ (⟨flag,contents,absent⟩ | ⟨flag,j,r,atIndex,present,contents⟩)
  · simp only at contents flag ⊢
    rw [contents,List.take_append_drop,flag]
    exact ⟨rfl,⟨by simp,fun ⟨x,mem,hit⟩ => (absent x mem hit).elim⟩⟩
  · simp only at contents flag ⊢
    rw [contents,List.map_append,merge_occupied atIndex,← List.map_append,List.take_append_drop,flag]
    exact ⟨rfl,⟨fun _ => ⟨r,List.mem_of_getElem? atIndex,present⟩,fun _ => rfl⟩⟩

end Lemma.Link
