module
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.ListsBMerge
public import Proofs.Steps.ListsBKeep

/-! Package S3 part B: `Pure.sortThunks`, the stable sort of the thunks by the operand values of
their keys (`eval.lists.sort_thunks`: a check that the keys are of one kind, then a bottom-up merge
sort of the positions, `Merge.sort_thunks_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `sortThunks` has at most as many thunks as it is given. -/
theorem lb_sortThunks_length (d : Bool) (ts' : List Thunk) (xs : List Value) :
    (sortThunks d ts' xs).length ≤ ts'.length := by
  rw [Merge.sortThunks_eq, List.length_map, Merge.insSort_length]
  omega

theorem pure_sortThunks : Pure.sortThunks := by
  intro ctx heap c d ts ks ts' xs _ hts hks hK
  obtain ⟨K, hK, hx⟩ := hK
  obtain ⟨r, hr, hp⟩ := spec_imp_exists
    (Merge.sort_thunks_spec heap _ d ts ks ts' xs hts hks (Merge.oneKind_of_ordered hK hx))
  exact ⟨r, hr, hp⟩

end Lemma.Link
