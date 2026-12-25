module
public import Proofs.Bounds.ConditionPasses
public import Proofs.Query.ConditionPool

/-! Guards are caller-supplied memo indices. Candidate IDs originate in
the finite answer rows. An all-path row contributes its bit to each
column but introduces no IDs. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Aeneas.Std Lemma.Link Lemma.eval query.conditions QueryRequired PatternWitness.Work

variable {c : Ctx} {region : Region c} {es : List Entry} {h : heap.Heap} {answers : Answers}
  {guards : List Place} {ids : List Usize} {keys : List Key}

/-- A schedule using distinct guard places has at most one extra pair
of passes beyond the number of memo entries. Without distinctness the
caller-supplied length is retained. -/
theorem guard_count (mapped : Row (es.map Entry.place) ids guards) (unique : guards.Nodup) :
    guards.length ≤ es.length := by
  suffices guards ⊆ es.map Entry.place by
    simpa using unique.length_le_of_subset this
  unfold Row at mapped
  induction mapped with
  | nil => exact List.nil_subset _
  | cons get _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact List.mem_of_getElem? get
    · exact ih (List.Nodup.of_cons unique) mem

/-- IDs in the rows offered to the candidate set, before deduplication.
The order of visits does not affect their total or their support. -/
def rowIds (answers : Answers) (j : Usize) : List Nat :=
  match answers.sets.val[j.val]? with
  | some (.Keys s) => s.items.val.map (·.val)
  | _ => []

def offered (answers : Answers) : List Nat := answers.rows.val.flatMap (rowIds answers)

theorem Columns.row_width (rep : Columns region h es answers) {j : Usize} (mem : j ∈ answers.rows.val) :
    (rowIds answers j).length ≤ h.cells.val.length ∧
    ∀ i ∈ rowIds answers j, ∃ k, PathRep h i k := by
  obtain ⟨index,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [rep.length] at lt
  obtain ⟨j',ks,read,form,meaning⟩ := rep.row index _
    (List.getElem?_eq_getElem (by simpa using lt))
  rw [get] at read
  cases read
  unfold rowIds
  rw [form]
  cases ks with
  | All => simp
  | Keys s =>
    obtain ⟨xs,table,paths,_⟩ := meaning
    change (s.items.val.map (·.val)).length ≤ _ ∧ ∀ i ∈ s.items.val.map (·.val), ∃ k, PathRep h i k
    rw [table.1]
    exact ⟨ids_length_le table.2.1 paths,paths⟩

theorem Columns.offer_width (rep : Columns region h es answers) :
    (offered answers).length ≤ es.length * h.cells.val.length := by
  rw [← rep.length,offered,List.length_flatMap]
  have bound := List.sum_le_length_nsmul (answers.rows.val.map fun j => (rowIds answers j).length)
    h.cells.val.length (by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
      exact (rep.row_width hj).1)
  simpa using bound

/-- Both bounds apply to every prefix of distinct IDs inserted from
the finite rows. No uniqueness of the row table is needed. -/
theorem Columns.candidate_width (rep : Columns region h es answers) {xs : List Nat}
    (unique : xs.Nodup) (origin : xs ⊆ offered answers) :
    xs.length ≤ min (offered answers).length h.cells.val.length := by
  refine le_min (unique.length_le_of_subset origin) (ids_length_le unique ?_)
  intro i hi
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp (origin hi)
  exact (rep.row_width hj).2 _ mem

theorem Columns.schedule_width (rep : Columns region h es answers) {xs : List Nat}
    (unique : xs.Nodup) (origin : xs ⊆ offered answers)
    (pairs : List.Forall₂ (PathRep h) xs keys)
    (mapped : Row (es.map Entry.place) ids guards) (once : guards.Nodup) (π : Place) :
    (schedule π guards keys).length ≤
      (min (offered answers).length h.cells.val.length + 1) * (2 * (es.length + 1)) := by
  rw [schedule_length,← pairs.length_eq]
  exact Nat.mul_le_mul (Nat.add_le_add_right (rep.candidate_width unique origin) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (guard_count mapped once) _))

theorem finite_width [DecidableEq Place] {P : Program} {seeds : Place → RequiredKeys} {π : Place}
    {out : List Key} (kept : collect P es seeds π guards keys = .keys out) :
    out.Sublist keys ∧ out.length ≤ keys.length := by
  simp only [collect] at kept
  split at kept
  · contradiction
  · cases kept
    exact ⟨List.filter_sublist,List.filter_sublist.length_le⟩

end Lemma.Ir.Execution.Conditions
