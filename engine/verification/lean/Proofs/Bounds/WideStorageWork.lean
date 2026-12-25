module
public import Proofs.Bounds.WideStorageTraffic

/-! The widening pass reuses the active part of the retained solver.
Charge the two reverse lists separately for each attempted decision.
Physical row vectors still cover the entire memo. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Aeneas.Std Lemma.Link Lemma.eval query.machine PatternWitness

variable {c : Ctx} {es : List Entry} {π : Place} {ids : Indices}
  {guards ps : List Place} {gs : List GivenAt}
  {nodes : List ir.program.Node} {W : query.world.World} {h : heap.Heap} {ms : Requireds}

noncomputable def fieldEdgeLimit (c : Ctx) (π : Place) :=
  edgeLimit c.prog (min (entryLimit c) (fieldLimit c π))

noncomputable def fieldTrafficLimit (c : Ctx) (π : Place) :=
  fieldPassLimit c π * (2 * fieldEdgeLimit c π)

theorem WideRows.field_edges (rows : WideRows c nodes W h ms ps)
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (made : ms.made.val.length ≤ fieldLimit c π) :
    activeTraffic rows.region es ≤ fieldEdgeLimit c π := by
  have full := (activeTraffic_le rows.region es).trans (traffic_bound_of_total setup law)
  have size := Lemma.Machine.entries_bound setup law
  unfold fieldEdgeLimit
  rcases le_total (entryLimit c) (fieldLimit c π) with le | le
  · rw [min_eq_left le]
    exact full.trans (Nat.mul_le_mul_right _ size)
  · rw [min_eq_right le]
    exact (rows.traffic setup law).trans (Nat.mul_le_mul_right _ made)

/-- The selected indices are the actual repeated-guard log. A visit
subsequence may omit a cached field, a second decision, a remaining
guard suffix, or the rest of the computation after refusal. -/
theorem WideRows.field_resources [DecidableEq Place] (rows : WideRows c nodes W h ms ps)
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (made : ms.made.val.length ≤ fieldLimit c π)
    (count : gs.length ≤ fieldLimit c π)
    (picked : Selected rows.region es ids)
    (mapped : Row (es.map Entry.place) ids.val guards)
    {visits : List FieldVisit} (sub : visits.Sublist (fieldSchedule gs π guards))
    (facts : FieldVisit → Facts)
    (unseeded : ∀ p ∈ visits, ∀ y, HasEntry es y →
      early (facts p) p.2.1 p.2.2 (fun q => !labelBit c.prog p.1 q) y = false → rows.region.active y) :
    let sent := (visits.map fun p => fieldTraffic rows.region es (facts p) p).sum
    let edges := (visits.map fun p => fieldEdges rows.region es (facts p) p).sum
    visits.length ≤ fieldPassLimit c π ∧
    visits.length * es.length ≤ fieldPassLimit c π * entryLimit c ∧
    sent ≤ edges ∧ edges ≤ fieldTrafficLimit c π := by
  have tests := sub.length_le.trans (picked.field_budget setup law mapped count)
  obtain ⟨notify,stored⟩ := field_bound law facts visits unseeded
  exact ⟨tests,Nat.mul_le_mul tests (Lemma.Machine.entries_bound setup law),notify,
    stored.trans (Nat.mul_le_mul tests (Nat.mul_le_mul_left 2 (rows.field_edges setup law made)))⟩

end Lemma.Ir.Execution.Conditions
