module
public import Proofs.Machine.ScanSwept
public import Proofs.Machine.ScanValue

/-! Package M3 (the sweep scan): `swept_by_value` gives the places of `FoundBy`, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

open Classical in
/-- Distinct places that the answer of reference has are no more than it has entries. -/
theorem nodup_places_length_le {E : List Entry} {l : List Place} (hnd : l.Nodup)
    (hsub : ∀ π ∈ l, ∃ e ∈ E, e.place = π) : l.length ≤ E.length := by
  have hsub' : l.toFinset ⊆ (E.map (·.place)).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx ⊢
    exact hsub x hx
  have h1 := Finset.card_le_card hsub'
  have h2 : (E.map (·.place)).toFinset.card ≤ (E.map (·.place)).length :=
    List.toFinset_card_le _
  rw [List.toFinset_card_of_nodup hnd] at h1
  simpa using h1.trans h2

/-- An instance inside the value is an instance that a reached cell holds. -/
theorem inside_inst_found {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {x : Usize}
    {w : Value} (hx : ValueRep nodes cells x.val w) {J : Instance} (h : Inside w (.inst J)) :
    ∃ y j, ReadyReach cells x y ∧ j ∈ heldInstsOf cells y ∧ InstanceRep nodes cells j.val J := by
  rcases inside_reach hx h with ⟨y, hy, hv⟩ | ⟨J', hJ', y, j, hy, hj, hJ⟩
  · cases hv with
    | inst hc hj =>
      rename_i j
      exact ⟨y, j, hy, by simp [heldInstsOf, hc, partsOf], hj⟩
  · cases hJ'
    exact ⟨y, j, hy, hj, hJ⟩

theorem swept_by_value_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {E : List Entry} {x : Usize} {w : Value}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val x.val w)
    (hdef : ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D)
    (hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π)
    (hroom : heap.cells.val.length + E.length < Usize.max) :
    eval.machine.swept_by_value ctx heap x ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + E.length ∧
      WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧ CellsSmall r.2 ∧
      ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.cells.val) r.1.val ps ∧
        ps.Nodup ∧ ∀ π, π ∈ ps ↔ FoundBy c w π ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap.cells.val := hwf.2.2.1
  unfold eval.machine.swept_by_value
  step with scan_value_spec heap hn hw (by omega) hx as ⟨scan, ps0, hps0, hnd0, hmem0, hndI, himemI⟩
  -- every instance of the scan is an instance inside the value, of a defined definition
  have hinst : ∀ y ∈ scan.instances.val, ∃ (J : Instance) (D : Definition),
      InstanceRep ctx.program.exprs.nodes.val heap.cells.val y.val J ∧
      c.prog.definitions[J.definition]? = some D ∧ Inside w (.inst J) := by
    intro y hy
    obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
    obtain ⟨w', hv, hin⟩ := reach_inside hx hr
    obtain ⟨J, hJ, -⟩ := insts_rep hv hj
    have hins : Inside w (.inst J) := reach_inst_inside hx hr hj hJ
    obtain ⟨D, hD⟩ := hdef J hins
    exact ⟨J, D, hJ, hD, hins⟩
  have hfound' : ∀ π, (π ∈ ps0 ∨ ∃ y ∈ scan.instances.val,
      InstPlaces ctx.program.exprs.nodes.val heap.cells.val c.prog y π) → FoundBy c w π := by
    intro π hπ
    rcases hπ with h | ⟨y, hy, J, D, hJ, hD, hm⟩
    · exact Or.inl ((hmem0 π).mp h)
    · obtain ⟨J', D', hJ', hD', hins⟩ := hinst y hy
      have hJJ : J' = J := instanceFun hJ' J hJ
      subst hJJ
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨J', D, m, hins, hD, hmm, rfl⟩
  have hloop := swept_loop_spec (gvInternAt_of hn) hrep.1 hn heap scan.instances scan.places hw hcs
    (fun y hy => by
      obtain ⟨J, D, hJ, hD, -⟩ := hinst y hy
      exact ⟨J, D, hJ, hD⟩)
    hps0 hnd0 (Bd := E.length) hroom
    (fun l hl hsub => nodup_places_length_le hl (fun π hπ => hfound π (hfound' π (hsub π hπ))))
  step with hloop as ⟨r, ps', hps', hnd', hmem', hext, hw', hcs', hlen'⟩
  refine ⟨hext, hlen', hw', hcs', ps', hps', hnd', fun π => ?_⟩
  rw [hmem' π]
  constructor
  · exact hfound' π
  · intro h
    rcases h with ⟨ts, t, e, Φ, hl, ht, hp, hπ⟩ | ⟨J, D, m, hin, hD, hm, hπ⟩
    · exact Or.inl ((hmem0 π).mpr ⟨ts, t, e, Φ, hl, ht, hp, hπ⟩)
    · obtain ⟨y, j, hr, hj, hJ⟩ := inside_inst_found hx hin
      refine Or.inr ⟨j, (himemI j).mpr ⟨y, hr, hj⟩, J, D, hJ, hD, ?_⟩
      rw [hπ]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩

end Lemma.Machine
