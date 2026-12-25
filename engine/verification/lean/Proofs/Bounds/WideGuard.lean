module
public import Proofs.Bounds.WideGuardRows
public import Proofs.Bounds.GuardUnconditional

/-! Guards attached to a widening solve use its settled rows. Neither
their log nor a single reverse row requires a work estimate for a second
solver. The total traffic and probe counts depend on the actual solve. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std Lemma.Link Lemma.eval RequiredLoop PatternWitness.Work QueryDepthW QueryDepthW.Rank

variable {c : Ctx} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {ps : List Place} {π : Place} {origin : SolveStart} {id : Usize} {es : List Entry}

def WideRows.region (rows : WideRows c nodes W h ms ps) : Region c :=
  Region.of_receiver (RequiredLoop.Fin ms ps) rows.closed

theorem wide_solution_region (sol : Solution origin false nodes c none π W h (ms,id)) :
    ∃ ps, ps[id.val]? = some π ∧ ∃ rows : WideRows c nodes W h ms ps,
      rows.region.active π := by
  obtain ⟨qs,get,active,rows⟩ := wide_solution_rows sol
  exact ⟨qs,get,rows,active⟩

namespace WideRows

theorem active_rows (rows : WideRows c nodes W h ms ps) (law : TotalLaw c es) :
    ActiveRows rows.region es :=
  (rows.active_count law).trans rows.made_room

theorem log_capacity (rows : WideRows c nodes W h ms ps) (law : TotalLaw c es)
    (n : Nat) (log : List Nat) (auth : Authentic rows.region es n log) :
    log.length + 2 ≤ Usize.max :=
  (rows.active_rows law).log_capacity law n log auth

theorem index_space [DecidableEq Place] {ctx : context.Ctx} {memo : outcome.Memo}
    {root : outcome.Place} {cur : heap.Heap} {base same : Place → Bool} {b : Bool}
    (rows : WideRows c nodes W h ms ps) (input : QueryInputs ctx cur c memo es root π)
    (unseeded : ∀ q, HasEntry es q → base q = false → rows.region.active q)
    (i : Usize) (y : Place) (key : (es.map Entry.place)[i.val]? = some y) (q : Place) :
    (indexAt (gate c.prog base same b) (es.map Entry.place) i.val q).length +
      allowance y ≤ Usize.max :=
  index_bound_active input unseeded (rows.active_rows input.total) i y key q

theorem traffic (rows : WideRows c nodes W h ms ps) (setup : Setup c c.ann)
    (law : TotalLaw c es) : activeTraffic rows.region es ≤ edgeLimit c.prog ms.made.val.length := by
  unfold activeTraffic edgeLimit
  rw [List.filter_map]
  refine le_trans (traffic_arity (P := c.prog) ?_) ?_
  · intro y mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,occ⟩ := Works.good_occR
      (RKA.answer_good_w0 setup law (stepHyp setup) e (List.mem_filter.mp he).1)
    exact Program.parts_le (Works.occR_hasExpr occ)
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ (rows.active_count law)

theorem probes (rows : WideRows c nodes W h ms ps) (law : TotalLaw c es) :
    probeCount rows.region es ≤ ms.made.val.length := by
  have count := rows.active_count law
  apply le_trans _ count
  unfold probeCount
  have sub : es.filter (fun e => decide (inspected rows.region e)) =
      (es.filter fun e => decide (RequiredLoop.Fin ms ps e.place)).filter
        (fun e => QueryContract.probe e.place.expr) := by
    rw [List.filter_filter]
    congr 1
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [inspected,region,Region.of_receiver,and_comm]
  rw [sub]
  exact List.length_filter_le _ _

theorem scans (rows : WideRows c nodes W h ms ps) (law : TotalLaw c es) :
    probeCells rows.region es es.length ≤ es.length * ms.made.val.length :=
  (probeCells_count rows.region es).trans (Nat.mul_le_mul_left _ (rows.probes law))

end WideRows

end Lemma.Ir.Execution.Conditions
