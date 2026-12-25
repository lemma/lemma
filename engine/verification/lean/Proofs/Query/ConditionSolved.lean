module
public import Proofs.Query.ConditionRegion
public import Proofs.Query.RequiredLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval RequiredLoop QueryTable QueryRequired

variable {c : Ctx} {d : Region c} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {ps : List Place} {π y : Place} {origin : SolveStart} {depth : Nat} {id : Usize}

/-- The finished rows of an accepting round, in its own table numbering.
    Only a finished slot licenses reading the ordinary mandatory keys. -/
structure SolvedRows {c : Ctx} (d : Region c) (nodes : List ir.program.Node)
    (W : query.world.World) (h : heap.Heap) (ms : query.machine.Requireds) (ps : List Place) : Prop where
  table : PlaceTableRep nodes h W.table ps
  wf : WfHeap nodes h
  exprs : WfExprs nodes
  finishedLen : ms.finished.val.length = ms.sets.val.length
  closed : ∀ {y z}, d.active y → RequiredRule.Needs c (c.MayInst c.ann) y z → d.active z
  present : ∀ {y}, d.active y → y ∈ ps
  finished : ∀ {i : Nat} {y}, ps[i]? = some y → (d.active y ↔ ms.finished.val[i]? = some true)
  keys : ∀ {i : Nat} {y}, ps[i]? = some y → d.active y →
    ∃ ks, ms.sets.val[i]? = some ks ∧ KSet h ks {k | RequiredByForm c c.ann y k}

/-- The last round already contains the root and a dependency-closed region.
    Even for a place retained from an earlier round, its finished bit refers
    to the last round. -/
theorem solution_region (sol : Solution origin true nodes c (some depth) π W h (ms,id)) :
    ∃ d : Region c, d.active π ∧ ∃ ps : List Place, ps[id.val]? = some π ∧
      SolvedRows d nodes W h ms ps := by
  obtain ⟨Z,S0,S,ps,last,root,unchanged⟩ := sol
  dsimp only at last root unchanged
  have solved := last.rnd.round.solved last.idle (by rw [unchanged]; simp)
  have world := last.rnd.st.world
  have sets := last.rnd.st.requireds
  refine ⟨Region.of_receiver (RequiredLoop.Fin ms ps) solved.closed,last.entry,ps,root,
    world.table,world.wf,world.exprs,sets.finishedLen,solved.closed,?_,?_,?_⟩
  · rintro y ⟨i,loc,_⟩
    exact List.mem_of_getElem? loc
  · intro i y loc
    exact flag_at last.rnd.nodup loc
  · intro i y loc done
    have bit := (flag_at last.rnd.nodup loc).mp done
    have fits : i < ms.sets.val.length := by
      rw [← sets.finishedLen]
      exact (List.getElem?_eq_some_iff.mp bit).1
    have get := List.getElem?_eq_getElem fits
    have tracked := sets.sets _ _ _ loc get
    rw [solved.required (w := c.accepting c.ann) (fun _ _ h => h) y done,last.rnd.mode] at tracked
    exact ⟨_,get,tracked.full⟩

/-- Missing, unfinished and unallocated rows lie outside the region. -/
theorem SolvedRows.lookup (rows : SolvedRows d nodes W h ms ps)
    {p : outcome.Place} (hp : PlaceRep nodes h p y) :
    W.table.id_of p ⦃ r => match r with
      | none => ¬ d.active y
      | some i => ps[i.val]? = some y ∧
          (d.active y ↔ ms.finished.val[i.val]? = some true) ⦄ := by
  refine spec_mono (placeTable_id_of_spec rows.exprs rows.wf rows.table hp) ?_
  rintro (_|i) ⟨no,yes⟩
  · exact fun active => no.mp rfl (rows.present active)
  · have loc := (yes i rfl).1
    exact ⟨loc,rows.finished loc⟩

end Lemma.Ir.Execution.Conditions
