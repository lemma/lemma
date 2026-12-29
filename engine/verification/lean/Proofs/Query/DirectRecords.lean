module
public import Proofs.Query.RustIdSet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open eval.query.table eval.query.astep plan.occurrences.Direct.Insts

theorem empty_record :
    Record.empty = (do
      let r ← Rep.empty
      let s ← IdSet.new
      ok { rep := r, elems := s, families := s, reads := s, ways := s, global := false, shared := false }) := by
  obtain ⟨s,hs,_⟩ := spec_imp_exists idSet_new_spec
  unfold Record.empty Record.try_empty
  simp only [direct_empty_rep,direct_new_ids,hs,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

theorem direct_empty_record :
    Record.try_empty directIds () = (do
      let r ← Record.empty
      ok (.Ok r,())) := by
  obtain ⟨s,hs,_⟩ := spec_imp_exists idSet_new_spec
  rw [empty_record]
  unfold Record.try_empty
  simp only [direct_empty_rep,direct_new_ids,hs,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem copy_record (r : Record) :
    r.copy = (do
      let rep ← r.rep.copy
      let elems ← r.elems.copy
      let families ← r.families.copy
      let reads ← r.reads.copy
      let ways ← r.ways.copy
      ok {r with rep,elems,families,reads,ways,shared := false}) := by
  unfold Record.copy Record.try_copy Record.try_copy_from Rep.copy IdSet.copy
  simp only [Std.bind_assoc]
  repeat' (congr 1; funext a; rcases a with ⟨r,⟨⟩⟩; cases r <;>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Std.bind_assoc,core.convert.FromSame.from,plan.types.copied,bind_fail])
  all_goals simp [Bind.bind]

theorem places_new :
    PlaceTable.new = (do
      let index ← eval.table.KeyTable.new
      ok { places := alloc.vec.Vec.new eval.outcome.Place,
           records := alloc.vec.Vec.new Record, index }) := by
  unfold PlaceTable.new PlaceTable.try_new
  simp only [Lemma_irEvalTableIndexBuffer.index,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

theorem places_add (t : PlaceTable) (p : eval.outcome.Place) :
    t.add p = (do
      let o ← t.id_of p
      match o with
      | none =>
        let id := alloc.vec.Vec.len t.places
        let (_,index) ← t.index.insert (p.frame,p.expr,0#usize) id
        let places ← alloc.vec.Vec.push t.places p
        let r ← Record.empty
        let records ← alloc.vec.Vec.push t.records r
        ok (id,{places,records,index})
      | some id => ok (id,t)) := by
  unfold PlaceTable.add PlaceTable.try_add
  rw [Std.bind_assoc]
  congr 1
  funext o
  cases o <;> simp only [Lemma_irEvalTableIndexBuffer.remember,Lemma_irPlanTypingSlot.store,
    direct_empty_record,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied]
  congr 1

theorem reads_new (followed : eval.paths.Followed) :
    ReadReps.with_followed followed = (do
      let index ← eval.table.KeyTable.new
      ok { places := alloc.vec.Vec.new eval.outcome.Place,
           reps := alloc.vec.Vec.new Rep, index, followed }) := by
  unfold ReadReps.with_followed ReadReps.try_with_followed
  simp only [Lemma_irEvalTableIndexBuffer.index,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

theorem reads_give (rr : ReadReps) (p : eval.outcome.Place) (rep : Rep) :
    rr.give p rep = (do
      let (added,index) ← rr.index.insert (p.frame,p.expr,0#usize) (alloc.vec.Vec.len rr.places)
      massert added
      let places ← alloc.vec.Vec.push rr.places p
      let reps ← alloc.vec.Vec.push rr.reps rep
      ok {rr with places,reps,index}) := by
  unfold ReadReps.give ReadReps.try_give
  simp only [Lemma_irEvalTableIndexBuffer.remember,Lemma_irPlanTypingSlot.store,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied]

  congr 1
end Lemma.Link.QueryTable
