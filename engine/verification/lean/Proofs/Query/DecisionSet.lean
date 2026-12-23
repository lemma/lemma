module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectKeyOps
public import Generated.Funs
public import Specification.Ir.DecisionStorage

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryTable

open eval.query.table

abbrev directIds := plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer

theorem new_ids :
    IdSet.new = (do
      let t ← eval.table.KeyTable.new
      ok { items := alloc.vec.Vec.new Usize, index := t }) := by
  unfold IdSet.new IdSet.try_new
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied]

theorem direct_new_ids :
    IdSet.try_new directIds () = (do
      let s ← IdSet.new
      ok (.Ok s, ())) := by
  rw [new_ids]
  unfold IdSet.try_new directIds
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

theorem insert_id (s : IdSet) (id : Usize) :
    IdSet.insert s id = (do
      let (added, kt) ← eval.table.KeyTable.insert s.index (id, 0#usize, 0#usize)
        (alloc.vec.Vec.len s.items)
      if added then
        let v ← alloc.vec.Vec.push s.items id
        ok (added, { items := v, index := kt })
      else ok (added, { s with index := kt })) := by
  unfold IdSet.insert IdSet.try_insert
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext ⟨b,t⟩
  cases b <;> simp [Std.bind_assoc,uncurry,plan.types.copied]

theorem direct_insert_id (s : IdSet) (id : Usize) :
    IdSet.try_insert directIds s id () = (do
      let (b,t) ← IdSet.insert s id
      ok (.Ok b, t, ())) := by
  rw [insert_id]
  unfold IdSet.try_insert directIds
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext ⟨b,t⟩
  cases b <;> simp [Std.bind_assoc,uncurry]

theorem empty_parts :
    Parts.empty = (do
      let lists ← IdSet.new
      let insts ← IdSet.new
      let other ← IdSet.new
      ok { lists, insts, other }) := by
  unfold Parts.empty Parts.try_empty
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

theorem direct_empty_parts :
    Parts.try_empty directIds () = (do
      let p ← Parts.empty
      ok (.Ok p, ())) := by
  rw [empty_parts]
  unfold Parts.try_empty
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem empty_rep :
    Rep.empty = (do
      let p ← Parts.empty
      ok (Rep.Plain false p)) := by
  unfold Rep.empty Rep.try_empty
  simp only [direct_empty_parts,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

theorem direct_empty_rep :
    Rep.try_empty directIds () = (do
      let r ← Rep.empty
      ok (.Ok r,())) := by
  rw [empty_rep]
  unfold Rep.try_empty
  simp only [direct_empty_parts,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

open eval.query.astep

theorem new_gathered :
    Lemma.Link.QueryLists.directNew = (do
      let r ← Rep.empty
      let kt ← eval.table.KeyTable.new
      ok { rep := r, reads := alloc.vec.Vec.new eval.outcome.Place, seen := kt, any := false }) := by
  unfold Lemma.Link.QueryLists.directNew Gathered.try_new Gathered.try_initial
  rw [empty_rep]
  simp only [Bool.false_eq_true,↓reduceIte,direct_empty_parts,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    plan.types.copied]

theorem gathered_read (self : Gathered) (p : eval.outcome.Place) :
    Lemma.Link.QueryLists.directRead self p = (do
      let (added, kt) ← eval.table.KeyTable.insert self.seen (p.frame, p.expr, 0#usize)
        (alloc.vec.Vec.len self.reads)
      if added then
        let v ← alloc.vec.Vec.push self.reads p
        ok { self with reads := v, seen := kt }
      else ok { self with seen := kt }) := by
  unfold Lemma.Link.QueryLists.directRead Gathered.try_read
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext ⟨b,t⟩
  cases b <;> simp [Std.bind_assoc,uncurry,plan.types.copied]

theorem direct_read (g : Gathered) (p : eval.outcome.Place) :
    Gathered.try_read directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g p () = (do
        let dst ← Lemma.Link.QueryLists.directRead g p
        ok (.Ok (), dst, ())) := by
  rw [gathered_read]
  unfold Gathered.try_read directIds
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
  simp only [Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext ⟨b,t⟩
  cases b <;> simp [Std.bind_assoc]

theorem direct_gather :
    eval.query.astep.Gathered.try_new directIds () = (do
      let g ← Lemma.Link.QueryLists.directNew
      ok (.Ok g, ())) := by
  rw [new_gathered]
  unfold eval.query.astep.Gathered.try_new eval.query.astep.Gathered.try_initial
  rw [empty_rep]
  simp only [Bool.false_eq_true,↓reduceIte,direct_empty_parts,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Link.QueryTable
