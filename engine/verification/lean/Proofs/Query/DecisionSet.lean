module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectKeyOps
public import Generated.Funs
public import Proofs.Query.DecisionPromote
public import Specification.Ir.DecisionStorage

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryTable

open eval.query.table

def blankIds : IdSet :=
  { items := alloc.vec.Vec.new Usize
    index := { entries := alloc.vec.Vec.new eval.table.KeyEntry, slots := alloc.vec.Vec.new Usize } }

theorem new_ids : IdSet.new = ok blankIds := by
  simp [IdSet.new, IdSet.try_new, IdSet.try_sized, blankIds, plan.types.copied,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh, uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem direct_sized_ids (n : Usize) :
    IdSet.try_sized directIds n () = (do
      let s ← IdSet.new
      ok (.Ok s, ())) := by
  simp [new_ids,IdSet.try_sized,blankIds,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem direct_new_ids :
    IdSet.try_new directIds () = (do
      let s ← IdSet.new
      ok (.Ok s, ())) := direct_sized_ids 0#usize

def putIndexed (items : alloc.vec.Vec Usize) (t : eval.table.KeyTable) (id : Usize) :
    Result (Bool × IdSet) := do
  let (added, kt) ← t.insert (id, 0#usize, 0#usize) (alloc.vec.Vec.len items)
  if added then
    let v ← items.push id
    ok (added, { items := v, index := kt })
  else ok (added, { items, index := kt })

/-- An insertion either stays in the ordered buffer, or uses a full index
of the ids already in that buffer. -/
def putId (s : IdSet) (id : Usize) : Result (Bool × IdSet) := do
  if s.items.val.length ≤ 8 then
    let seen ← s.contains id
    if seen then ok (false,s)
    else if s.items.val.length < 8 then
      let v ← s.items.push id
      ok (true,{s with items := v})
    else
      let (r,_) ← IdSet.promote directIds s.items.deref ()
      let t ← plan.types.copied r
      putIndexed s.items t id
  else putIndexed s.items s.index id

theorem direct_put (s : IdSet) (id : Usize) :
    IdSet.try_insert directIds s id () = (do
      let (b,t) ← putId s id
      ok (.Ok b, t, ())) := by
  have sm : (s.items.len ≤ 8#usize) ↔ s.items.val.length ≤ 8 := by scalar_tac
  have lt : (s.items.len < 8#usize) ↔ s.items.val.length < 8 := by scalar_tac
  obtain ⟨dst,promoted,_⟩ := promote_spec s.items.deref
  unfold IdSet.try_insert putId
  simp only [DIRECT_IDS,sm,lt,promoted,putIndexed,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  split
  · simp only [Std.bind_assoc]
    congr 1
    funext seen
    split
    · simp [uncurry]
    split
    · simp [Std.bind_assoc,uncurry]
    simp only [Std.bind_assoc,uncurry]
    congr 1
    funext ⟨b,t⟩
    cases b <;> simp [Std.bind_assoc,uncurry]
  · simp only [Std.bind_assoc,uncurry]
    congr 1
    funext ⟨b,t⟩
    cases b <;> simp [Std.bind_assoc,uncurry]

theorem insert_id (s : IdSet) (id : Usize) : IdSet.insert s id = putId s id := by
  unfold IdSet.insert
  simp only [direct_put,Std.bind_assoc,uncurry,bind_ok,plan.types.copied]
  simp

theorem direct_insert_id (s : IdSet) (id : Usize) :
    IdSet.try_insert directIds s id () = (do
      let (b,t) ← IdSet.insert s id
      ok (.Ok b, t, ())) := by
  rw [insert_id,direct_put]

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
