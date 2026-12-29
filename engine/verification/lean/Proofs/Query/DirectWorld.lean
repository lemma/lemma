module
public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

/-- Drop the empty state of the direct host when describing a read. -/
def directRecall (w : World) (p : outcome.Place) :
    Result (core.result.Result Record Halt × World) := do
  let (r,t,_) ← World.try_recall Lemma_irEvalQueryWorldRecordBuffer w p ()
  ok (r,t)

def directLate (w : World) (p : outcome.Place) :
    Result (core.result.Result Record Halt × World) := do
  let (r,t,_) ← World.try_late Lemma_irEvalQueryWorldRecordBuffer w p ()
  ok (r,t)

def directOperand (w : World) (p : outcome.Place) :
    Result (core.result.Result (Option (outcome.Place × Usize × Rep)) Halt × World) := do
  let (r,t,_) ← World.try_late_operand Lemma_irEvalQueryWorldRecordBuffer w p ()
  ok (r,t)

def directRep (w : World) (p : outcome.Place) :
    Result (core.result.Result Rep Halt × World) := do
  let (r,t) ← directRecall w p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue v => ok (.Ok v.rep,t)
  | core.ops.control_flow.ControlFlow.Break e =>
    let h ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Rep (core.convert.FromSame Halt) e
    ok (h,t)

theorem restore_three {A B C : Type} (x : Result (A × B × C × Unit)) :
    x = (do
      let (a,b,c) ← (do let (a,b,c,_) ← x; ok (a,b,c))
      ok (a,b,c,())) := by
  simp only [Std.bind_assoc]
  cases x with
  | ret a => rcases a with ⟨r,t,u,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem restore_pair {A B : Type} (x : Result (A × B × Unit)) :
    x = (do
      let (a,b) ← (do let (a,b,_) ← x; ok (a,b))
      ok (a,b,())) := by
  simp only [Std.bind_assoc]
  cases x with
  | ret a => rcases a with ⟨r,t,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem try_recall_eq (w : World) (p : outcome.Place) :
    World.try_recall Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← directRecall w p
      ok (r,t,())) := restore_pair _

theorem try_late_eq (w : World) (p : outcome.Place) :
    World.try_late Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← directLate w p
      ok (r,t,())) := restore_pair _

theorem direct_operand_call (w : eval.query.world.World) (p : eval.outcome.Place) :
    eval.query.world.World.try_late_operand Lemma_irEvalQueryWorldRecordBuffer w p () =
      (do let (r,t) ← directOperand w p; Result.ok (r,t,())) := restore_pair _

theorem rep_eq (w : World) (p : outcome.Place) :
    World.rep Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← directRep w p
      ok (r,t,())) := by
  unfold World.rep directRep
  rw [try_recall_eq]
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t⟩
  cases r <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc]

/-- Interning can increase the table length by one. The four parallel
    vectors get the same suffix, empty on a hit. -/
def pad (pt : PlaceTable) (v v1 : alloc.vec.Vec Bool) (v2 : alloc.vec.Vec Record)
    (v3 : alloc.vec.Vec (alloc.vec.Vec outcome.Place)) :
    Result (alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec Record ×
      alloc.vec.Vec (alloc.vec.Vec outcome.Place)) := do
  let n ← pt.len
  if alloc.vec.Vec.len v < n then
    let f ← v.push false
    let w ← v1.push false
    let r ← Record.empty
    let prev ← v2.push r
    let asked ← v3.push (alloc.vec.Vec.new outcome.Place)
    ok (f,w,prev,asked)
  else ok (v,v1,v2,v3)

theorem id_eq (w : World) (p : outcome.Place) :
    w.id p = (do
      let i ← w.table.len
      let r ← storage.room i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let (id, pt) ← w.table.add p
        let (f, wt, prev, asked) ← pad pt w.finished w.waiting w.prev w.asked
        ok (.Ok id,{w with table := pt, finished := f, waiting := wt, prev, asked})
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame storage.Stop) residual
        ok (r1,w)) := by
  unfold World.id World.try_id pad
  simp only [Std.bind_assoc,uncurry,bind_ok,Lemma_irEvalQueryWorldRecordBuffer.intern_place,
    Lemma_irEvalQueryWorldRecordBuffer.blank,Lemma_irPlanTypingSlot.store]
  congr 1; funext i; congr 1; funext r
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc,uncurry]
  congr 1; funext ⟨id,pt⟩; congr 1; funext n
  split <;> simp only [Std.bind_assoc,uncurry,bind_ok]

theorem rule_eq (w : World) (p : outcome.Place) :
    w.rule_id p = (do
      let (r,t) ← w.id p
      match r with
      | .Ok id => ok (.Ok id,t)
      | .Err s => ok (.Err (Halt.Stop s),t)) := by
  unfold World.rule_id World.try_rule_id World.id
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp [uncurry,query.astep.lists.allocated]

/-- Materialization replaces exactly the two borrowed fields. -/
def material (t : World) (r : Record) : Result Record := do
  if r.shared then
    let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) r.reads.items 0#usize
    let p ← t.table.record i
    ok { r with elems := p.elems, families := p.families, shared := false }
  else ok r

theorem copy_eq (t : World) (i : Usize) :
    t.copy_record Lemma_irEvalQueryWorldRecordBuffer i () = (do
      let r ← t.table.record i
      let full ← material t r
      let copy ← full.copy
      ok (.Ok copy,())) := by
  unfold World.copy_record
  congr 1
  funext r
  cases h : r.shared
  · simp [material,h,Lemma_irEvalQueryWorldRecordBuffer.duplicate]
  · simp only [material,h,↓reduceIte,Std.bind_assoc,bind_ok]
    congr 1
    funext j
    congr 1
    funext p
    simp only [Lemma_irEvalQueryWorldRecordBuffer.materialize,Record.copy,Record.try_copy,
      Std.bind_assoc,uncurry]
    congr 1

theorem recall_eq (w : World) (p : outcome.Place) :
    directRecall w p = (do
      let (r,t) ← w.rule_id p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) t.finished val
        if b then
          let src ← t.table.record val
          let full ← material t src
          let copy ← full.copy
          ok (.Ok copy,t)
        else ok (.Err (Halt.Need p),t)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Record (core.convert.FromSame Halt) residual
        ok (r1,t)) := by
  unfold directRecall World.try_recall World.rule_id
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
  congr 1; funext b
  cases b <;> simp [copy_eq,
    query.astep.lists.allocated,Std.bind_assoc,uncurry]

theorem late_eq (w : World) (p : outcome.Place) :
    directLate w p = (do
      let (r,t) ← w.rule_id p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (_, later) ← t.later.insert val
        let src ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Record) t.prev val
        let copy ← src.copy
        ok (.Ok copy,{t with later})
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Record (core.convert.FromSame Halt) residual
        ok (r1,t)) := by
  unfold directLate World.try_late World.rule_id
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma_irEvalQueryWorldRecordBuffer.schedule,Lemma_irEvalQueryWorldRecordBuffer.duplicate,
    query.astep.lists.allocated,bind_ok,Std.bind_assoc]
  congr 1

end Lemma.Link.WorldStorage
