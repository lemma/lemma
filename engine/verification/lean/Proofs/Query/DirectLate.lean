module
public import Proofs.Query.DirectRun
public import Proofs.Query.SizeForced

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable

abbrev projection := Lemma_irEvalQueryWorldProjectionBuffer

theorem written_eq {T : Type} {x : Result (core.result.Result T storage.Stop × Unit)}
    (work : Post x Lemma.Size.Writes) :
    x = (do
      let r ← (do let (r,_) ← x; plan.types.copied r)
      ok (.Ok r,())) := by
  cases x with
  | ret a =>
    obtain ⟨r,eq⟩ := post_ok.mp work
    rcases a with ⟨res,⟨⟩⟩
    change res = _ at eq
    subst res
    simp only [uncurry,bind_ok,plan.types.copied]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem join_eq (a b : Rep) :
    Rep.try_join directIds a b () = (do
      let r ← Rep.join a b
      ok (.Ok r,())) := by
  exact written_eq (Lemma.Size.direct_join_writes a b)

theorem outcome_eq (h : heap.Heap) (v : Usize) :
    Rep.try_of_outcome directIds h (.Val v) () = (do
      let r ← Rep.of_outcome h (.Val v)
      ok (.Ok r,())) := by
  exact written_eq (Lemma.Size.direct_value_writes h v)

theorem member_eq (w : World) (h : eval.heap.Heap) (j l row : Usize)
    (a : query.astep.AResult) :
    w.project_member projection h j l row a () = (do
      let r ← query.table.room (alloc.vec.Vec.len h.cells)
      match r with
      | .Err e => ok (.Err e,w,h,a,())
      | .Ok _ =>
        let d ← cells.instance_definition h j
        let member ← w.ctx.member d l
        match member with
        | none => ok (.Ok (),w,h,a,())
        | some m =>
          let (p,h1) ← cells.member_place h j l m.expr
          let path ← cells.instance_path h1 j
          if path = row then
            let (r,t) ← directLate w p
            match r with
            | .Err e => ok (.Err e,t,h1,a,())
            | .Ok recd =>
              let rep ← Rep.join a.rep recd.rep
              ok (.Ok (),t,h1,{a with rep},())
          else
            let (r,t) ← directRep w p
            match r with
            | .Err e => ok (.Err e,t,h1,a,())
            | .Ok b =>
              let empty ← b.is_empty
              if empty then
                let rep ← Rep.join a.rep b
                ok (.Ok (),t,h1,{a with rep},())
              else
                let reads ← a.reads.push p
                let rep ← Rep.join a.rep b
                ok (.Ok (),t,h1,{rep,reads},())) := by
  unfold World.project_member
  dsimp only
  congr 1; funext r
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    WorldEnsure.from_halt]
  congr 1; funext d; congr 1; funext member
  cases member with
  | none => rfl
  | some m =>
    simp only [cells.member_place,
      Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc,uncurry,bind_ok,
      query.astep.lists.allocated]
    congr 1; funext ⟨frame,h1⟩
    congr 1; funext path
    split
    · unfold directLate
      simp only [Std.bind_assoc]
      congr 1; funext ⟨r,t,⟨⟩⟩
      cases r <;> simp only [uncurry,bind_ok,
        WorldEnsure.from_halt,join_eq,Std.bind_assoc]
    · unfold directRep directRecall
      simp only [Std.bind_assoc]
      congr 1; funext ⟨r,t,⟨⟩⟩
      cases r <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldEnsure.from_halt,join_eq,Std.bind_assoc,
        Lemma_irPlanTypingSlot.store]

theorem project_eq (w : World) (h : eval.heap.Heap) (op : outcome.Place) (l : Usize)
    (orep : Rep) :
    w.late_project projection h op l orep () = (do
      let (row,h1) ← query.astep.row_path h
      let parts ← Parts.empty
      let reads ← (alloc.vec.Vec.new outcome.Place).push op
      let values ← orep.instances
      w.late_project_loop projection h1 l () row ⟨.Top parts,reads⟩ values 0#usize) := by
  simp only [projection,World.late_project,Lemma_irEvalQueryWorldProjectionBuffer,
    Lemma_irEvalQueryWorldProjectionBuffer.possible_row,Lemma_irEvalQueryWorldRunBuffer,
    Lemma_irEvalQueryWorldReadBuffer,Lemma_irPlanTypingSlot.store, direct_empty_parts,
    Std.bind_assoc,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]

  congr 1

def directStep (w : World) (h : eval.heap.Heap) (id : Usize) (pi : outcome.Place)
    (known : paths.Followed) : Result (core.result.Result query.astep.AResult Halt × World × eval.heap.Heap) := do
  let (r,t,g,_) ← try_step_of Lemma_irEvalQueryWorldProjectionBuffer w h id pi known ()
  ok (r,t,g)

theorem try_step_eq (w : World) (h : eval.heap.Heap) (id : Usize) (pi : outcome.Place)
    (known : paths.Followed) :
    try_step_of Lemma_irEvalQueryWorldProjectionBuffer w h id pi known () = (do
      let (r,t,g) ← directStep w h id pi known
      ok (r,t,g,())) := restore_three _

theorem step_eq (w : World) (h : eval.heap.Heap) (id : Usize) (pi : outcome.Place)
    (known : paths.Followed) :
    directStep w h id pi known = (do
      let (r,t) ← directOperand w pi
      match r with
      | .Err e => ok (.Err e,t,h)
      | .Ok none => runStep t h id pi known
      | .Ok (some (p,l,rep)) =>
        let (r,t1,h1,_) ← t.late_project projection h p l rep ()
        ok (r,t1,h1)) := by
  unfold directStep try_step_of directOperand runStep
  simp only [projection,Lemma_irEvalQueryWorldProjectionBuffer,Lemma_irEvalQueryWorldRunBuffer,
    Lemma_irEvalQueryWorldReadBuffer,Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r with
  | Err e => simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]
  | Ok o => cases o <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Link.WorldStorage
