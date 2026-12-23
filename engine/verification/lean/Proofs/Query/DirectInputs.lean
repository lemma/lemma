module
public import Proofs.Query.DirectChildren
public import Proofs.Query.RustIdSet
public import Proofs.Query.WorldStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable

theorem insert_eq (w : World) (p : outcome.Place) (s : IdSet) :
    Lemma.Link.WorldStorage.directInsert w p s = (do
      let (r,t) ← w.rule_id p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (_,into) ← s.insert val
        ok (.Ok (),t,into)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame Halt) residual
        ok (r1,t,s)) := by
  unfold Lemma.Link.WorldStorage.directInsert World.try_insert_id World.rule_id
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma_irEvalQueryWorldRecordBuffer.schedule,query.astep.lists.allocated,bind_ok,Std.bind_assoc]
  congr 1

theorem try_insert_eq (w : World) (p : outcome.Place) (s : IdSet) :
    World.try_insert_id Lemma_irEvalQueryWorldRecordBuffer w p s () = (do
      let (r,t,u) ← Lemma.Link.WorldStorage.directInsert w p s
      ok (r,t,u,())) := by
  unfold Lemma.Link.WorldStorage.directInsert
  simp only [Std.bind_assoc]
  cases World.try_insert_id Lemma_irEvalQueryWorldRecordBuffer w p s () with
  | ret a => rcases a with ⟨r,t,u,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem inputs_eq (w : World) (a : query.astep.AResult) {r : Rep} {s : IdSet}
    (hr : a.rep.copy = ok r) (hs : IdSet.new = ok s) :
    try_rule_inputs Lemma_irEvalQueryWorldRecordBuffer directIds w a () = (do
      let (status,t,u,_) ← try_insert_ids Lemma_irEvalQueryWorldRecordBuffer w
        (alloc.vec.Vec.deref a.reads) s ()
      match status with
      | .Ok _ => ok (.Ok (r,u,⟨s,s⟩),t,())
      | .Err e => ok (.Err e,t,())) := by
  have hc := direct_copy_result (call := Rep.try_copy directIds a.rep ()) hr
  unfold try_rule_inputs
  simp only [hc,direct_new_ids,hs,uncurry,query.astep.lists.allocated,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  congr 1; funext ⟨res,t,u,⟨⟩⟩
  cases res <;> simp only [uncurry,
    direct_new_ids,hs,bind_ok,
    Lemma.Link.WorldEnsure.from_halt]

end Lemma.Link.WorldStorage
