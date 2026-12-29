module
public import Proofs.Query.DirectWorld

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.WorldStorage
open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

def directTop (w : World) (p : outcome.Place) : Result (core.result.Result (Option Record) Halt × World) := do
  let (r,t,_) ← World.try_top_record Lemma_irEvalQueryWorldRecordBuffer w p ()
  ok (r,t)

theorem try_top_eq (w : World) (p : outcome.Place) :
    World.try_top_record Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← directTop w p
      ok (r,t,())) := restore_pair _

theorem top_eq (w : World) (p : outcome.Place) :
    directTop w p = (do
      let (r,t) ← w.rule_id p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) t.finished val
        if b then
          let src ← t.table.record val
          let top ← src.rep.is_top
          if top then
            let copy ← src.copy
            ok (.Ok (some copy),t)
          else ok (.Ok none,t)
        else ok (.Err (Halt.Need p),t)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option Record) (core.convert.FromSame Halt) residual
        ok (r1,t)) := by
  unfold directTop World.try_top_record World.rule_id
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
  congr 1; funext b
  cases b <;> simp [Lemma_irEvalQueryWorldRecordBuffer.duplicate,
    query.astep.lists.allocated,Std.bind_assoc,uncurry]
  congr 1; funext src
  congr 1; funext top
  cases top <;> simp [Std.bind_assoc]

end Lemma.Link.WorldStorage
