module
public import Proofs.Query.WorldStep

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

/-- A direct read of a finished record supplies precisely its representative.
An unfinished record leaves the reads alone. -/
theorem provide_eq (w : World) (p : outcome.Place) (rs : query.astep.ReadReps) :
    w.try_give_rep Lemma_irEvalQueryWorldReadBuffer p rs () = (do
      let (r,t) ← directRep w p
      match r with
      | .Ok v =>
        let next ← rs.give p v
        let n ← lift (core.num.Usize.saturating_add t.gives 1#usize)
        ok (.Ok true,{t with gives := n},next,())
      | .Err (.Need _) => ok (.Ok false,t,rs,())
      | .Err (.Stop s) => ok (.Err (.Stop s),t,rs,())) := by
  unfold World.try_give_rep directRep directRecall
  simp only [Std.bind_assoc]
  congr 1
  funext ⟨r,t,⟨⟩⟩
  cases r with
  | Err e => cases e <;> simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      WorldEnsure.from_halt]
  | Ok v =>
    simp only [uncurry, Lemma_irEvalQueryWorldReadBuffer.provide, Std.bind_assoc, bind_ok,
      query.astep.lists.allocated, core.result.Result.Insts.CoreOpsTry.branch]

/-- The state of the direct allocator carries no information between calls. -/
def runStep (w : World) (heap : eval.heap.Heap) (id : Usize) (pi : outcome.Place)
    (known : paths.Followed) :
    Result (core.result.Result query.astep.AResult Halt × World × eval.heap.Heap) := do
  let (r,t,h,_) ← try_astep Lemma_irEvalQueryWorldRunBuffer w heap id pi known ()
  ok (r,t,h)

/-- A late operand can only be selected in the accepting world. -/
theorem operand_eq (w : World) (pi : outcome.Place) :
    directOperand w pi = (do
      let b ← Kind.Insts.CoreCmpPartialEqKind.eq w.kind Kind.Widening
      if b then ok (.Ok none,w) else
      let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
        w.ctx.program.exprs.nodes pi.expr
      match n with
      | .Project e l _ _ =>
        let (r,t) ← directRep w {pi with expr := e}
        match r with
        | .Ok v =>
          let top ← v.is_top
          if top then ok (.Ok (some ({pi with expr := e}, l, v)), t)
          else ok (.Ok none,t)
        | .Err h => ok (.Err h,t)
      | _ => ok (.Ok none,w)) := by
  unfold directOperand World.try_late_operand
  simp only [Std.bind_assoc]
  congr 1; funext b
  split
  · simp only [bind_ok,uncurry]
  simp only [Std.bind_assoc]
  congr 1; funext n
  cases n <;> simp only [bind_ok,uncurry]
  unfold directRep directRecall
  simp only [Std.bind_assoc]
  congr 1; funext ⟨r,t,⟨⟩⟩
  cases r <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    WorldEnsure.from_halt,Std.bind_assoc]
  congr 1; funext b; split <;> simp only [bind_ok,uncurry]

end Lemma.Link.WorldStorage
