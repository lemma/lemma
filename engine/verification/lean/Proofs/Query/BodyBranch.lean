module

public import Proofs.Query.BodyRun

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type}

def bodyFixed (a : lists.At) (v : Usize) : Slice outcome.Entry :=
  Array.to_slice (Array.make 1#usize [({place := a.rho, outcome := .Val v} : outcome.Entry)])

/-- Factor the tail reached after any final source has been merged. -/
def bodyNext (host : storage.Storage M) (h : heap.Heap) (a : lists.At) (v : Usize)
    (ps : Slice outcome.Place) (g : Gathered) (more : MorePlaces)
    (fin values : Bool) (state : M) : Result (BodyReturn M) := do
  if values then bodyRun host h a.look a.place a.rho ps g fin (bodyFixed a v) more state
  else if fin then bodyFinish host h a.rho ps g more state
  else ok (.Ok (),h,g,more,state)

def bodyBranch (host : storage.Storage M) (h : heap.Heap) (a : lists.At) (v : Usize)
    (ps : Slice outcome.Place) (g : Gathered) (more : MorePlaces)
    (empty top fin values : Bool) (state : M) : Result (BodyReturn M) := do
  if empty then ok (.Ok (),h,g,more,state)
  else if top || fin then
    let (r,t) ← lists.violation_rep (table.IndexBuffer.Blanket host) top state
    match r with
    | .Err reason => ok (.Err (.Stop reason),h,g,more,t)
    | .Ok rep =>
      let (r,dst,u) ← g.try_join_rep (table.IndexBuffer.Blanket host) rep t
      match r with
      | .Err reason => ok (.Err (.Stop reason),h,dst,more,u)
      | .Ok _ =>
        if top then bodyFinish host h a.rho ps dst more u
        else bodyNext host h a v ps dst more fin values u
  else bodyNext host h a v ps g more fin values state

set_option maxHeartbeats 900000 in
theorem body_branch (host : storage.Storage M) (h : heap.Heap) (a : lists.At) (v e : Usize)
    (g : Gathered) (more : MorePlaces) (state : M) :
    lists.try_elementwise (steps_lists.MapBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) h a v e g more state = (do
      let (r,h1,t) ← lists.try_element_places (steps_lists.MapBuffer.Blanket host) h a.place v e state
      match r with
      | .Err reason => ok (.Err (.Stop reason),h1,g,more,t)
      | .Ok pair =>
        let ps := pair.2
        let places := alloc.vec.Vec.deref ps
        let (r,m,u) ← try_need_in_order (plan.typing.Slot.Blanket outcome.Place host) a.look.reps
          places more t
        match r with
        | .Err reason => ok (.Err reason,h1,g,m,u)
        | .Ok false => ok (.Ok (),h1,g,m,u)
        | .Ok true =>
          let (empty,top,fin,values) ← lists.try_elementwise_loop a.look.ctx.program
            a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request a.look.reps ps
            false false false true 0#usize
          bodyBranch host h1 a v places g m empty top fin values u) := by
  unfold lists.try_elementwise bodyBranch bodyNext bodyRun bodyValue bodyFinish bodyFixed
  simp only [SearchBuffer.Blanket,uncurry,bind_ok,lists.allocated,lift,
    core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext ⟨r,h1,t⟩
  cases r <;> simp only [uncurry,bind_ok,WorldEnsure.from_halt]
  congr 1
  funext ⟨r,m,u⟩
  rcases r with (flag|reason) <;> simp only [uncurry,bind_ok,WorldEnsure.from_halt]
  cases flag <;> simp only [Bool.false_eq_true,↓reduceIte]
  · congr 1
    funext ⟨empty,top,fin,values⟩
    cases empty <;> cases top <;> cases fin <;> cases values <;>
      simp only [uncurry,Bool.or_true,Bool.or_false,Bool.false_eq_true,↓reduceIte]
    all_goals
      repeat' (congr 1; funext ⟨r,t⟩; cases r <;> simp only
        [uncurry,bind_ok,WorldEnsure.from_halt])
    all_goals split <;> try simp only [core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
      core.fmt.rt.Argument,core.fmt.Arguments,bind_ok]
    all_goals
      repeat' (congr 1; funext ⟨r,t⟩; cases r <;> simp only
        [uncurry,bind_ok,WorldEnsure.from_halt])

end Lemma.Ir.Execution
