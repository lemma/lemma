module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SizeLists

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.Link.QueryTable

abbrev BodySearch := heap.Heap → Slice outcome.Entry →
  Result (core.result.Result Gathered query.table.Halt × heap.Heap × alloc.vec.Vec outcome.Place)

/-- Every outcome of the search with the list fixed follows the same merge and read rules. -/
def bodyAfter (h : heap.Heap) (a : lists.At) (v e : Usize)
    (g : Gathered) (more : alloc.vec.Vec outcome.Place) (run : BodySearch) :
    Result (core.result.Result Unit query.table.Halt × heap.Heap ×
      Gathered × alloc.vec.Vec outcome.Place) := do
  let ((_, ps), h1) ← directElements h a.place v e
  let (r, m) ← directNeed a.look.reps (alloc.vec.Vec.deref ps) more
  match r with
  | .Err reason => ok (.Err reason,h1,g,m)
  | .Ok false => ok (.Ok (),h1,g,m)
  | .Ok true =>
    let (empty,top,fin,values) ← lists.try_elementwise_loop a.look.ctx.program
      a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request a.look.reps ps
      false false false true 0#usize
    if empty then ok (.Ok (),h1,g,m)
    else if top then
      let r ← Lemma.Link.QueryLists.directTop
      let dst ← Lemma.Link.QueryLists.directJoinRep g r
      let first ← Lemma.Link.QueryLists.directRead dst a.rho
      let out ← Lemma.Link.QueryLists.directReadPlaces first (alloc.vec.Vec.deref ps)
      ok (.Ok (),h1,out,m)
    else
      let dst ← if fin then do
          let r ← Lemma.Link.QueryLists.directFinal
          Lemma.Link.QueryLists.directJoinRep g r
        else ok g
      if values then
        let fixed ← lift (Array.to_slice (Array.make 1#usize
          [({place := a.rho, outcome := .Val v} : outcome.Entry)]))
        let (answer,h2,_) ← run h1 fixed
        match answer with
        | .Err (.Need _) => fail .panic
        | .Err (.Stop reason) => ok (.Err (.Stop reason),h2,dst,m)
        | .Ok hits =>
          let (joined,gives) ← if hits.any then do
              let merged ← Lemma.Link.QueryLists.directJoinRep dst hits.rep
              ok (merged,true)
            else ok (dst,fin)
          if gives then
            let first ← Lemma.Link.QueryLists.directRead joined a.rho
            let out ← Lemma.Link.QueryLists.directReadPlaces first (alloc.vec.Vec.deref ps)
            ok (.Ok (),h2,out,m)
          else ok (.Ok (),h2,joined,m)
      else if fin then
        let first ← Lemma.Link.QueryLists.directRead dst a.rho
        let out ← Lemma.Link.QueryLists.directReadPlaces first (alloc.vec.Vec.deref ps)
        ok (.Ok (),h1,out,m)
      else ok (.Ok (),h1,dst,m)

/-- Factor the shared suffix of the successful and final-source branches.
    The host is the direct instance, whose writes always succeed. -/
theorem body_direct (h : heap.Heap) (a : lists.At) (v e : Usize)
    (g : Gathered) (more : alloc.vec.Vec outcome.Place) :
    Lemma.Size.directEw h a v e g more = bodyAfter h a v e g more
      (fun h1 fixed => Lemma.Link.QueryLists.directSearch h1 a.look a.place .Values fixed (alloc.vec.Vec.new outcome.Place)) := by
  unfold bodyAfter Lemma.Size.directEw lists.try_elementwise
  simp only [Lemma.Size.direct_rows,Lemma.Size.direct_needed,direct_violation,blankViolation,
    direct_join,direct_read,Lemma.Size.direct_body_reads,direct_search,
    Std.bind_assoc,uncurry,bind_ok,lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]
  repeat' first | (congr 1; funext x) | (split <;> try
    simp_all only [Std.bind_assoc,uncurry,bind_ok,
      QueryWorld.from_residual_err',Bool.false_eq_true,↓reduceIte])

  all_goals simp only [core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
    core.fmt.rt.Argument,core.fmt.Arguments,bind_fail,bind_ok]

end Lemma.Link.QueryLists
