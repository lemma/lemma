module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectForce
public import Proofs.Query.SizeJunction
public import Proofs.Query.DirectRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link.QueryTable Lemma.Link.Lists Lemma.eval.query.astep

theorem direct_join (g : Gathered) (r : eval.query.table.Rep) :
    Gathered.try_join_rep directIds g r () = (do
      let g1 ← Lemma.Link.QueryLists.directJoinRep g r
      ok (.Ok (),g1,())) := by
  have work := Lemma.Size.eval_query_astep_Gathered_try_join_rep g r
  unfold Lemma.Link.QueryLists.directJoinRep
  unfold Lemma.Link.QueryTable.directIds at *
  generalize Gathered.try_join_rep _ g r () = x at *
  cases x with
  | ret a =>
    obtain ⟨eq,_⟩ := post_ok.mp work
    rcases a with ⟨res,dst,⟨⟩⟩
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

/-- One end element forced and joined (the body of `end_of` after `element`). -/
def endForce (heap1 : eval.heap.Heap) (look : eval.query.astep.Look) (t : Usize)
    (g : eval.query.astep.Gathered) (rho : eval.outcome.Place) :
    Result ((core.result.Result Unit eval.query.table.Halt) × eval.heap.Heap ×
      eval.query.astep.Gathered) := do
  let (r, heap2) ← directForce heap1 look t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok (), heap2, g)
    | some p =>
      let (r1, e) := p
      let g1 ← Lemma.Link.QueryLists.directJoinRep g r1
      let g2 ← Lemma.Link.QueryLists.directRead g1 rho
      match e with
      | none => ok (core.result.Result.Ok (), heap2, g2)
      | some e1 =>
        let g3 ← Lemma.Link.QueryLists.directRead g2 e1
        ok (core.result.Result.Ok (), heap2, g3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.query.table.Halt) residual
    ok (r1, heap2, g)

def endRow (h : eval.heap.Heap) (a : lists.At) (v : Usize) (first : Bool) (g : Gathered) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × Gathered) := do
  let n ← lists.length h v
  if n = 0#usize then ok (.Ok (),h,g)
  else if first then
    let (t,h1) ← eval.cells.element h v 0#usize
    endForce h1 a.look t g a.rho
  else
    let k ← n - 1#usize
    let (t,h1) ← eval.cells.element h v k
    endForce h1 a.look t g a.rho

theorem direct_end_row (h : eval.heap.Heap) (a : lists.At) (v : Usize) (first : Bool)
    (g : Gathered) :
    lists.end_of directRows directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.outcome.Place) h a v first g () = (do
      let (r,h1,g1) ← endRow h a v first g
      ok (r,h1,g1,())) := by
  unfold lists.end_of endRow endForce directForce
  simp only [Std.bind_assoc]
  congr 1
  funext n
  split
  · simp only [bind_ok,uncurry]
  cases first
  case' false =>
    simp only [Bool.false_eq_true,↓reduceIte,Std.bind_assoc]
    congr 1
    funext k
  all_goals
    simp only [↓reduceIte,direct_row,Std.bind_assoc,uncurry,bind_ok,lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch]
    congr 1
    funext row
    congr 1
    funext result
    rcases result with ⟨(value|reason),⟨⟩⟩
    case Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rcases value with _ | ⟨r,_|p⟩ <;>
      simp only [direct_join,direct_read,Std.bind_assoc,uncurry,bind_ok]

theorem direct_search (h : eval.heap.Heap) (look : Look) (p : eval.outcome.Place)
    (mode : Mode) (fixed : Slice eval.outcome.Entry) (more : alloc.vec.Vec eval.outcome.Place) :
    try_search plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer
        plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchStep h look p mode fixed more () =
      (do
        let (r,h1,m1) ← Lemma.Link.QueryLists.directSearch h look p mode fixed more
        ok (r,h1,m1,())) := by
  unfold Lemma.Link.QueryLists.directSearch
  generalize try_search _ _ h look p mode fixed more () = x
  cases x with
  | ret a =>
    rcases a with ⟨r,h1,m1,⟨⟩⟩
    simp only [uncurry,bind_ok]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

end Lemma.Link.QueryLists
