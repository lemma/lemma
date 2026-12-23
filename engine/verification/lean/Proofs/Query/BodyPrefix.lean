module
public import Proofs.Query.OperatorResult
public import Proofs.Query.BodyMerge
public import Proofs.Query.RustLists1Base

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

set_option maxHeartbeats 1300000 in
open Lemma.eval.query.table

/-- A list violation is recorded before the row scan. Each index of the
    violation, the merge, and the read can be refused independently. -/
theorem MergeHost.list_violation (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {p : outcome.Place} {π : Place} {more : MorePlaces}
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hg : GatheredRep nodes h g ARep.empty [] false) (hr : PlaceRep nodes h p π)
    (positive : 0 < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    {post : OperatorAnswer → Prop}
    {k : Gathered → M → Result (OperatorReturn M)}
    (next : ∀ dst t xs, live t (prior ++ xs) → Passed m (prior ++ xs) →
      (do let r ← directFinal
          let joined ← directJoinRep g r
          directRead joined p) = ok dst →
      k dst t ⦃ OperatorEnded m live (prior ++ xs) post ⦄) :
    (do let (r,t) ← lists.violation_rep (table.IndexBuffer.Blanket host) false state
        let r1 ← lists.allocated r
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue rep =>
          let (j,g1,u) ← g.try_join_rep (table.IndexBuffer.Blanket host) rep t
          let j1 ← lists.allocated j
          let cj ← core.result.Result.Insts.CoreOpsTry.branch j1
          match cj with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r2,g2,v) ← Gathered.try_read (table.IndexBuffer.Blanket host)
              (plan.typing.Slot.Blanket outcome.Place host) g1 p u
            let r3 ← lists.allocated r2
            let cr ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cr with
            | core.ops.control_flow.ControlFlow.Continue _ => k g2 v
            | core.ops.control_flow.ControlFlow.Break residual =>
              let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AResult (core.convert.FromSame query.table.Halt) residual
              ok (err,h,more,v)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              AResult (core.convert.FromSame query.table.Halt) residual
            ok (err,h,more,u)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            AResult (core.convert.FromSame query.table.Halt) residual
          ok (err,h,more,t)) ⦃ OperatorEnded m live prior post ⦄ := by
  obtain ⟨xs,ax,t,⟨rep,cv,active,grants,direct⟩ | ⟨reason,no,stop⟩⟩ :=
    b.violation_checked false width here paid start
  case inr =>
    simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  change directFinal = ok rep at direct
  have repOk := final_rep_spec nodes h
  rw [direct,spec_ok] at repOk
  have cap : ARep.empty.size + (ARep.plain true AParts.empty).size ≤ bound := by
    change 0 + 0 ≤ bound
    omega
  obtain ⟨ys,ay,u,⟨g1,cj,ready,pass,join⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.gather_rep width active grants hg repOk cap room cells start
  case inr =>
    simp only [cv,no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    rw [List.append_assoc] at stop
    exact OperatorEnded.refused (ax.append ay) paid stop
  obtain ⟨C,valid⟩ := gathered_after_join hw hg repOk cap room join
  obtain ⟨zs,az,v,⟨dst,cr,alive,passed,read⟩ | ⟨reason,discard,no,stop⟩⟩ :=
    b.gather_read slots width ready pass hn hw valid hr positive room cells start bytes
  case inr =>
    simp only [cv,cj,no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    rw [List.append_assoc,List.append_assoc] at stop
    exact OperatorEnded.refused (ax.append (ay.append az)) paid stop
  simp only [cv,cj,cr,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
  rw [List.append_assoc,List.append_assoc] at alive passed
  refine spec_mono (next dst v _ alive passed ?_) (fun _ done => done.prepend
    (ax.append (ay.append az)) paid)
  simp only [direct,join,read,bind_ok]

end Lemma.Ir.Execution
