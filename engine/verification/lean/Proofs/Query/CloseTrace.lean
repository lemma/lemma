module
public import Proofs.Query.RustCloseVisitInputL

/-! The global calls of a close loop in execution order. The projections
of the generated tuples include the two memo fields, even on a turn
which performs only ordinary reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.QueryWorld

namespace Lemma.Link.QueryClose

open Lemma.eval.query.machine

abbrev VisitResult := Machine × eval.query.world.World × eval.heap.Heap

def GlobalTail (M : Machine) (p : eval.outcome.Place) (v : GlobalVisitInput)
    (result : VisitResult) (keep : SpanCheck := PrivateKeep) : Prop :=
  ∃ i g X hx, eval.cells.frame_instance v.heap p.frame = ok i ∧
    eval.cells.instance_definition v.heap i = ok v.definition ∧
    v.world.global_reads v.heap v.definition v.member = ok (g,X,hx) ∧
    M.globals X hx g = ok result ∧ GlobalWork M X hx g result.1 result.2.1 result.2.2 ∧
    keep X hx result.2.1 result.2.2

abbrev visitLoopAt (M : Machine) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (node : Usize) (r : eval.query.table.Record) :=
  M.visit_loop W.ctx.program W.ctx.annotations W.ctx.tables
    W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
    W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
    W.globals W.global_sets heap node r 0#usize

def VisitTurn (M : Machine) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (node c : Usize) (result : VisitResult) (calls : List GlobalVisitInput) (keep : SpanCheck := PrivateKeep) : Prop :=
  ∃ p r V hv N h1 P X hx,
    W.table.place c = ok p ∧ W.record heap p = ok (r,V,hv) ∧ keep W heap V hv ∧
    M.visit_given V hv node c p = ok (N,V,h1) ∧ GivenWork M V hv node p N h1 ∧
    visitLoopAt N V h1 node r = ok (P,tup X (hx,r.global)) ∧ keep V h1 X hx ∧
    OwnScan node r.reads.items.val N V h1 r.reads.items.val.length P X hx ∧
    if r.global then
      ∃ slots table d u fb,
        V.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb) ∧
        calls = [⟨X,hx,slots,table,d,u⟩] ∧ GlobalTail P p ⟨X,hx,slots,table,d,u⟩ result keep
    else calls = [] ∧ result = (P,X,hx)

abbrev closeBodyAt (W : eval.query.world.World) (heap : eval.heap.Heap) (M : Machine) :=
  close_loop.body W.ctx.program W.ctx.annotations W.ctx.tables
    W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
    W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
    W.globals W.global_sets heap M

/-- Each continuation consumes the work pair at the index used by resize.
The list appends either zero or one global input per generated visit. -/
inductive ClosePrefix (keep : SpanCheck) (W : eval.query.world.World) (heap : eval.heap.Heap) (M : Machine) :
    eval.query.world.World → eval.heap.Heap → Machine → List GlobalVisitInput → Prop where
  | start : ClosePrefix keep W heap M W heap M []
  | next {V h N seen i node c work P X hx calls} :
      ClosePrefix keep W heap M V h N seen →
      closeBodyAt V h N = ok (.cont (tup X (hx,P))) →
      N.work.len - 1#usize = ok i → N.work.val[i.val]? = some (node,c) →
      alloc.vec.Vec.resize (BuiltinClone (Usize × Usize)) N.work i (0#usize,0#usize) = ok work →
      N.work.val = work.val ++ [(node,c)] →
      Machine.visit {N with work} V h node c = ok (P,X,hx) →
      VisitTurn {N with work} V h node c (P,X,hx) calls keep →
      ClosePrefix keep W heap M X hx P (seen ++ calls)

def CloseTrace (W : eval.query.world.World) (heap : eval.heap.Heap) (M : Machine)
    (X : eval.query.world.World) (hx : eval.heap.Heap) (out : Closed)
    (calls : List GlobalVisitInput) (keep : SpanCheck := PrivateKeep) : Prop :=
  ∃ last, ClosePrefix keep W heap M X hx last calls ∧ last.work.val = [] ∧
    last.out = out ∧ (∃ vals ps a, MachRep vals hx ps last a) ∧
    closeBodyAt X hx last = ok (.done (tup X (hx,out)))

end Lemma.Link.QueryClose
