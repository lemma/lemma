module
public import Proofs.Query.ConditionBuffers
public import Proofs.Query.RustWorldElemsAll

/-! The six element producers share the same two growing sets. Each
successful producer hands both sets to its successor. A miss returns the
current pair, including any earlier additions in the failing producer. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev ElemCheck := RawElems → Prop

def SizedPair (el : RawElems) := SizedElems el ∧ SmallReads el.families

def OperandWork (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap)
    (lp : eval.outcome.Place) (el : RawElems) (q : ElemAnswer)
    (run : RawWorld → eval.heap.Heap → Rep → Prop) :=
  ∃ res V hv, W.rep h lp = ok (res,V,hv) ∧
    match res with
    | .Err e => q = (.Err e,V,hv,el)
    | .Ok r => RepRead C W h lp V hv r ∧ run V hv r

abbrev MemberCursorAt := RawWorld × eval.heap.Heap × RawElems × Usize
abbrev memberElemStep (ctx : eval.context.Ctx) (d : IdSet) (l : Usize) (js : alloc.vec.Vec Usize) :=
  fun (W,h,el,k) => eval.query.world.World.member_elements_loop.body d ctx.program.exprs.nodes
    ctx.program.exprs.slots ctx.program.definitions ctx.program.measures ctx.program.root
    ctx.annotations ctx.tables ctx.request l js W h el k

def MemberSelection (ctx : eval.context.Ctx) (l : Usize) (js : alloc.vec.Vec Usize)
    (z : MemberCursorAt) :=
  js.val.length ≤ z.2.2.2.val ∨ ∃ u, js.val[z.2.2.2.val]? = some u ∧ Machine.GlobalBytes.MemberProbe ctx z.2.1 u l

def MemberBuffers (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (d : IdSet) (el : RawElems) (q : ElemAnswer) :=
  ∃ n, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    match projNode n with
    | none => q = (.Ok (),W,h,el)
    | some (j,u) => OperandWork C W h {p with expr := j} el q fun V hv r =>
        ∃ js, eval.query.world.insts_of hv r = ok js ∧ C.vector js.val.length 8 ∧
          V.member_elements_loop hv d el W.ctx.program.exprs.nodes W.ctx.program.exprs.slots
            W.ctx.program.definitions W.ctx.program.measures W.ctx.program.root W.ctx.annotations
            W.ctx.tables W.ctx.request u js 0#usize = ok q ∧
          Machine.History (memberElemStep W.ctx d u js) (fun z _ => MemberSelection W.ctx u js z)
            (V,hv,el,0#usize) q

def PickedBuffers (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (el : RawElems) (q : ElemAnswer) :=
  ∃ n l, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ eval.query.world.picks_from n = ok l ∧
    match l with
    | none => q = (.Ok (),W,h,el)
    | some u => ∃ res V hv, W.recall h {p with expr := u} = ok (res,V,hv) ∧
        match res with
        | .Err e => q = (.Err e,V,hv,el)
        | .Ok rc => C.copy V hv rc ∧ ∃ active, rc.rep.is_top = ok active ∧
            if active then V.picked_elements_loop hv el rc.elems 0#usize = ok q
            else q = (.Ok (),V,hv,el)

abbrev EndCursor := RawWorld × eval.heap.Heap × RawElems × Usize
abbrev endStep (first : Bool) (ls : alloc.vec.Vec Usize) :=
  fun (v,h,a,k) => endBody first ls v h a k

/-- Selection happens before pending_place and recall, including a blocked recall. -/
def EndSelection (first : Bool) (ls : alloc.vec.Vec Usize) (z : EndCursor) : Prop :=
  ls.val.length ≤ z.2.2.2.val ∨ ∃ v n, ls.val[z.2.2.2.val]? = some v ∧
    eval.cells.list_len z.2.1 v = ok (some n) ∧
    (n.val = 0 ∨ ∃ i t hv, endIdx first n = ok i ∧
      Machine.GlobalBytes.ElementWrites z.2.1 v i t hv)

def EndBuffers (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (el : RawElems) (q : ElemAnswer) :=
  ∃ n, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    match endNode n with
    | none => q = (.Ok (),W,h,el)
    | some (l,first) => OperandWork C W h {p with expr := l} el q fun V hv r =>
        ∃ ls, eval.query.world.lists_of r = ok ls ∧ C.vector ls.val.length 8 ∧
          loop (endStep first ls) (V,hv,el,0#usize) = ok q ∧
          Machine.History (endStep first ls) (fun z _ => EndSelection first ls z) (V,hv,el,0#usize) q

def FindBuffers (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (el : RawElems) (q : ElemAnswer) :=
  ∃ n, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    match findNode n with
    | none => q = (.Ok (),W,h,el)
    | some (l,c) => OperandWork C W h {p with expr := l} el q fun V hv r =>
        ∃ ls, eval.query.world.lists_of r = ok ls ∧ C.vector ls.val.length 8 ∧
          V.find_elements_loop hv p.frame p.expr el c ls 0#usize = ok q ∧
          Machine.History (findBody p c ls) (FindIteration C p c ls) (V,hv,el,0#usize) q

inductive ElemStage where
  | pass | member | picked | last | find

inductive ElemProducer (C : RuleBuffers) (p : eval.outcome.Place) (d : IdSet)
    (W : RawWorld) (h : eval.heap.Heap) (el : RawElems) (q : ElemAnswer) : ElemStage → Prop where
  | pass : W.pass_elements h p d el = ok q → ElemProducer C p d W h el q .pass
  | member : W.member_elements h p d el = ok q → MemberBuffers C W h p d el q →
      ElemProducer C p d W h el q .member
  | picked : W.picked_elements h p el = ok q → PickedBuffers C W h p el q →
      ElemProducer C p d W h el q .picked
  | last : W.end_elements h p el = ok q → EndBuffers C W h p el q →
      ElemProducer C p d W h el q .last
  | find : W.find_elements h p el = ok q → FindBuffers C W h p el q →
      ElemProducer C p d W h el q .find

inductive ElemChain (C : RuleBuffers) (check : ElemCheck) (p : eval.outcome.Place) (d : IdSet) :
    List ElemStage → RawWorld → eval.heap.Heap → RawElems → ElemAnswer → Prop where
  | last {W h el q} : ElemProducer C p d W h el q .find → check q.2.2.2 →
      ElemChain C check p d [.find] W h el q
  | stop {stage rest W h el x V hv a} : ElemProducer C p d W h el (.Err x,V,hv,a) stage → check a →
      ElemChain C check p d (stage :: rest) W h el (.Err x,V,hv,a)
  | next {stage rest W h el V hv a q} : ElemProducer C p d W h el (.Ok (),V,hv,a) stage → check a →
      ElemChain C check p d rest V hv a q → ElemChain C check p d (stage :: rest) W h el q

def ElementsWork (C : RuleBuffers) (check : ElemCheck) (W : RawWorld) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (el : RawElems) (q : ElemAnswer) :=
  ∃ hv a, eval.query.world.add_list_elements h r el = ok (hv,a) ∧
    ListCopy h r el (hv,a) ∧ check a ∧
    ElemChain C check p d [.pass,.member,.picked,.last,.find] W hv a q

end Lemma.Link.QueryWorld
