module
public import Proofs.Query.RuleBuffers

/-! The list/body inserts precede the product lookup. A suspension there
keeps both writes. A successful product join is overwritten by the Top join. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

open Lemma.Machine.GlobalBytes

abbrev BodyAnswer := RuleResult Unit × eval.query.world.World × eval.heap.Heap × Rep × IdSet ×
  eval.query.world.Elems

def BodyFinish (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (bp : eval.outcome.Place) (r : Rep) (d : IdSet) (el : eval.query.world.Elems)
    (product map : Bool) (q : BodyAnswer) : Prop :=
  if product then
    ∃ res V hv, W.rep h bp = ok (res,V,hv) ∧
      match res with
      | .Err e => q = (.Err e,V,hv,r,d,el)
      | .Ok br => ∃ a y, RepRead C W h bp V hv br ∧ RuleJoin C r br a ∧
          TopJoin C a y ∧ q = (.Ok (),V,hv,y,d,el)
  else
    ∃ y, TopJoin C r y ∧
      if map then ∃ t hv flag z, eval.cells.thunk_pending h bp.expr bp.frame = ok (t,hv) ∧
        DraftCall h (.Pending bp.expr bp.frame) t hv ∧
        el.elems.insert t = ok (flag,z) ∧ q = (.Ok (),W,hv,y,d,{el with elems := z})
      else q = (.Ok (),W,h,y,d,el)

def RuleBodyRun (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (el : eval.query.world.Elems)
    (l b : Usize) (product map : Bool) (q : BodyAnswer) : Prop :=
  let lp := {p with expr := l}
  ∃ res V hv, W.rep h lp = ok (res,V,hv) ∧
    match res with
    | .Err e => q = (.Err e,V,hv,r,d,el)
    | .Ok lr => RepRead C W h lp V hv lr ∧ ∃ active, lr.is_top = ok active ∧
      if active then ∃ i X flag a t h2 bf h3 j Y added z,
        V.id lp = ok (i,X) ∧ d.insert i = ok (flag,a) ∧ C.ids a ∧
        eval.cells.thunk_pending hv l p.frame = ok (t,h2) ∧
        eval.cells.frame_extend h2 p.frame p.expr t 0#usize = ok (bf,h3) ∧
        (DraftCall hv (.Pending l p.frame) t h2 ∧ FrameWrite h2 p.frame p.expr t 0#usize bf h3) ∧
        X.id ⟨bf,b⟩ = ok (j,Y) ∧ a.insert j = ok (added,z) ∧ C.ids z ∧
        BodyFinish C Y h3 ⟨bf,b⟩ r z el product map q
      else q = (.Ok (),V,hv,r,d,el)

def BodyWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (el : eval.query.world.Elems) (q : BodyAnswer) : Prop :=
  ∃ n, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    match bodyNode2 n with
    | none => q = (.Ok (),W,h,r,d,el)
    | some (l,b,product,map) => RuleBodyRun C W h p r d el l b product map q

end Lemma.Link.QueryWorld
