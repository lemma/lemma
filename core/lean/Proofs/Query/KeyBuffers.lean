module
public import Proofs.Machine.BytesKeyFrames
public import Proofs.Query.RuleBuffers

/-! A key scan owns a vector of forced instances per thunk. The pending
branch first copies the instance ids and then attaches a place to each. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev RuleInstances := alloc.vec.Vec (Usize × Option eval.outcome.Place)
abbrev RuleKeyAnswer := RuleResult Unit × eval.query.world.World × eval.heap.Heap × IdSet

inductive InstanceWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (t : Usize) : RuleResult RuleInstances × eval.query.world.World × eval.heap.Heap → Prop where
  | none {v} : h.cells.val[t.val]? = some (.Ready v) →
      eval.cells.instance_of_value h v = ok none → C.vector 0 32 →
      InstanceWork C W h t (.Ok (alloc.vec.Vec.new _),W,h)
  | ready {v j fs} : h.cells.val[t.val]? = some (.Ready v) →
      eval.cells.instance_of_value h v = ok (some j) →
      alloc.vec.Vec.push (alloc.vec.Vec.new _) (j,none) = ok fs → C.vector fs.val.length 32 →
      InstanceWork C W h t (.Ok fs,W,h)
  | miss {e f x V hv} : h.cells.val[t.val]? = some (.Pending e f) →
      W.rep h ⟨f,e⟩ = ok (.Err x,V,hv) → C.vector 0 32 → InstanceWork C W h t (.Err x,V,hv)
  | hit {e f V hv r js fs} : h.cells.val[t.val]? = some (.Pending e f) →
      RepRead C W h ⟨f,e⟩ V hv r → eval.query.world.insts_of hv r = ok js →
      C.vector js.val.length 8 →
      V.forced_insts_loop (alloc.vec.Vec.new _) f e js 0#usize = ok (tup V fs) →
      fs.val = js.val.map (fun j => (j,some ⟨f,e⟩)) → C.vector fs.val.length 32 →
      InstanceWork C W h t (.Ok fs,V,hv)

inductive KeyBatches (ctx : eval.context.Ctx) (base : eval.heap.Heap) (fs : RuleInstances) :
    Nat → eval.heap.Heap → Prop where
  | start : KeyBatches ctx base fs 0 base
  | next {h hv k i x n} : KeyBatches ctx base fs k h → fs.val[k]? = some (i,x) →
      eval.keyed.key_len ctx h i = ok n → Machine.GlobalBytes.KeyFrames ctx h i n.val hv →
      KeyBatches ctx base fs (k+1) hv

def KeyForce (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap) (t : Usize)
    (d : IdSet) (q : RuleKeyAnswer) : Prop :=
  ∃ res V hv, W.forced_insts h t = ok (res,V,hv) ∧ InstanceWork C W h t (res,V,hv) ∧
    match res with
    | .Err e => q = (.Err e,V,hv,d)
    | .Ok fs => q.1 = .Ok () ∧ ∃ po, ∃ X : eval.query.world.World, ∃ s, eval.query.world.pending_place hv t = ok po ∧
        (match po with
         | none => (X,s) = (V,d)
         | some p => ∃ i flag, V.id p = ok (i,X) ∧ d.insert i = ok (flag,s)) ∧ C.ids s ∧
        eval.query.world.World.key_reads_loop0 X.ctx.program X.ctx.annotations X.ctx.tables
          X.ctx.request X.kind X.rows_limit X.depth_limit X.table X.canon X.swaps X.finished X.waiting
          X.asked X.wanted X.runs X.gives X.classes X.reached X.renamer X.depths X.globals
          X.global_sets hv s W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request fs 0#usize =
            ok (sdone q.2.1 q.2.2.1 q.2.2.2) ∧ KeyBatches W.ctx hv fs fs.val.length q.2.2.1

inductive KeyPrefix (C : RuleBuffers) (items : IdSet) (W : eval.query.world.World)
    (h : eval.heap.Heap) (d : IdSet) : Nat → eval.query.world.World → eval.heap.Heap → IdSet → Prop where
  | start : C.ids d → KeyPrefix C items W h d 0 W h d
  | next {k X hx s t V hv z} :
      KeyPrefix C items W h d k X hx s → items.items.val[k]? = some t →
      X.key_reads hx t s = ok (.Ok (),V,hv,z) → KeyForce C X hx t s (.Ok (),V,hv,z) →
      C.ids z → KeyPrefix C items W h d (k+1) V hv z

theorem KeyPrefix.stored {C items W h d k X hx s}
    (trace : KeyPrefix C items W h d k X hx s) : C.ids s := by
  cases trace <;> assumption

inductive KeyLoop (C : RuleBuffers) (items : IdSet) (W : eval.query.world.World)
    (h : eval.heap.Heap) (d : IdSet) : RuleKeyAnswer → Prop where
  | done {V hv z} : KeyPrefix C items W h d items.items.val.length V hv z →
      KeyLoop C items W h d (.Ok (),V,hv,z)
  | miss {k X hx s t x V hv z} : KeyPrefix C items W h d k X hx s →
      items.items.val[k]? = some t → X.key_reads hx t s = ok (.Err x,V,hv,z) →
      KeyForce C X hx t s (.Err x,V,hv,z) → C.ids z → KeyLoop C items W h d (.Err x,V,hv,z)

def KeyWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (d : IdSet) (q : RuleKeyAnswer) : Prop :=
  (∃ n, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    (∀ l, n ≠ .Unique l) ∧ (∀ l, n ≠ .Index l) ∧ q = (.Ok (),W,h,d)) ∨
  ∃ l res V hv, (W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Unique l) ∨
    W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Index l)) ∧
    W.recall h {p with expr := l} = ok (res,V,hv) ∧
    match res with
    | .Err x => q = (.Err x,V,hv,d)
    | .Ok rc => C.copy V hv rc ∧ ∃ active, rc.rep.is_top = ok active ∧
        if active then V.key_rules_loop0 hv d rc.elems 0#usize = ok q ∧ KeyLoop C rc.elems V hv d q
        else q = (.Ok (),V,hv,d)

end Lemma.Link.QueryWorld
