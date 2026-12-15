module
public import Proofs.Query.GivenTrace

/-! The two nested find loops. A miss can discard either a partial
condition array or the last copied record before its rep is pushed. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev ElemAnswer := RuleResult Unit × RawWorld × eval.heap.Heap × RawElems

abbrev ElemBudget (P : Program) (A : Annotations) (N : Nat) (work : RuleBuffers → Prop) :=
  P.queryRoom A N ≤ roomCap → ∀ C, BufferFunding C → work C

/-- Each iteration is checked at its own state, including the final turn
that can drop an unfinished prefix. -/
theorem fundedLoop {S T : Type} {P A N} (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T))
    (work : RuleBuffers → S → ControlFlow S T → Prop) (start : S)
    (step : ∀ s, inv s → body s ⦃ r => ElemBudget P A N (fun C => work C s r) ∧
        match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => ElemBudget P A N (fun C => Machine.History body (work C) start t) ∧
      post t ⦄ := by
  refine spec_mono (Machine.history measure inv post body
    (fun s r => ElemBudget P A N (fun C => work C s r)) start step init) ?_
  rintro t ⟨path,result⟩
  refine ⟨?_,result⟩
  intro plan B fund
  clear result init
  induction path with
  | stop call paid => exact .stop call (paid plan B fund)
  | more call paid _ ih => exact .more call (paid plan B fund) ih

abbrev CondState := RawWorld × eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec Rep ×
  alloc.vec.Vec Bool × Bool
abbrev CondAnswer := RuleResult eval.query.world.Conditions × RawWorld × eval.heap.Heap
abbrev CondMove := ControlFlow CondState CondAnswer

def CondRoom (tv : alloc.vec.Vec Usize) (rv : alloc.vec.Vec Rep) (fv : alloc.vec.Vec Bool) :=
  Machine.GraphRoom tv.val.length 8 ∧ Machine.GraphRoom rv.val.length 224 ∧
    Machine.GraphRoom fv.val.length 1

def CondPush (tv : alloc.vec.Vec Usize) (rv : alloc.vec.Vec Rep) (fv : alloc.vec.Vec Bool)
    (t : Usize) (r : Rep) (f : Bool) (V : RawWorld) (hv : eval.heap.Heap) (out : CondMove) :=
  ∃ ts reps forced go, alloc.vec.Vec.push tv t = ok ts ∧ alloc.vec.Vec.push rv r = ok reps ∧
    alloc.vec.Vec.push fv f = ok forced ∧ out = .cont (V,hv,ts,reps,forced,go)

def CondBuffers (C : RuleBuffers) (p : eval.outcome.Place) (list cond : Usize)
    (z : CondState) (out : CondMove) : Prop :=
  let (W,h,tv,rv,fv,_) := z
  CondRoom tv rv fv ∧
    (out = .done (.Ok ⟨tv,rv,fv⟩,W,h) ∨
     ∃ t ha i cp hb res V hv,
      eval.cells.element h list (alloc.vec.Vec.len rv) = ok (t,ha) ∧
      alloc.vec.Vec.len rv + 1#usize = ok i ∧
      eval.reads.element_place ha p.expr p.frame t i cond = ok (cp,hb) ∧
      Machine.GlobalBytes.ElementAt h p list cond rv.len i t cp hb ∧
      W.rep hb cp = ok (res,V,hv) ∧
      match res with
      | .Err e => out = .done (.Err e,V,hv)
      | .Ok r => RepRead C W hb cp V hv r ∧
          ((eval.query.world.pending_place hv t = ok none ∧ CondPush tv rv fv t r true V hv out) ∨
           ∃ pp, eval.query.world.pending_place hv t = ok (some pp) ∧
             ((eval.query.decide.may_bool hv true r = ok false ∧ CondPush tv rv fv t r true V hv out) ∨
              ∃ ans X hx, eval.query.decide.may_bool hv true r = ok true ∧ V.rep hv pp = ok (ans,X,hx) ∧
                match ans with
                | .Err e => out = .done (.Err e,X,hx)
                | .Ok forced => RepRead C V hv pp X hx forced ∧ ∃ empty, forced.is_empty = ok empty ∧
                    CondPush tv rv fv t r (!empty) X hx out)))

abbrev condBody (p : eval.outcome.Place) (list cond n : Usize) :=
  fun (W,h,tv,rv,fv,go) => eval.query.world.World.conditions_loop.body p list cond n W h tv rv fv go

def CondHistory (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (list cond : Usize) (q : CondAnswer) :=
  ∃ n, eval.cells.list_len h list = ok (some n) ∧ n.val ≤ 2^30 ∧
    Machine.History (condBody p list cond n) (CondBuffers C p list cond)
      (W,h,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,true) q

def FoundBuffers (C : RuleBuffers) (W : RawWorld) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (list cond : Usize) (el : RawElems) (q : ElemAnswer) :=
  ∃ res V hv, W.conditions h p list cond = ok (res,V,hv) ∧ CondHistory C W h p list cond (res,V,hv) ∧
    match res with
    | .Err e => q = (.Err e,V,hv,el)
    | .Ok cs => V.found_elements_loop hv el cs 0#usize = ok q

abbrev FindState := RawWorld × eval.heap.Heap × RawElems × Usize
abbrev findBody (p : eval.outcome.Place) (cond : Usize) (ls : alloc.vec.Vec Usize) :=
  fun (W,h,el,k) => eval.query.world.World.find_elements_loop.body p.frame p.expr cond ls W h el k

def FindIteration (C : RuleBuffers) (p : eval.outcome.Place) (cond : Usize) (ls : alloc.vec.Vec Usize)
    (z : FindState) (out : ControlFlow FindState ElemAnswer) : Prop :=
  let (W,h,el,k) := z
  (ls.val.length ≤ k.val ∧ out = ControlFlow.done (.Ok (),W,h,el)) ∨
  ∃ list res V hv a, ls.val[k.val]? = some list ∧ W.found_elements h p list cond el = ok (res,V,hv,a) ∧
    FoundBuffers C W h p list cond el (res,V,hv,a) ∧
    match res with
    | .Err e => out = ControlFlow.done (.Err e,V,hv,a)
    | .Ok _ => ∃ j : Usize, j.val = k.val + 1 ∧ out = ControlFlow.cont (V,hv,a,j)

end Lemma.Link.QueryWorld
