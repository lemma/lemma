module
public import Proofs.Plan.BoundRep
public import Proofs.Machine.BytesDimension
public import Proofs.Query.SegmentSpace
public import Proofs.Steps.GivenAmountDefs
public import Proofs.Steps.GivenShapeTop

/-! Shape probes run before reading. Every attempted unit traverses its
own path even when that site or its subsequent row or rank check fails. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

abbrev RawFactors := Slice eval.request.ReqFactor
abbrev ShapeSiteCursor := Usize × Usize × Bool

abbrev siteBody (ctx : eval.context.Ctx) (segs : alloc.vec.Vec eval.heap.Seg) (z : ShapeSiteCursor) :=
  eval.context.Ctx.site_loop.body ctx.program.exprs ctx.program.definitions ctx.program.measures
    ctx.program.root ctx.annotations ctx.tables ctx.request segs z.1 z.2.1 z.2.2

def SiteEdge (segs : alloc.vec.Vec eval.heap.Seg) (z : ShapeSiteCursor)
    (r : ControlFlow ShapeSiteCursor (Usize × Bool)) :=
  (z.2.2 = true ∧ z.2.1.val < segs.val.length) ∨ r = .done (z.1,z.2.2)

def ShapeSite (ctx : eval.context.Ctx) (h : eval.heap.Heap) (path : Usize) (out : Option Usize) :=
  ∃ segs d b, SegmentSpace h path segs ∧ segs.val.length ≤ 2^32 ∧
    History (siteBody ctx segs) (SiteEdge segs)
      (ctx.program.root,0#usize,true) (d,b) ∧ out = if b then some d else none

theorem shapeSite {nodes ctx h path k out} (wf : WfHeap nodes h) (rep : PathRep h (path : Usize).val k)
    (limit : k.length ≤ 2^32) (call : eval.context.Ctx.site ctx h path = ok out) :
    ShapeSite ctx h path out := by
  obtain ⟨segs,read,space,rel⟩ := spec_imp_exists (segmentSpaceBound wf rep (.inr limit))
  unfold eval.context.Ctx.site at call
  rw [read,bind_ok] at call
  obtain ⟨⟨d,b⟩,run,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨segs,d,b,space,rel.length_eq.trans_le limit,?_,by cases b <;> simpa using call.symm⟩
  refine (historyOfCall (body := siteBody ctx segs) (work := SiteEdge segs) (t := (d,b))
    (s := (ctx.program.root,0#usize,true)) (fun _ => True) (fun _ => True) run trivial ?_).1
  rintro ⟨u,i,valid⟩ - r body
  refine ⟨?_,by cases r <;> trivial⟩
  dsimp only [siteBody,eval.context.Ctx.site_loop.body] at body
  split at body
  · split at body
    · exact .inl ⟨by assumption,by dsimp only; scalar_tac⟩
    · exact .inr (Result.ok_injective body).symm
  · exact .inr (Result.ok_injective body).symm

abbrev UnitTestCursor := Sup × Bool × Usize
abbrev testBody (ctx : eval.context.Ctx) (h : eval.heap.Heap) (fs : RawFactors) (z : UnitTestCursor) :=
  units_ok_loop.body ctx.program ctx.annotations ctx.tables ctx.request h fs z.1 z.2.1 z.2.2

def TestEdge (ctx : eval.context.Ctx) (h : eval.heap.Heap) (fs : RawFactors) (z : UnitTestCursor)
    (r : ControlFlow UnitTestCursor Bool) : Prop :=
  match r with
  | .done b => b = z.2.1 ∧ (b = false ∨ fs.val.length ≤ z.2.2.val)
  | .cont t => z.2.1 = true ∧ t.2.2.val = z.2.2.val+1 ∧
    ∃ f o, fs.val[z.2.2.val]? = some f ∧ ctx.site h f.path = ok o ∧ ShapeSite ctx h f.path o

def TestsPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup) (fs : RawFactors) (b : Bool) :=
  History (testBody ctx h fs) (TestEdge ctx h fs) (s,true,0#usize) b

theorem testsPath {nodes ctx h s fs b fl n} (wf : WfHeap nodes h)
    (factors : List.Forall₂ (ReqFactorRep h) (fs : RawFactors).val fl)
    (cap : (ReqVal.amount n fl).cost + 64 ≤ 2^32) (call : units_ok ctx h s fs = ok b) :
    TestsPath ctx h s fs b := by
  refine (historyOfCall (body := testBody ctx h fs) (work := TestEdge ctx h fs)
    (s := (s,true,0#usize)) (t := b) (fun _ => True) (fun _ => True) call trivial ?_).1
  rintro ⟨sup,valid,i⟩ - r body
  refine ⟨?_,by cases r <;> trivial⟩
  dsimp only [testBody,units_ok_loop.body] at body
  split at body
  · split at body
    · obtain ⟨f,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨o,site,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨sup',pass⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have slot := QueryCanon.slice_index_eq_ok get
      obtain ⟨x,hx,rep⟩ := Lemma.Link.forall₂_getElem? factors slot
      have len : 8*(x.1.length+3) ≤ (fl.map fun y => 8*(y.1.length+3)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hx))
      rw [ReqVal.cost] at cap
      exact ⟨by assumption,by simpa using (usize_add_eq_ok.mp inc).2,f,o,slot,site,
        shapeSite wf rep.1 (by omega) site⟩
    · cases Result.ok_injective body; exact ⟨rfl,.inr (by dsimp only; scalar_tac)⟩
  · cases Result.ok_injective body; exact ⟨rfl,.inl (by simp_all)⟩

theorem factorLimit {h fs fl n} (rep : List.Forall₂ (ReqFactorRep h) (fs : RawFactors).val fl)
    (cap : (ReqVal.amount n fl).cost + 64 ≤ 2^32) : fs.val.length ≤ 2^28 := by
  have low := ga_sum_take_le fl (fun _ => 24) (fun f => 8*(f.1.length+3))
    (fun f _ => by omega) fl.length
  simp [List.map_const'] at low
  rw [ReqVal.cost] at cap
  rw [rep.length_eq]
  omega

abbrev measureBody (fs : Slice eval.request.ReqFactor) (z : RawCursor (Usize × I64)) :=
  measure_exponents_loop.body fs z.1 z.2

theorem measurePairs {fs : RawFactors} {pairs} (size : fs.val.length ≤ 2^28)
    (measure : measure_exponents fs = ok pairs) :
    CountedPushPath (measureBody fs) fs.val.length 16 (alloc.vec.Vec.new _) pairs := by
  refine pushPathOf (by simp; omega) (by decide) measure ?_
  intro u i r body
  dsimp only [measureBody,measure_exponents_loop.body] at body
  split at body
  · obtain ⟨f,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
