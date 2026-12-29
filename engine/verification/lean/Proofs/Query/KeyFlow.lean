module
public import Proofs.Query.DirectOperators
public import Proofs.Query.KeyCollect
public import Proofs.Query.DirectKeyed

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
open Classical Lemma.eval.query.astep
/-- During suspension a batch visits only ready rows. Its temporary set
    starts with the original missing place and its queue excludes that head. -/
structure BatchCalls {M : Type} (buf : SearchBuffer M) (frames : eval.cells.FrameBuffer M)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop) (look : Look)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (budget : Nat) : Prop where
  fields : ∀ (h : eval.heap.Heap) inst count,
    h.cells.val.length + count ≤ heap.cells.val.length + 2 * budget →
    count ≤ budget →
    KeyFieldCalls frames buf.plantypingSlotSelfPlaceInst live denied look.ctx inst
      h.cells.val.length count
  seed : ∀ s h g p π, live s → WfHeap look.ctx.program.exprs.nodes.val h →
    GatheredRep look.ctx.program.exprs.nodes.val h g ARep.empty [] false →
    PlaceRep look.ctx.program.exprs.nodes.val h p π →
    ∃ t, (∃ dst, Gathered.try_read buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst g p s =
        ok (.Ok (),dst,t) ∧ live t ∧ directRead g p = ok dst) ∨
      ∃ reason dst, Gathered.try_read buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst g p s =
        ok (.Err reason,dst,t) ∧ denied t reason
  add : ∀ s h g rs (ps : Slice eval.outcome.Place) πs, live s →
    WfHeap look.ctx.program.exprs.nodes.val h →
    GatheredRep look.ctx.program.exprs.nodes.val h g ARep.empty rs false →
    List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h) ps.val πs →
    rs.length + πs.length ≤ budget + 1 → rs.length + πs.length + 2 ≤ Usize.max →
    ∃ t, (∃ dst, lists.try_read_places buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst g ps s =
        ok (.Ok (),dst,t) ∧ live t ∧ directReadPlaces g ps = ok dst) ∨
      ∃ reason dst, lists.try_read_places buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst g ps s =
        ok (.Err reason,dst,t) ∧ denied t reason
  queue : ∀ s (ps : Slice eval.outcome.Place), live s → ps.val.length ≤ budget + 1 →
    ∀ (v : alloc.vec.Vec eval.outcome.Place) p dst, v.val.length < more.val.length + ps.val.length → v.push p = ok dst →
    ∃ t, (buf.plantypingSlotSelfPlaceInst.store s v p = ok (.Ok (),t,dst) ∧ live t) ∨
      ∃ reason, buf.plantypingSlotSelfPlaceInst.store s v p = ok (.Err reason,t,v) ∧ denied t reason


/-- The scan is parameterised by its caller's history. Only rows of a possible
    list are charged, and the final search starts with the entries just read. -/
structure KeyCalls {M : Type} (buf : SearchBuffer M) (step : SearchStep M)
    (rows : eval.cells.RowBuffer M) (frames : eval.cells.FrameBuffer M)
    (reps : plan.typing.Slot M eval.query.table.Rep)
    (entries : plan.typing.Slot M eval.outcome.Entry)
    (live : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (w : Late.World) (A : Annotations) (look : Look) (heap : eval.heap.Heap)
    (gv : List Place) (R : Place → ARec) (place : eval.outcome.Place) (Φ : Ir.Frame)
    (x l : Expr) (more : alloc.vec.Vec eval.outcome.Place) (cost budget : Nat) : Prop where
  batch : BatchCalls buf frames live denied look heap more budget
  fits : ∀ v ts (id : Usize), ⟨Φ,l⟩ ∈ gv → ¬ Late.MayBePresent w ⟨Φ,l⟩ →
      Late.MayOut w ⟨Φ,l⟩ (.val v) →
    ValueRep look.ctx.program.exprs.nodes.val heap id.val v → v.asList? = some ts →
    ts.length * cost ≤ budget
  bound : ∀ (t : Thunk), (∀ ρ ∈ t.reads, ρ ∈ gv) →
    2 + (elemVals (repOf R) t).length * w.ctx.prog.maxKey ≤ cost
  row : ∀ (vI : Usize) v (ts : List Thunk) (k : Usize) t h n, ⟨Φ,l⟩ ∈ gv → ¬ Late.MayBePresent w ⟨Φ,l⟩ →
      Late.MayOut w ⟨Φ,l⟩ (.val v) →
    ValueRep look.ctx.program.exprs.nodes.val heap vI.val v → v.asList? = some ts →
    ts[k.val]? = some t → Kept look.ctx.program.exprs.nodes.val heap h →
    h.cells.val.length ≤ heap.cells.val.length + k.val * cost → n ≤ k.val * cost →
    ElementCalls rows frames buf.plantypingSlotSelfPlaceInst buf.tableIndexBufferInst reps
      live denied look h w.ctx gv R vI k t n
  blank : ∀ s, live s → ∃ t,
    (∃ g, Gathered.try_new buf.tableIndexBufferInst s = ok (.Ok g,t) ∧ live t ∧
      Lemma.Link.QueryLists.directNew = ok g) ∨
    ∃ reason, Gathered.try_new buf.tableIndexBufferInst s = ok (.Err reason,t) ∧ denied t reason
  top : ∀ s h p π (ps : Slice eval.outcome.Place) πs, live s →
    WfHeap look.ctx.program.exprs.nodes.val h →
    PlaceRep look.ctx.program.exprs.nodes.val h p π →
    List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h) ps.val πs →
    πs.length ≤ budget → πs.length ≤ stepRoom →
    lists.top_reading buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst p ps s ⦃ r =>
      (live r.2 ∧ ∃ res, r.1 = .Ok res ∧ readTop p ps = ok res) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2 reason ⦄
  distinct : ∀ s h (ps : Slice eval.outcome.Place) πs, live s →
    WfHeap look.ctx.program.exprs.nodes.val h →
    List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h) ps.val πs →
    πs.length ≤ budget → πs.length ≤ stepRoom →
    try_distinct buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst ps s ⦃ r =>
      (live r.2 ∧ ∃ ds, r.1 = .Ok ds ∧ directDistinct ps = ok ds ∧
        List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h) ds.val πs.eraseDups) ∨
      ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄
  first : ∀ h n, Kept look.ctx.program.exprs.nodes.val heap h →
    h.cells.val.length ≤ heap.cells.val.length + budget → n ≤ budget →
    FirstCalls buf.WitnessBufferInst entries live denied w look h R n
  search : ∀ s (h : eval.heap.Heap) (ds : alloc.vec.Vec eval.outcome.Entry) (F : List Entry), live s →
    h.cells.val.length ≤ heap.cells.val.length + 6 * budget → ds.val.length ≤ budget →
    (∀ e ∈ F, e.place ∈ gv) →
    ∀ q : SearchAt w A look h gv R place ⟨Φ,x⟩ .Pass ds.val F,
    try_search buf step h look place .Pass (alloc.vec.Vec.deref ds) more s ⦃ r =>
      (live r.2.2.2 ∧ directSearch h look place .Pass (alloc.vec.Vec.deref ds) more =
        ok (r.1,r.2.1,r.2.2.1) ∧ SearchPost q.loop more (r.1,r.2.1,r.2.2.1)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄

end Lemma.Link.QueryLists
