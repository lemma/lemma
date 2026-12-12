module
public import Proofs.Query.RoomLedgerWalkGlobTour
public import Proofs.Query.RustWorldGlobalOf
public import Proofs.Query.PrivateEnsure

/-! A retry starts at the world returned by ensure. The memo write and
the returned globals are different allocations with one representation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Room Lemma.Link

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.world Lemma.eval.query.graph Lemma.eval.query.table

abbrev AttemptResult := core.result.Result Globals eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap

def GlobalCopy (h : eval.heap.Heap) (src dst : Globals) : Prop :=
  src.copy = ok dst ∧ ∃ ids es, GlobalsRep h src ids es ∧ GlobalsRep h dst ids es

def MemoWrite (d l : Usize) (W : eval.query.world.World) (h : eval.heap.Heap)
    (g : Globals) (r : AttemptResult) : Prop :=
  ∃ added t copy sets, W.globals.insert (d,l,0#usize) W.global_sets.len = ok (added,t) ∧
    GlobalCopy h g copy ∧ W.global_sets.push copy = ok sets ∧
    r = (.Ok g,{W with globals := t,global_sets := sets},h)

def WantRun (np : Nat) (W : eval.query.world.World) (gw : GlobalWalk) (out g : Globals) : Prop :=
  ∃ mid flags wanted ps, W.global_reads_of_loop0 out gw.own (alloc.vec.Vec.new Bool) 0#usize =
      ok (wdone W mid flags) ∧
    eval.query.world.World.global_reads_of_loop1 gw.steps flags true = ok wanted ∧
    eval.query.world.World.global_reads_of_loop2 mid gw.steps wanted 0#usize = ok g ∧
    flags.val.length = gw.own.val.length ∧ wanted.val.length = flags.val.length ∧
    mid.edges = out.edges ∧ g.edges = mid.edges ∧ ReadsOk ps mid.places ∧ ps.length ≤ np

def WalkRun (ni ng np : Nat) (W : eval.query.world.World) (h : eval.heap.Heap)
    (d l : Usize) (units : TourUnits) (leads : Slice Bool) (initial : IdSet) (r : AttemptResult) : Prop :=
  ∃ root h1 first v added index start empty result,
    eval.cells.make_instance h W.ctx.program.root 0#usize (alloc.vec.Vec.new _) = ok (root,h1) ∧
    eval.table.KeyTable.new = ok first ∧ (alloc.vec.Vec.new Usize).push root = ok v ∧
    first.insert (root,0#usize,0#usize) 0#usize = ok (added,index) ∧
    start = (⟨v,index,alloc.vec.Vec.new _,alloc.vec.Vec.new _,first⟩ : GlobalWalk) ∧
    empty = (⟨initial,alloc.vec.Vec.new _⟩ : Globals) ∧
    W.global_walk h1 units leads start empty = ok result ∧
    TourTrace ni ng np units leads (W,h1,start,empty,0#usize) result ∧
    CanonChanges (indices W) (indices result.2.1) ∧ MemoKeep W result.2.1 ∧
    match result.1 with
    | .Err q => r = (.Err q,result.2.1,result.2.2.1)
    | .Ok _ => ∃ g, WantRun np result.2.1 result.2.2.2.1 result.2.2.2.2 g ∧
          MemoWrite d l result.2.1 result.2.2.1 g r

def AttemptRun (ni ng np : Nat) (W : eval.query.world.World) (h : eval.heap.Heap)
    (d l : Usize) (r : AttemptResult) : Prop :=
  (∃ k src dst, W.globals.get (d,l,0#usize) = ok (some k) ∧ W.global_sets.val[k.val]? = some src ∧
    GlobalCopy h src dst ∧ r = (.Ok dst,W,h)) ∨
  (W.globals.get (d,l,0#usize) = ok none ∧
    ∃ units edges leads initial, nameable_units W.ctx d l = ok units ∧ site_edges W.ctx = ok edges ∧
      leads_to_units edges.deref units.deref = ok leads ∧ leads.val.length = edges.val.length ∧
      IdSet.new = ok initial ∧
      ((units.val = [] ∧ MemoWrite d l W h ⟨initial,alloc.vec.Vec.new _⟩ r) ∨
       (units.val ≠ [] ∧ WalkRun ni ng np W h d l units.deref leads.deref initial r)))

/-- The input of the next attempt is fixed by the ensure equation. -/
inductive CheckedAttempts (charge : EnsureCheck)
    (check : eval.query.world.World → eval.heap.Heap → AttemptResult → Prop) (d l : Usize) (W : eval.query.world.World) (h : eval.heap.Heap) :
    eval.query.world.World → eval.heap.Heap → Option Globals → Prop where
  | start : CheckedAttempts charge check d l W h W h none
  | retry {V hv q X hx i Y hy} : CheckedAttempts charge check d l W h V hv none → V.ctx = W.ctx →
      V.global_reads_of hv d l = ok (.Err q,X,hx) → check V hv (.Err q,X,hx) →
      X.ensure hx q = ok (i,Y,hy) → MemoKeep X Y → charge X hx q i Y hy → CheckedAttempts charge check d l W h Y hy none
  | finish {V hv g X hx} : CheckedAttempts charge check d l W h V hv none → V.ctx = W.ctx →
      V.global_reads_of hv d l = ok (.Ok g,X,hx) → check V hv (.Ok g,X,hx) →
      CheckedAttempts charge check d l W h X hx (some g)

def MemoState (w : Lemma.Ir.World) (W : eval.query.world.World) (h : eval.heap.Heap) : Prop :=
  ∃ ps T, GlobalsMemo h W w ps T

abbrev Attempts (w : Lemma.Ir.World) (ni ng np : Nat) (d l : Usize) :=
  CheckedAttempts Recorded (fun V hv r => AttemptRun ni ng np V hv d l r ∧
    MemoState w V hv ∧ MemoState w r.2.1 r.2.2) d l

def GlobalProduction (w : Lemma.Ir.World) (W : eval.query.world.World) (h : eval.heap.Heap)
    (d l : Usize) (r : Globals × eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ A N D m ids es, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
    w.ctx.prog.queryRoom A N ≤ roomCap ∧
    Attempts w (Ins w.ctx.prog A N) (Gst w.ctx.prog A N) (Pid w.ctx.prog A N)
      d l W h r.2.1 r.2.2 (some r.1) ∧
    GlobalsRep r.2.2 r.1 ids es ∧ es.length ≤ Sw w.ctx.prog A N ∧ ids.length ≤ Dc w.ctx.prog A N

end Lemma.Link.QueryWorld
