module
public import Proofs.Query.SupplySpace
public import Proofs.Query.KeyWalk
public import Proofs.Query.RecallChain
public import Proofs.Query.SegmentSpace

/-! The two segment buffers built by path_segments, and the optional
walk inside a class lookup. All trace arguments are physical ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger Lemma.Machine

namespace Lemma.Link.QueryWorld

theorem cells_budget {P : Program} {A N n} (plan : P.queryRoom A N ≤ roomCap)
    (bound : n ≤ Hcells P A N) : n ≤ 2^55 := by
  have cap := (RoomCount.queryRoom_terms P A N).1.trans plan
  unfold bCell roomCap at cap
  omega

abbrev RootWork := eval.query.world.World → eval.heap.Heap → Usize → WalkAnswer → Prop

def RootRun : RootWork := fun W h root q => KeyWalkRun AppRun RowRun MergeRun ListRun W h root false q

def ReachTrace (work : RootWork) (W : eval.query.world.World) (h : eval.heap.Heap)
    (root d : Usize) : Prop :=
  (∃ x, W.reached.get (root,0#usize,0#usize) = ok (some x)) ∨
  (W.reached.get (root,0#usize,0#usize) = ok none ∧
    ∃ target h1 q segs, Machine.GlobalBytes.EmptyInstance h d root target h1 ∧
      W.walk h1 root false = ok q ∧ SegmentSpace h1 root segs ∧ work W h1 root q)

def TableWrite (old new : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize) : Prop :=
  ∃ added, old.insert key value = ok (added,new)

def ClassIndex (t : eval.table.KeyTable) : Prop :=
  t.entries.val.length ≤ 2^61 / 24 ∧ GraphRoom t.entries.val.length 32 ∧
    GraphRoom (max 16 (4 * t.entries.val.length)) 8

theorem classIndex {P : Program} {A N} {t : eval.table.KeyTable} (plan : P.queryRoom A N ≤ roomCap)
    (bound : t.entries.val.length ≤ Sw P A N) : ClassIndex t := by
  have cap := (RoomCount.queryRoom_terms P A N).2.2.2.trans plan
  unfold bClassEdge roomCap at cap
  refine ⟨by omega,graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩
  all_goals unfold VecFits isizeMax; omega

def ReachWrite (W V : eval.query.world.World) (root : Usize) : Prop :=
  V.reached = W.reached ∨ ∃ bit, TableWrite W.reached V.reached (root,0#usize,0#usize) bit

def ClassWrite (V : eval.query.world.World) (root d rows : Usize)
    (r : core.result.Result Bool eval.outcome.Place) : Prop :=
  match r with
  | .Err _ => True
  | .Ok found =>
    let key := (d,rows,if found then 1#usize else 0#usize)
    ∃ t x, TableWrite V.classes t key root ∧ ClassIndex t ∧ t.get key = ok (some x)

def ClassTrace (work : RootWork) (W : eval.query.world.World) (h : eval.heap.Heap)
    (root : Usize) : Prop :=
  ∃ one h1 d rows q siteSegs rowSegs,
    Normalized h root one h1 ∧ W.ctx.site h1 one = ok (some d) ∧ SegmentSpace h1 one siteSegs ∧
    eval.query.astep.key_rows h1 root = ok rows ∧ SegmentSpace h1 root rowSegs ∧
    W.root_reached h1 root d = ok q ∧ ReachTrace work W h1 root d ∧
    FundedReads (indices W) (W.classes,W.reached,q.2.1.renamer.memo,q.2.1.table.records.val) ∧
    ReachWrite W q.2.1 root ∧ q.2.1.classes = W.classes ∧
    ClassIndex W.reached ∧ ClassIndex q.2.1.reached ∧ ClassIndex W.classes ∧ ClassWrite q.2.1 root d rows q.1

end Lemma.Link.QueryWorld
