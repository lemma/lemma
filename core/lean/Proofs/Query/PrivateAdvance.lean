module
public import Proofs.Query.RoomLedgerCanon
public import Proofs.Query.ComputeReads

/-! The two stages of advance, with the actual worlds before and after each call. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Link.HeapSpec
open Lemma.Link.RoomLedger

namespace Lemma.Link.QueryWorld

structure PrivateCheck where
  canon : eval.query.world.World → eval.heap.Heap → Usize → CanonAnswer → Prop
  image : eval.query.world.World → eval.heap.Heap → Usize → Usize →
    eval.query.world.World × eval.heap.Heap → Prop
  work : eval.query.world.World → eval.heap.Heap → eval.outcome.Place → Prop
  reads : CanonIndices → CanonIndices → Prop
  computed : eval.heap.Heap → eval.query.table.Record → Prop
  heap : eval.heap.Heap → Prop
  stack : List Usize → Prop
  places : Nat → Prop

def ledgerCheck (P : Program) (A : Annotations) (N : Nat) : PrivateCheck where
  canon W h i q := P.queryRoom A N ≤ roomCap → CanonRun P A N W h i q
  image := MaterialRun P A N (Pid P A N)
  work W h p := FundReads P A N (fun cost => ComputeWork cost W h p)
  reads := RecallChain P A N
  computed h r := P.queryRoom A N ≤ roomCap → SmallRecord h r
  heap h := ∃ nodes, WfHeap nodes h ∧ CellsSmall h ∧ h.cells.val.length ≤ Hcells P A N
  places n := n ≤ Pid P A N
  stack st := st.Nodup ∧ st.length ≤ Pid P A N

theorem ledgerHeap {nodes P A N U base h W ps T rs ob Dr}
    (ledger : LedgerInv nodes P A N U base W h ps T rs ob)
    (wf : WfHeap nodes h) (small : CellsSmall h) (fit : StaticFits P A N U Dr base) :
    (ledgerCheck P A N).heap h := ⟨nodes,wf,small,ledger_cells ledger wf fit⟩

def ReadyAt (check : PrivateCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (i : Usize) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  (W = V ∧ h = hv) ∨
    ∃ u, W.canon.val[i.val]? = some none ∧ W.canonicalize h i = ok (.Ok u,V,hv) ∧
      check.canon W h i (.Ok u,V,hv)

abbrev ComputeAnswer := core.result.Result eval.query.table.Record eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap

def ComputedAt (check : PrivateCheck) (i : Usize) (r : ComputeAnswer) (q : CanonAnswer) : Prop :=
  match r.1 with
  | .Err p => q = (.Err p,r.2)
  | .Ok rc => ∃ t, r.2.1.table.set i rc = ok t ∧ check.computed r.2.2 rc ∧
      t.records.val = r.2.1.table.records.val.set i.val rc ∧
      q = (.Ok (),{ r.2.1 with table := t, finished := r.2.1.finished.set i true, asked := r.2.1.asked.set i (alloc.vec.Vec.new _) },r.2.2)

inductive Dispatch (check : PrivateCheck) (V : eval.query.world.World) (hv : eval.heap.Heap)
    (i : Usize) : CanonAnswer → Prop where
  | wait {c : Usize} {p} : V.canon.val[i.val]? = some (some c) → c ≠ i →
      V.finished.val[c.val]? = some false → V.table.place c = ok p →
      Dispatch check V hv i (.Err p,V,hv)
  | inverse {c : Usize} {X hx} : V.canon.val[i.val]? = some (some c) → c ≠ i →
      V.finished.val[c.val]? = some true → V.materialize hv i c = ok (X,hx) →
      check.image V hv i c (X,hx) → Dispatch check V hv i (.Ok (),X,hx)
  | compute {p r q nodes w wid T src old out} : V.canon.val[i.val]? = some (some i) →
      V.table.place i = ok p → V.compute hv p = ok r → check.heap r.2.2 →
      ∀ asked : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[i.val]? = some asked →
      r.2.1.wanted.val.length ≤ asked.val.length → check.places asked.val.length →
      ComputeReadPrefix nodes w wid T V hv p src old out →
      check.work V hv p → check.reads (indices V) (indices r.2.1) → ComputedAt check i r q →
      Dispatch check V hv i q

inductive AdvanceRun (check : PrivateCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (i : Usize) : CanonAnswer → Prop where
  | hit : W.finished.val[i.val]? = some true → AdvanceRun check W h i (.Ok (),W,h)
  | suspend {p V hv} : W.finished.val[i.val]? = some false → W.canon.val[i.val]? = some none →
      W.canonicalize h i = ok (.Err p,V,hv) → check.canon W h i (.Err p,V,hv) →
      AdvanceRun check W h i (.Err p,V,hv)
  | decide {V hv q} : W.finished.val[i.val]? = some false → ReadyAt check W h i V hv →
      check.heap hv → Dispatch check V hv i q → AdvanceRun check W h i q

end Lemma.Link.QueryWorld
