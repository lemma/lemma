module
public import Proofs.Query.RoomCountS
public import Proofs.Machine.BytesWorldElements
public import Proofs.Query.RoomLedgerReadSlots

/-! Storage obligations for intermediate rule buffers. The ledger instantiates
each operation at its own heap. The byte proof supplies the creation and
growth proofs, starting with the sets owned by the preceding rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger
open Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

structure RuleBuffers where
  copy : eval.query.world.World → eval.heap.Heap → Record → Prop
  rep : Rep → Prop
  join : Rep → Rep → Prop
  ids : IdSet → Prop
  vector : Nat → Nat → Prop

structure BufferFunding (C : RuleBuffers) : Prop where
  vec : ∀ {n w}, n ≤ 2^55 → w ≤ 96 → C.vector n w
  key : ∀ {W : eval.query.world.World} {h t d q ps S}, C.ids d → W.key_reads h t d = ok q →
    PlacesOf ps q.2.2.2 S → ps.length ≤ 2^55 → C.ids q.2.2.2
  copy : ∀ {V h r}, ChildRecord V h r → C.copy V h r
  ready : ∀ {nodes h r a v}, h.cells.val.length ≤ 2^55 → RepRep nodes h r a →
    Rep.of_outcome h (.Val v) = ok r → C.rep r
  empty : ∀ {p}, Parts.empty = ok p → C.rep (.Top p)
  join : ∀ {nodes h r s y a b c}, h.cells.val.length ≤ 2^55 →
    RepRep nodes h r a → RepRep nodes h s b → RepRep nodes h y c →
    Rep.join r s = ok y → C.join r s ∧ C.rep y
  insert : ∀ {ps S d i added y}, C.ids d → IdSet.insert d i = ok (added,y) →
    PlacesOf ps y S → ps.length ≤ 2^55 → C.ids y

abbrev RuleBudget (P : Program) (A : Annotations) (N : Nat) (d : IdSet)
    (work : RuleBuffers → Prop) : Prop :=
  P.queryRoom A N ≤ roomCap → ∀ C, BufferFunding C → C.ids d → work C

theorem givenCounts {nodes P A N U Dr heapB w wid T rs W heap ps images}
    (hf : UnivFits P A N U Dr heapB) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    (wf : WfHeap nodes heap) (plan : P.queryRoom A N ≤ roomCap) :
    heap.cells.val.length ≤ 2^55 ∧ ps.length ≤ 2^55 := by
  have led := h.choose_spec.ledger
  exact recordCounts plan (ledger_cells led wf hf.toStaticFits)
    ((length_le_card led.psNodup led.places).trans hf.places)

theorem ledgerBytes {nodes P A N U Dr heapB w wid T rs W heap ps images}
    (hf : UnivFits P A N U Dr heapB) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    (wf : WfHeap nodes heap) (small : CellsSmall heap) (plan : P.queryRoom A N ≤ roomCap) :
    HeapBytes heap := by
  have count := ledger_cells h.choose_spec.ledger wf hf.toStaticFits
  have cost := (RoomCount.queryRoom_terms P A N).1.trans plan
  unfold bCell roomCap at cost
  apply Machine.heapBytes_of_cells wf small
  unfold VecFits keyedIndexBytes isizeMax
  omega

def RuleJoin (C : RuleBuffers) (a b y : Rep) :=
  a.join b = ok y ∧ C.join a b ∧ C.rep y

def TopJoin (C : RuleBuffers) (r y : Rep) :=
  ∃ pp, Parts.empty = ok pp ∧ C.rep (.Top pp) ∧ RuleJoin C r (.Top pp) y

theorem BufferFunding.top {C : RuleBuffers} (fund : BufferFunding C)
    {nodes h r y pp a b} (cells : h.cells.val.length ≤ 2^55)
    (ha : RepRep nodes h r a) (empty : Parts.empty = ok pp)
    (hp : RepRep nodes h (.Top pp) Ir.RecordJoin.topR)
    (call : r.join (.Top pp) = ok y) (hy : RepRep nodes h y b) : TopJoin C r y :=
  ⟨pp,empty,fund.empty empty,call,fund.join cells ha hp hy call⟩

abbrev RuleResult (α : Type) := core.result.Result α eval.outcome.Place
abbrev RuleForceAnswer := RuleResult (Rep × Option eval.outcome.Place) × eval.query.world.World × eval.heap.Heap
abbrev ByAnswer := RuleResult Unit × eval.query.world.World × eval.heap.Heap × Rep × IdSet

def RepRead (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (V : eval.query.world.World) (hv : eval.heap.Heap) (r : Rep) :=
  W.rep h p = ok (.Ok r,V,hv) ∧ ∃ rc, W.recall h p = ok (.Ok rc,V,hv) ∧ rc.rep = r ∧ C.copy V hv rc

inductive ForceWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (t : Usize) : RuleForceAnswer → Prop where
  | ready {v r} : h.cells.val[t.val]? = some (.Ready v) →
      Rep.of_outcome h (.Val v) = ok r → C.rep r → ForceWork C W h t (.Ok (r,none),W,h)
  | hit {e f V hv r} : h.cells.val[t.val]? = some (.Pending e f) →
      RepRead C W h ⟨f,e⟩ V hv r → ForceWork C W h t (.Ok (r,some ⟨f,e⟩),V,hv)
  | miss {e f V hv x} : h.cells.val[t.val]? = some (.Pending e f) →
      W.rep h ⟨f,e⟩ = ok (.Err x,V,hv) → ForceWork C W h t (.Err x,V,hv)

/-- A successful iteration retains the joined rep even when the next
iteration replaces it. Only a pending thunk can insert a read. -/
inductive ByPrefix (C : RuleBuffers) (list : Record) (W : eval.query.world.World)
    (h : eval.heap.Heap) (r : Rep) (d : IdSet) :
    Nat → eval.query.world.World → eval.heap.Heap → Rep → IdSet → Prop where
  | start : C.ids d → ByPrefix C list W h r d 0 W h r d
  | next {k X hx a s t u po V hv b Y z} :
      ByPrefix C list W h r d k X hx a s → list.elems.items.val[k]? = some t →
      X.force_rep hx t = ok (.Ok (u,po),V,hv) → ForceWork C X hx t (.Ok (u,po),V,hv) →
      RuleJoin C a u b →
      (match po with
       | none => (Y,z) = (V,s)
       | some p => ∃ i flag, V.id p = ok (i,Y) ∧ s.insert i = ok (flag,z)) →
      C.ids z → ByPrefix C list W h r d (k+1) Y hv b z

theorem ByPrefix.stored {C list W h r d k X hx a s}
    (trace : ByPrefix C list W h r d k X hx a s) : C.ids s := by
  cases trace <;> assumption

inductive ByWork (C : RuleBuffers) (list : Record) (W : eval.query.world.World)
    (h : eval.heap.Heap) (r : Rep) (d : IdSet) : ByAnswer → Prop where
  | done {V hv y z} : ByPrefix C list W h r d list.elems.items.val.length V hv y z →
      ByWork C list W h r d (.Ok (),V,hv,y,z)
  | miss {k X hx a s t x V hv} : ByPrefix C list W h r d k X hx a s →
      list.elems.items.val[k]? = some t → X.force_rep hx t = ok (.Err x,V,hv) →
      ForceWork C X hx t (.Err x,V,hv) → ByWork C list W h r d (.Err x,V,hv,a,s)

def FromList (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (pick : Bool) (q : ByAnswer) : Prop :=
  ∃ res V hv, W.recall h p = ok (res,V,hv) ∧
    match res with
    | .Err x => q = (.Err x,V,hv,r,d)
    | .Ok rc => C.copy V hv rc ∧
      ∃ active, (if pick then rc.rep.is_top = ok active else active = true) ∧
        if active then ∃ a, (if pick then TopJoin C r a else a = r) ∧
          V.by_elements hv rc a d = ok q ∧ ByWork C rc V hv a d q
        else q = (.Ok (),V,hv,r,d)

def ElementWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (q : ByAnswer) : Prop :=
  ∃ b, eval.query.astep.is_element W.ctx h p = ok b ∧
    if b then ∃ a k t lp, TopJoin C r a ∧ W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Binder k) ∧
      eval.cells.frame_binder h p.frame k = ok (some t) ∧ eval.query.world.pending_place h t = ok lp ∧
      match lp with
      | none => q = (.Ok (),W,h,a,d)
      | some x => FromList C W h x a d false q
    else q = (.Ok (),W,h,r,d)

def PickWork (C : RuleBuffers) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (r : Rep) (d : IdSet) (q : ByAnswer) : Prop :=
  ∃ n l, W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ eval.query.world.picks_from n = ok l ∧
    match l with
    | none => q = (.Ok (),W,h,r,d)
    | some u => FromList C W h {p with expr := u} r d true q

end Lemma.Link.QueryWorld
