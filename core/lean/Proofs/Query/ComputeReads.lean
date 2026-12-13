module
public import Proofs.Query.SearchLaunch
public import Proofs.Query.ElementsBuffers

/-! The three loops share one growing table. The two kinds of lookup retain
the whole copied record before its rep is moved and the other fields drop. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Link.RoomLedger
open Lemma.eval.query.astep Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev ReadVec := alloc.vec.Vec eval.outcome.Place

inductive RuleStage where
  | given | element | pick | body | key | elements | done

structure RuleCursor where
  world : eval.query.world.World
  heap : eval.heap.Heap
  rep : Rep
  reads : IdSet
  el : eval.query.world.Elems

def SizedRule (P : Program) (A : Annotations) (N : Nat) (z : RuleCursor) : Prop :=
  z.heap.cells.val.length ≤ Hcells P A N ∧
  ∃ nodes ps C S E F, List.length ps ≤ Pid P A N ∧ RepRep nodes z.heap z.rep C ∧
    PlacesOf ps z.reads S ∧ ThunksOf nodes z.heap z.el.elems E ∧ PlacesOf ps z.el.families F

def stopOf {α} : core.result.Result α eval.outcome.Place → Option eval.outcome.Place
  | .Ok _ => none
  | .Err e => some e

abbrev OperatorAnswer := core.result.Result AResult eval.outcome.Place × eval.heap.Heap × DepthTable × ReadVec

structure ReadCosts where
  operator : eval.context.Ctx → eval.heap.Heap → DepthTable → Usize → ReadReps →
    eval.outcome.Place → OperatorAnswer → Prop
  places : Nat → Prop
  table : ReadReps → Prop
  copied : eval.query.world.World → Record → Prop
  result : Rep → Rep → Prop
  ids : IdSet → Prop
  rule : RuleCursor → Prop
  given : GivenCheck
  buffers : RuleBuffers
  pair : ElemCheck

/-- Only a successful helper can pass its buffers to the next helper. -/
inductive RuleCall (C : ReadCosts) (p : eval.outcome.Place) (step : Rep) :
    RuleStage → RuleCursor → RuleStage → RuleCursor → Option eval.outcome.Place → Prop where
  | given {W h r d el b V hv s e f} :
      eval.query.world.World.given_rules W h p step r d el = ok (b,V,hv,s,e,f) →
      C.given W h p step r d el (b,V,hv,s,e,f) →
      RuleCall C p step .given ⟨W,h,r,d,el⟩ .element ⟨V,hv,s,e,f⟩ (stopOf b)
  | element {W h r d el b V hv s e} :
      eval.query.world.World.element_rules W h p r d = ok (b,V,hv,s,e) →
      ElementWork C.buffers W h p r d (b,V,hv,s,e) →
      RuleCall C p step .element ⟨W,h,r,d,el⟩ .pick ⟨V,hv,s,e,el⟩ (stopOf b)
  | pick {W h r d el b V hv s e} :
      eval.query.world.World.pick_rules W h p r d = ok (b,V,hv,s,e) →
      PickWork C.buffers W h p r d (b,V,hv,s,e) →
      RuleCall C p step .pick ⟨W,h,r,d,el⟩ .body ⟨V,hv,s,e,el⟩ (stopOf b)
  | body {W h r d el b V hv s e f} :
      eval.query.world.World.body_rules W h p r d el = ok (b,V,hv,s,e,f) →
      BodyWork C.buffers W h p r d el (b,V,hv,s,e,f) →
      RuleCall C p step .body ⟨W,h,r,d,el⟩ .key ⟨V,hv,s,e,f⟩ (stopOf b)
  | key {W h r d el b V hv e} :
      eval.query.world.World.key_rules W h p d = ok (b,V,hv,e) →
      KeyWork C.buffers W h p d (b,V,hv,e) →
      RuleCall C p step .key ⟨W,h,r,d,el⟩ .elements ⟨V,hv,r,e,el⟩ (stopOf b)
  | elements {W h r d el b V hv f} :
      eval.query.world.World.elements W h p r d el = ok (b,V,hv,f) →
      ElementsWork C.buffers C.pair W h p r d el (b,V,hv,f) →
      RuleCall C p step .elements ⟨W,h,r,d,el⟩ .done ⟨V,hv,r,d,f⟩ (stopOf b)

inductive RulePath (C : ReadCosts) (p : eval.outcome.Place) (step : Rep)
    (first : RuleCursor) : RuleStage → RuleCursor → Option eval.outcome.Place → Prop where
  | start : C.rule first → RulePath C p step first .given first none
  | next {a z b y e} : RulePath C p step first a z none → RuleCall C p step a z b y e →
      C.rule y → RulePath C p step first b y e

theorem RulePath.last {C p step first a z e} (path : RulePath C p step first a z e) :
    C.rule z := by
  cases path <;> assumption

structure ReadFunding (P : Program) (A : Annotations) (N : Nat) (C : ReadCosts) : Prop where
  operator : ∀ {ctx h dt limit rr p r count}, C.table rr →
    QueryAStep.Dispatch ctx h dt limit rr p count (Hcells P A N) → count ≤ Pid P A N →
    abstract_step ctx h dt limit rr p (alloc.vec.Vec.new _) = ok r →
    HeapBytes r.2.1 → C.operator ctx h dt limit rr p r
  plan : P.queryRoom A N ≤ roomCap
  places : ∀ {n}, n ≤ Pid P A N → C.places n
  fresh : ∀ {rr}, ReadReps.new = ok rr → C.table rr
  give : ∀ {rr V h rc p next nodes gs R}, C.table rr → ChildRecord V h rc →
    ReadReps.give rr p rc.rep = ok next → QuerySearch.ReadRepsRep nodes h next gs R →
    gs.length ≤ Pid P A N → C.copied V rc ∧ C.table next
  result : ∀ {nodes h r a copy}, RepRep nodes h r a → h.cells.val.length ≤ Hcells P A N →
    Rep.copy r = ok copy → RepRep nodes h copy a → C.result r copy
  empty : ∀ {s}, IdSet.new = ok s → C.ids s
  insert : ∀ {s id added next ps S}, C.ids s → IdSet.insert s id = ok (added,next) →
    PlacesOf ps next S → ps.length ≤ Pid P A N → C.ids next
  start : ∀ {W h src r d s}, C.result src r → C.ids d → C.ids s → C.rule ⟨W,h,r,d,⟨s,s⟩⟩
  given : ∀ {W h p step r d el q}, C.rule ⟨W,h,r,d,el⟩ → GivenRaw W h p step r d el q →
    C.given W h p step r d el q
  buffers : BufferFunding C.buffers
  reads : ∀ {z}, C.rule z → C.buffers.ids z.reads
  elements : ∀ {W h p r d el q}, C.rule ⟨W,h,r,d,el⟩ →
    ElementsWork C.buffers SizedPair W h p r d el q → ElementsWork C.buffers C.pair W h p r d el q
  families : ∀ {z}, C.rule z → C.ids z.el.families
  next : ∀ {p step a z b y e}, C.rule z → RuleCall C p step a z b y e → SizedRule P A N y → C.rule y

inductive ComputeIds (C : ReadCosts) (W : eval.query.world.World) (v : ReadVec)
    (first : IdSet) : Nat → eval.query.world.World → IdSet → Prop where
  | start : C.ids first → ComputeIds C W v first 0 W first
  | next {k V s p id X added next} :
      ComputeIds C W v first k V s → v.val[k]? = some p → V.id p = ok (id,X) →
      s.insert id = ok (added,next) → C.ids next → ComputeIds C W v first (k+1) X next

theorem ComputeIds.last {C W v first k V s} (path : ComputeIds C W v first k V s) :
    C.ids s := by
  cases path <;> assumption

abbrev FundReads (P : Program) (A : Annotations) (N : Nat) (work : ReadCosts → Prop) :=
  ∀ C, ReadFunding P A N C → work C

def GiveRead (C : ReadCosts) (W : eval.query.world.World) (h : eval.heap.Heap)
    (rr : ReadReps) (p : eval.outcome.Place) (V : eval.query.world.World) (hv : eval.heap.Heap)
    (next : ReadReps) : Prop :=
  ∃ rc : Record, W.rep h p = ok (.Ok rc.rep,V,hv) ∧ W.recall h p = ok (.Ok rc,V,hv) ∧
    C.copied V rc ∧ rr.give p rc.rep = ok next ∧ C.table next

def afterGive (V : eval.query.world.World) : eval.query.world.World :=
  { V with gives := core.num.Usize.saturating_add V.gives 1#usize }

inductive ReplayReads (C : ReadCosts) (W : eval.query.world.World) (h : eval.heap.Heap)
    (asked : ReadVec) (first : ReadReps) :
    Nat → eval.query.world.World → eval.heap.Heap → ReadReps → Prop where
  | start : C.table first → ReplayReads C W h asked first 0 W h first
  | next {i X hx rr p V hv next} :
      ReplayReads C W h asked first i X hx rr → asked.val[i]? = some p →
      GiveRead C X hx rr p V hv next →
      ReplayReads C W h asked first (i+1) (afterGive V) hv next

inductive BatchReads (C : ReadCosts) (id : Usize) (needed : ReadVec)
    (W : eval.query.world.World) (h : eval.heap.Heap) (first : ReadReps) :
    Nat → eval.query.world.World → eval.heap.Heap → ReadReps → ReadVec → Prop where
  | start : C.table first → C.places 0 →
      BatchReads C id needed W h first 0 W h first (alloc.vec.Vec.new _)
  | hit {j X hx rr missing p old pushed V hv next} :
      BatchReads C id needed W h first j X hx rr missing →
      needed.val[j]? = some p → X.asked.val[id.val]? = some old →
      alloc.vec.Vec.push old p = ok pushed → C.places pushed.val.length →
      GiveRead C { X with asked := X.asked.set id pushed } hx rr p V hv next →
      BatchReads C id needed W h first (j+1) (afterGive V) hv next missing
  | miss {j X hx rr missing p old pushed V hv x more} :
      BatchReads C id needed W h first j X hx rr missing →
      needed.val[j]? = some p → X.asked.val[id.val]? = some old →
      alloc.vec.Vec.push old p = ok pushed → C.places pushed.val.length →
      eval.query.world.World.rep { X with asked := X.asked.set id pushed } hx p = ok (.Err x,V,hv) →
      alloc.vec.Vec.push missing x = ok more → C.places more.val.length →
      BatchReads C id needed W h first (j+1) V hv rr more

def afterRun (W : eval.query.world.World) (dt : DepthTable) : eval.query.world.World :=
  { W with runs := core.num.Usize.saturating_add W.runs 1#usize, depths := dt }

def NeedBatch (C : ReadCosts) (id : Usize) (p : eval.outcome.Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (rr : ReadReps)
    (X : eval.query.world.World) (hx : eval.heap.Heap) (next : ReadReps) (miss : ReadVec) : Prop :=
  ∃ q hv dt more head needed,
    abstract_step W.ctx h W.depths W.depth_limit rr p (alloc.vec.Vec.new _) =
      ok (.Err q,hv,dt,more) ∧
    C.operator W.ctx h W.depths W.depth_limit rr p (.Err q,hv,dt,more) ∧ C.places more.val.length ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new _) q = ok head ∧ C.places head.val.length ∧
    alloc.vec.Vec.extend_from_slice eval.outcome.Place.Insts.CoreCloneClone head more.deref = ok needed ∧
    needed.val = q :: more.val ∧ C.places needed.val.length ∧
    BatchReads C id needed (afterRun W dt) hv rr needed.val.length X hx next miss

inductive RunReads (C : ReadCosts) (id : Usize) (p : eval.outcome.Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (first : ReadReps) :
    eval.query.world.World → eval.heap.Heap → ReadReps → Option AResult → Option eval.outcome.Place → Prop where
  | start : C.table first → RunReads C id p W h first W h first none none
  | again {V hv rr X hx next miss} : RunReads C id p W h first V hv rr none none →
      NeedBatch C id p V hv rr X hx next miss → miss.val = [] →
      RunReads C id p W h first X hx next none none
  | wait {V hv rr X hx next miss x tail} : RunReads C id p W h first V hv rr none none →
      NeedBatch C id p V hv rr X hx next miss →
      alloc.slice.Slice.to_vec eval.outcome.Place.Insts.CoreCloneClone (Slice.drop miss.slice 1#usize) = ok tail →
      miss.val = x :: tail.val → C.places tail.val.length →
      RunReads C id p W h first { X with wanted := tail } hx next none (some x)
  | finish {V hv rr hx dt more r} : RunReads C id p W h first V hv rr none none →
      abstract_step V.ctx hv V.depths V.depth_limit rr p (alloc.vec.Vec.new _) =
        ok (.Ok r,hx,dt,more) →
      C.operator V.ctx hv V.depths V.depth_limit rr p (.Ok r,hx,dt,more) → more.val = [] → C.places more.val.length →
      RunReads C id p W h first (afterRun V dt) hx rr (some r) none

abbrev StepAnswer := core.result.Result AResult eval.outcome.Place × eval.query.world.World × eval.heap.Heap

def StepReads (C : ReadCosts) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (answer : StepAnswer) : Prop :=
  ∃ id V first old asked X hx rr last out need,
    W.id p = ok (id,V) ∧ ReadReps.new = ok first ∧ V.asked.val[id.val]? = some old ∧
    alloc.slice.Slice.to_vec eval.outcome.Place.Insts.CoreCloneClone old.deref = ok asked ∧
    asked.val = old.val ∧ C.places asked.val.length ∧
    ReplayReads C V h asked first asked.val.length X hx rr ∧
    RunReads C id p X hx rr answer.2.1 answer.2.2 last out need ∧
    match answer.1 with
    | .Ok r => out = some r ∧ need = none
    | .Err x => need = some x

/-- The terminal family insertion only runs for Top without supplied rows.
A suspended computation stops before either test. -/
def RuleEnd (C : ReadCosts) (p : eval.outcome.Place) (stage : RuleStage) (z : RuleCursor)
    (e : Option eval.outcome.Place) : Prop :=
  e.isSome ∨ (stage = .done ∧ ∃ top, z.rep.is_top = ok top ∧
    (top = true → ∃ rows hv, z.world.rows_given z.heap p = ok (rows,hv) ∧
      RowsStores z.world z.heap p (rows,hv) ∧ hv.cells.val.length ≤ 2^55 ∧
      (rows = false → ∃ i V added dest, z.world.id p = ok (i,V) ∧
        z.el.families.insert i = ok (added,dest) ∧ C.ids dest)))

theorem RuleEnd.ended {C p stage z e} (h : RuleEnd C p stage z e) :
    e.isSome ∨ stage = .done := h.imp_right And.left

/-- The shared compute prefix starts at the actual step. Every successful
step passes its copy and the new read set through the helpers until a
specific miss or the end of the chain, even if the record is never written. -/
def ComputeWork (C : ReadCosts) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) : Prop :=
  ∃ a : StepAnswer, W.astep h p = ok a ∧ StepReads C W h p a ∧
    match a.1 with
    | .Err _ => True
    | .Ok r => ∃ copy init X ids, C.places r.reads.val.length ∧
        r.rep.copy = ok copy ∧ C.result r.rep copy ∧ IdSet.new = ok init ∧ C.ids init ∧
        a.2.1.compute_loop r.reads init 0#usize = ok (worldFields X ids) ∧
        ComputeIds C a.2.1 r.reads init r.reads.val.length X ids ∧
        ∃ stage z e, RulePath C p r.rep ⟨X,a.2.2,copy,ids,⟨init,init⟩⟩ stage z e ∧
          RuleEnd C p stage z e

end Lemma.Link.QueryWorld
