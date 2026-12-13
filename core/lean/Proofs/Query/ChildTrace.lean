module
public import Proofs.Query.RoomLedgerWalkRow
public import Proofs.Query.RoomCountS
public import Proofs.Machine.History

/-! Child allocations inside the ledger. A successful force in a row walk
is a ready thunk. It cannot issue a request or read another place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec Lemma.Link.RoomLedger Lemma.Link.QueryTable

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.table Lemma.eval.query.world

abbrev Children := alloc.vec.Vec Reached
abbrev ChildResult := core.result.Result Children eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap

def SmallReads (s : IdSet) : Prop :=
  ∃ ps, List.length ps ≤ 2^55 ∧ ReadsOk ps s

theorem walkCounts {nodes P A N base w wid T rs W h ps Dr} {B : WalkBudget}
    (plan : P.queryRoom A N ≤ roomCap) (hf : UnivFits P A N B.toUniv Dr base)
    (state : WalkState nodes P A N B base w wid T rs W h ps) (wf : WfHeap nodes h) :
    h.cells.val.length ≤ 2^55 ∧ ps.length ≤ 2^55 := by
  exact givenCounts hf state.1 wf plan

/-- Both buffers in the copy followed by the insert, before the move into Reached. -/
def ReadBuild (src : IdSet) (id : Usize) (dst : IdSet) : Prop :=
  ∃ mid added, src.copy = ok mid ∧ mid.insert id = ok (added,dst)

inductive ElementPrefix (W : eval.query.world.World) (h : eval.heap.Heap) (s : Reached)
    (atRow : RowsAt) (r : Record) : Usize → Children → Prop where
  | start : ElementPrefix W h s atRow r 0#usize (alloc.vec.Vec.new _)
  | next {i j out t fs after} :
      ElementPrefix W h s atRow r i out →
      r.elems.items.val[i.val]? = some t →
      W.forced_insts h t = ok (.Ok fs,W,h) →
      fs.val.length ≤ 1 → (∀ x ∈ fs.val, x.2 = none) →
      W.rows_of_element h s atRow fs.deref out = ok (W,h,after) →
      (∃ extra, after.val = out.val ++ extra ∧
        ∀ x ∈ extra, ReadBuild s.reads atRow.lid x.reads) →
      i + 1#usize = ok j → j.val = i.val + 1 → ElementPrefix W h s atRow r j after

abbrev ElementCheck := eval.query.world.World → eval.heap.Heap → Reached → RowsAt → Record →
  Usize → Children → Prop

/-- A returned row place always uses the heap after the successful rows_read. -/
def RowsMade (W : eval.query.world.World) (h : eval.heap.Heap) (i l : Usize)
    (p : eval.outcome.Place) (hv : eval.heap.Heap) :=
  W.rows_place h i l = ok (some p,hv) ∧ ∃ mid,
    W.rows_read h i l p.expr = ok (true,mid) ∧
    Machine.GlobalBytes.DraftCall mid (.FrameRoot i (some l)) p.frame hv

theorem rowsMade {W : eval.query.world.World} {h i l p hv}
    (call : W.rows_place h i l = ok (some p,hv)) (cap : hv.cells.val.length ≤ 2^55) :
    RowsMade W h i l p hv := by
  refine ⟨call,?_⟩
  unfold eval.query.world.World.rows_place at call
  obtain ⟨d,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨opt,-,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none => cases Result.ok_injective call
  | some member =>
    obtain ⟨⟨b,mid⟩,read,call⟩ := (bind_eq_ok ..).mp call
    cases b with
    | false => cases Result.ok_injective call
    | true =>
      obtain ⟨⟨f,x⟩,frame,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨mid,read,Machine.GlobalBytes.rootWrite frame cap⟩

def RowRunWith (record : eval.query.world.World → eval.heap.Heap → Record → Prop) (elements : ElementCheck) (W : eval.query.world.World) (h : eval.heap.Heap) (s : Reached) (l : Usize)
    (k : Option Usize) (q : ChildResult) : Prop :=
  (W.rows_place h s.«instance» l = ok (none,q.2.2) ∧ q.1 = .Ok (alloc.vec.Vec.new _)) ∨
  ∃ lp h1, RowsMade W h s.«instance» l lp h1 ∧
    match q.1 with
    | .Err e => W.recall h1 lp = ok (.Err e,q.2.1,q.2.2)
    | .Ok out => ∃ r V h2 lid base key j,
        W.recall h1 lp = ok (.Ok r,V,h2) ∧ record V h2 r ∧
        V.id lp = ok (lid,q.2.1) ∧ eval.cells.instance_path h2 s.«instance» = ok base ∧
        eval.cells.path_push h2 base (.Label l) = ok (key,q.2.2) ∧
        j.val = r.elems.items.val.length ∧
        elements q.2.1 q.2.2 s ⟨lid,key,k⟩ r j out ∧
        out.val.length ≤ 2^55 ∧ (∀ x ∈ out.val, SmallReads x.reads)

abbrev RowRun := RowRunWith ChildRecord ElementPrefix

def AppRunWith (record : eval.query.world.World → eval.heap.Heap → Record → Prop)
    (room : IdSet → Usize → alloc.vec.Vec Usize → Children → Prop) (W : eval.query.world.World) (h : eval.heap.Heap) (s : Reached) (n : Usize)
    (q : ChildResult) : Prop :=
  ∃ d, eval.cells.instance_definition h s.«instance» = ok d ∧
    ((W.ctx.application d n = ok none ∧ q.1 = .Ok (alloc.vec.Vec.new _)) ∨
    ∃ owner e f h1, W.ctx.application d n = ok (some (owner,e)) ∧
      (eval.cells.make_frame h s.«instance» owner = ok (f,h1) ∧
       Machine.GlobalBytes.DraftCall h (.FrameRoot s.«instance» owner) f h1) ∧
      match q.1 with
      | .Err p => W.recall h1 ⟨f,e⟩ = ok (.Err p,q.2.1,q.2.2)
      | .Ok out => ∃ r V h2 base path js pid,
          W.recall h1 ⟨f,e⟩ = ok (.Ok r,V,h2) ∧ record V h2 r ∧
          eval.cells.instance_path h2 s.«instance» = ok base ∧
          eval.cells.path_push h2 base (.Application n) = ok (path,q.2.2) ∧
          insts_of q.2.2 r.rep = ok js ∧ V.id ⟨f,e⟩ = ok (pid,q.2.1) ∧
          q.2.1.app_children_loop q.2.2 s.reads (alloc.vec.Vec.new _) path js pid 0#usize =
            ok (tup q.2.1 out) ∧ room s.reads pid js out)

abbrev AppRun := AppRunWith ChildRecord (fun _ _ js out =>
  js.val.length ≤ 1 ∧ out.val.length ≤ 1 ∧ ∀ x ∈ out.val, SmallReads x.reads)

end Lemma.Link.QueryWorld
