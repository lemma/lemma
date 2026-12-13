module
public import Proofs.Query.KeyWalk
public import Proofs.Query.RustWorldRulesGivenAll
public import Proofs.Query.GivenTypeSpace

/-! A unit result has a shorter lifetime than the accumulating read set.
Keep both, including the preceding successful units when a walk suspends. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Link.HeapSpec
open Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev RawWorld := eval.query.world.World
abbrev RawElems := eval.query.world.Elems
abbrev UnitAnswer := core.result.Result IdSet eval.outcome.Place × RawWorld × eval.heap.Heap
abbrev UnitBatch := core.result.Result Unit eval.outcome.Place × RawWorld × eval.heap.Heap × IdSet
abbrev UnitCursor := RawWorld × eval.heap.Heap × IdSet × Usize
abbrev NamedSlice := Slice (Usize × Usize × Usize)

inductive SizePrefix (check : IdSet → Prop) (states : Children) (expr : Usize)
    (first : RawWorld) (heap : eval.heap.Heap) (initial : IdSet) :
    Nat → RawWorld → eval.heap.Heap → IdSet → Prop where
  | start : check initial → SizePrefix check states expr first heap initial 0 first heap initial
  | next {i W h ids x frame hv added mid sid V changed out} :
      SizePrefix check states expr first heap initial i W h ids → states.val[i]? = some x →
      eval.cells.make_frame h x.«instance» none = ok (frame,hv) →
      Machine.GlobalBytes.DraftCall h (.FrameRoot x.«instance» none) frame hv →
      ids.insert_all x.reads = ok (added,mid) → check mid →
      W.id ⟨frame,expr⟩ = ok (sid,V) → mid.insert sid = ok (changed,out) → check out →
      SizePrefix check states expr first heap initial (i+1) V hv out

abbrev UnitCheck := RawWorld → eval.heap.Heap → Usize → Usize → Usize → UnitAnswer → Prop

def UnitRun (walk : RawWorld → eval.heap.Heap → Usize → Bool → WalkAnswer → Prop)
    (check : IdSet → Prop) : UnitCheck := fun W h key m u q =>
  ∃ r V hv segs, W.walk h key true = ok (r,V,hv) ∧ SegmentSpace h key segs ∧
    walk W h key true (r,V,hv) ∧
    match r with
    | .Err e => q = (.Err e,V,hv)
    | .Ok (states,initial) => ∃ expr out, V.ctx.size_of_expr m u = ok expr ∧
        V.unit_reads_of_loop hv states initial expr 0#usize = ok (tup q.2.1 (q.2.2,out)) ∧
        SizePrefix check states expr V hv initial states.val.length q.2.1 q.2.2 out ∧
        q.1 = .Ok out ∧ check out

def UnitTurn (unit : UnitCheck) (check : IdSet → Prop) (fs : NamedSlice) (z : UnitCursor)
    (step : ControlFlow UnitCursor UnitBatch) : Prop :=
  let (W,h,reads,k) := z
  (k.val = fs.val.length ∧ step = .done (.Ok (),W,h,reads)) ∨
    ∃ key m u r V hv, fs.val[k.val]? = some (key,m,u) ∧
      W.unit_reads_of h key m u = ok (r,V,hv) ∧ unit W h key m u (r,V,hv) ∧
      match r with
      | .Err e => step = .done (.Err e,V,hv,reads)
      | .Ok out => ∃ b next j, reads.insert_all out = ok (b,next) ∧ check next ∧
          j.val = k.val + 1 ∧ step = .cont (V,hv,next,j)

abbrev UnitHistory (unit : UnitCheck) (check : IdSet → Prop) (fs : NamedSlice) :=
  Machine.History (fun (W,h,d,k) => eval.query.world.World.unit_reads_all_loop.body fs W h d k)
    (UnitTurn unit check fs)

abbrev RawUnit := UnitRun (KeyWalkRun AppRun RowRun MergeRun ListRun) SmallReads

abbrev GivenAnswer := core.result.Result Bool eval.outcome.Place × RawWorld × eval.heap.Heap × Rep × IdSet × RawElems
abbrev GivenCheck := RawWorld → eval.heap.Heap → eval.outcome.Place → Rep → Rep → IdSet → RawElems →
  GivenAnswer → Prop
abbrev SupCheck := RawWorld → eval.heap.Heap → eval.outcome.Place → Rep → RawElems → SupResult → Prop
abbrev ReadAnswer := core.result.Result Unit eval.outcome.Place × RawWorld × eval.heap.Heap × IdSet × RawElems
abbrev FallbackAnswer := core.result.Result Unit eval.outcome.Place × RawWorld × eval.heap.Heap × RawElems
abbrev CopyCheck := RawWorld → eval.heap.Heap → Record → Prop

def RequestTrace (unit : UnitCheck) (check : IdSet → Prop) (W : RawWorld) (h : eval.heap.Heap)
    (a : eval.query.world.GivenAt) (ty : ir.syntax.Ty) (rv : Usize) (d : IdSet) (q : UnitBatch) : Prop :=
  ∃ b fs, eval.given.shape_of_member W.ctx h a.frame a.l ty rv = ok b ∧
    eval.copies.copy_ty ty = ok ty ∧
    Machine.GlobalBytes.ShapeMember W.ctx h a.frame a.l ty rv b ∧
    (if b then eval.query.world.named W.ctx rv = ok fs ∧ NamedWork W.ctx rv fs
     else fs = alloc.vec.Vec.new _) ∧ Machine.GraphRoom fs.val.length 24 ∧
    W.unit_reads_all h fs.deref d = ok q ∧ UnitHistory unit check fs.deref (W,h,d,0#usize) q

def FallbackTrace (copy : CopyCheck) (W : RawWorld) (h : eval.heap.Heap) (frame : Usize)
    (fb : Option Usize) (el : RawElems) (q : FallbackAnswer) : Prop :=
  match fb with
  | none => q = (.Ok (),W,h,el)
  | some e => ∃ r, W.recall h ⟨frame,e⟩ = ok (r,q.2.1,q.2.2.1) ∧
      match r with
      | .Err x => q.1 = .Err x ∧ q.2.2.2 = el
      | .Ok recd => copy q.2.1 q.2.2.1 recd ∧ ∃ empty, recd.rep.is_empty = ok empty ∧
          (if empty then q.2.2.2 = el else el.add recd = ok q.2.2.2)

def ReadTrace (unit : UnitCheck) (check : IdSet → Prop) (copy : CopyCheck)
    (W : RawWorld) (h : eval.heap.Heap) (a : eval.query.world.GivenAt) (ty : ir.syntax.Ty)
    (sup : Option Usize) (d : IdSet) (el : RawElems) (q : ReadAnswer) : Prop :=
  match sup with
  | some rv => q.2.2.2.2 = el ∧ ∃ r, W.request_reads h a ty rv d = ok r ∧
      RequestTrace unit check W h a ty rv d r ∧ r = (q.1,q.2.1,q.2.2.1,q.2.2.2.1)
  | none => q.2.2.2.1 = d ∧ ∃ r, W.fallback_elements h a.frame a.fb el = ok r ∧
      FallbackTrace copy W h a.frame a.fb el r ∧ r = (q.1,q.2.1,q.2.2.1,q.2.2.2.2)

def ListCopy (h : eval.heap.Heap) (step : Rep) (el : RawElems)
    (q : eval.heap.Heap × RawElems) : Prop :=
  ∃ ls, eval.query.world.lists_of step = ok ls ∧
    Machine.GraphRoom ls.val.length 8 ∧
    eval.query.world.add_list_elements_loop h el ls 0#usize = ok q ∧
    Machine.GlobalBytes.AddedLists h el ls q

theorem listCopy {nodes h step A el q}
    (rep : RepRep nodes h step A) (cells : h.cells.val.length ≤ 2^55)
    (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (bytes : HeapBytes q.1)
    (call : eval.query.world.add_list_elements h step el = ok q) :
    ListCopy h step el q := by
  obtain ⟨ls,copy,rel⟩ := spec_imp_exists (QueryLists.lists_of_spec rep)
  unfold eval.query.world.add_list_elements at call
  rw [world_lists_of_eq,copy,bind_ok] at call
  refine ⟨ls,copy,Machine.graphRoom ?_ (by decide),call,(Machine.GlobalBytes.addedLists call).paid wf word bytes⟩
  have count := listsOf_length_le rep
  rw [listsOf_eq_repLists] at count
  rw [rel.length_eq]
  unfold VecFits isizeMax
  omega

def RowsCopy (h : eval.heap.Heap) (step : Rep) (el : RawElems)
    (q : eval.heap.Heap × RawElems) : Prop :=
  q = (h,el) ∨ ListCopy h step el q

theorem rowsCopy {nodes ctx h sup ty step A el q}
    (rep : RepRep nodes h step A) (cells : h.cells.val.length ≤ 2^55)
    (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (bytes : HeapBytes q.1)
    (call : eval.query.world.given_rows ctx h sup ty step el = ok q) :
    RowsCopy h step el q := by
  unfold eval.query.world.given_rows at call
  obtain ⟨rows,_,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨d,_,call⟩ := (bind_eq_ok ..).mp call
    dsimp only at call
    split at call
    · exact .inr (listCopy rep cells word wf bytes call)
    · exact .inl (Result.ok_injective call).symm
  · exact .inl (Result.ok_injective call).symm

def GivenRun (unit : UnitCheck) (check : IdSet → Prop) (copy : CopyCheck) (supply : SupCheck)
    (elements : RawElems → Prop) : GivenCheck := fun W h p step rep d el q =>
  ((∀ l fb, W.ctx.program.exprs.nodes.val[p.expr.val]? ≠ some (.Given l fb)) ∧
      q = (.Ok false,W,h,rep,d,el)) ∨
  ∃ l fb i, W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given l fb) ∧
    eval.cells.frame_instance h p.frame = ok i ∧
    ((∃ t, eval.cells.instance_argument h i l = ok (some t) ∧ q = (.Ok false,W,h,rep,d,el)) ∨
      (eval.cells.instance_argument h i l = ok none ∧
      ∃ defn m b h1 h2 el1 glob h3 path key h4 sup h5 el2 status,
        eval.cells.instance_definition h i = ok defn ∧ W.ctx.member defn l = ok (some m) ∧
        W.unsettled_given h p.frame defn l = ok (b,W,h1) ∧ ProbeTrace W h p.frame l m.ty (b,W,h1) ∧
        TypeSpace m.ty ∧
        (b = true → ∃ u ty, eval.query.astep.unbound_given W.ctx h1 p = ok (some (u,ty)) ∧ TypeSpace ty) ∧
        h1.cells.val.length ≤ 2^55 ∧
        (if b then W.supplied_rules h1 p rep el = ok (W,h2,q.2.2.2.1,el1) ∧
            supply W h1 p rep el (W,h2,q.2.2.2.1,el1)
          else (h2,q.2.2.2.1,el1) = (h1,rep,el)) ∧
        SupplySpace W h2 p.frame l (glob,W,h3) ∧ eval.cells.instance_path h3 i = ok path ∧
        Machine.GlobalBytes.PathWrite h3 path (.Label l) key h4 ∧ W.ctx.request.lookup key = ok sup ∧
        eval.query.world.given_rows W.ctx h4 sup m.ty step el1 = ok (h5,el2) ∧
        RowsCopy h4 step el1 (h5,el2) ∧ el2.families = el1.families ∧ elements el2 ∧
        W.given_reads h5 ⟨p.frame,l,fb⟩ m.ty sup d el2 =
          ok (status,q.2.1,q.2.2.1,q.2.2.2.2) ∧
        ReadTrace unit check copy W h5 ⟨p.frame,l,fb⟩ m.ty sup d el2
          (status,q.2.1,q.2.2.1,q.2.2.2.2) ∧
        q.1 = (match status with | .Ok _ => .Ok glob | .Err x => .Err x)))

def SizedElems (el : RawElems) : Prop :=
  ∃ nodes h E, ThunksOf nodes h el.elems E ∧ h.cells.val.length ≤ 2^55

abbrev GivenRaw := GivenRun RawUnit SmallReads ChildRecord
  (fun W h p r el q => SupTrace W h p r el q ∧ q.2.1.cells.val.length ≤ 2^55 ∧ HeapBytes q.2.1) SizedElems

/-- The row test borrows the member and request. Its only growing store
is the heap of the member key. -/
def RowsPathWith (push : eval.heap.Heap → Usize → eval.heap.Seg → Usize → eval.heap.Heap → Prop)
    (W : RawWorld) (h : eval.heap.Heap) (p : eval.outcome.Place) (q : Bool × eval.heap.Heap) : Prop :=
  q = (false,h) ∨ ∃ l fb i d m row path key supplied,
    W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given l fb) ∧
    eval.cells.frame_instance h p.frame = ok i ∧ eval.cells.instance_argument h i l = ok none ∧
    eval.cells.instance_definition h i = ok d ∧ W.ctx.member d l = ok (some m) ∧
    eval.context.Ctx.row_definition m.ty = ok (some row) ∧ eval.cells.instance_path h i = ok path ∧
    push h path (.Label l) key q.2 ∧ W.ctx.request.lookup key = ok supplied ∧
    q.2.cells.val.length ≤ h.cells.val.length + 1

abbrev RowsPath := RowsPathWith (fun h path seg key hv =>
  eval.cells.path_push h path seg = ok (key,hv))

abbrev RowsStores := RowsPathWith Machine.GlobalBytes.PathWrite

theorem rowsStores {W h p q} (trace : RowsPath W h p q) (cap : q.2.cells.val.length ≤ 2^55) :
    RowsStores W h p q := by
  refine trace.imp_right ?_
  rintro ⟨l,fb,i,d,m,row,path,key,supplied,node,frame,arg,defn,member,check,ip,push,rest⟩
  exact ⟨l,fb,i,d,m,row,path,key,supplied,node,frame,arg,defn,member,check,ip,
    Machine.GlobalBytes.pathStore push cap,rest⟩

end Lemma.Link.QueryWorld
