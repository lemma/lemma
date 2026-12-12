module
public import Proofs.Query.KeyChildren

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Machine

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.world Lemma.eval.query.table

abbrev KeyCursor := eval.query.world.World × eval.heap.Heap × IdSet × Children × Usize
abbrev KeyEnd := core.result.Result (Children × Usize) eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap × IdSet
abbrev WalkAnswer := core.result.Result (Children × IdSet) eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap

def StepRun (app : AppCheck) (row : RowCheck) (merge : MergeCheck) (read : ListCheck)
    (W : eval.query.world.World) (h : eval.heap.Heap) (segs : Slice eval.heap.Seg)
    (i : Usize) (states : Slice Reached) (wild : Bool) (lists : IdSet) (q : KeyEnd) : Prop :=
  let finish := fun r => match r with
    | core.result.Result.Err e => q.1 = .Err e
    | .Ok v => ∃ j, q.1 = .Ok (v,j)
  (((∃ u, segs.val[i.val]? = some (.Position u)) ∨
    (∃ l, segs.val[i.val]? = some (.Label l) ∧ position_after segs i = ok none)) ∧
    q = (.Ok (alloc.vec.Vec.new _,segs.len),W,h,lists)) ∨
  (∃ n r, segs.val[i.val]? = some (.Application n) ∧
    W.app_step h states n = ok (r,q.2.1,q.2.2.1) ∧
    KeyAppRun app merge W h states n (r,q.2.1,q.2.2.1) ∧ q.2.2.2 = lists ∧ finish r) ∨
  (∃ l j r, segs.val[i.val]? = some (.Label l) ∧ position_after segs i = ok (some j) ∧
    W.row_step h states l j wild lists = ok (r,q.2) ∧
    KeyRowRun row merge read W h states l j wild lists (r,q.2) ∧ finish r)

def KeyTurn (app : AppCheck) (row : RowCheck) (merge : MergeCheck) (read : ListCheck)
    (segs : Slice eval.heap.Seg) (wild : Bool) (z : KeyCursor) (step : ControlFlow KeyCursor KeyEnd) : Prop :=
  let (W,h,lists,st,i) := z
  ((¬ i < segs.len ∨ st.val.length = 0) ∧ step = .done (.Ok (st,i),W,h,lists)) ∨
    ∃ r V hv ids, W.walk_step h segs i st.deref wild lists = ok (r,V,hv,ids) ∧
      StepRun app row merge read W h segs i st.deref wild lists (r,V,hv,ids) ∧
      match r with
      | .Err p => step = .done (.Err p,V,hv,ids)
      | .Ok v => step = .cont (V,hv,ids,v.1,v.2)

abbrev KeyPath (app : AppCheck) (row : RowCheck) (merge : MergeCheck) (read : ListCheck)
    (segs : Slice eval.heap.Seg) (wild : Bool) :=
  History (fun (W,h,lists,st,i) =>
    eval.query.world.World.walk_steps_loop.body segs wild W h lists st i)
    (KeyTurn app row merge read segs wild)

def KeyWalkRun (app : AppCheck) (row : RowCheck) (merge : MergeCheck) (read : ListCheck)
    (W : eval.query.world.World) (h : eval.heap.Heap) (root : Usize) (wild : Bool) (q : WalkAnswer) : Prop :=
  ∃ segs rid h1 initial st r lists, eval.cells.path_segments h root = ok segs ∧
    eval.cells.make_instance h W.ctx.program.root 0#usize (alloc.vec.Vec.new _) = ok (rid,h1) ∧
    IdSet.new = ok initial ∧ (alloc.vec.Vec.new Reached).push ⟨rid,initial⟩ = ok st ∧
    W.walk_steps h1 segs.deref st wild initial = ok (r,q.2.1,q.2.2,lists) ∧
    KeyPath app row merge read segs.deref wild (W,h1,initial,st,0#usize) (r,q.2.1,q.2.2,lists) ∧
    match r with
    | .Err p => q.1 = .Err p
    | .Ok v => q.1 = .Ok (v.1,lists)

end Lemma.Link.QueryWorld
