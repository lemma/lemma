module
public import Proofs.Query.ChildBatches

/-! Child calls of ordinary and wildcard key walks. A row can suspend after
its first merge. Keep the updated list and the intermediate index there. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Machine Lemma.Ir

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

theorem plannedHistory {S T : Type} (plan : Prop) (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (work : S → ControlFlow S T → Prop)
    (start : S)
    (step : ∀ s, inv s → body s ⦃ r => (plan → work s r) ∧ match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => (plan → History body work start t) ∧ post t ⦄ := by
  refine spec_mono (history measure inv post body _ start step init) ?_
  rintro t ⟨run,done⟩
  refine ⟨fun h => ?_,done⟩
  clear done init
  induction run with
  | stop eq tag => exact .stop eq (tag h)
  | more eq tag _ ih => exact .more eq (tag h) ih

abbrev MergeCheck := Children → KeyTable → Children → Children → KeyTable → Prop
abbrev ListCheck := eval.query.world.World → eval.heap.Heap → Reached → Usize → IdSet →
  eval.query.world.World → eval.heap.Heap → IdSet → Prop

def MergeRun : MergeCheck := fun cur idx add out last =>
  eval.query.world.World.merge cur idx add = ok (out,last) ∧ out.val.length ≤ 2^55 ∧
  ∃ ps, List.length ps ≤ 2^55 ∧ IndexOk cur.val idx ∧ ReadsAll ps cur.val ∧ ReadsAll ps add.val

def ListRun : ListCheck := fun W h s l lists V hv out =>
  W.list_read h s l lists = ok (V,hv,out) ∧ hv.cells.val.length ≤ 2^55 ∧ SmallReads out

abbrev KeyAppCursor := WTup (eval.heap.Heap × Children × KeyTable × Option eval.outcome.Place × Usize)
abbrev KeyAppEnd := WTup (eval.heap.Heap × Children × Option eval.outcome.Place)

def keyAppBody (states : Slice Reached) (n : Usize) (z : KeyAppCursor) :=
  let (p,a,t,r,k,i,j,pt,v,w,b,c,d,e,f,g,x,y,rn,dt,q,gs,h,ch,idx,need,u) := z
  eval.query.world.World.app_step_loop.body states n p a t r k i j pt v w b c d e f g x y rn dt
    q gs h ch idx need u

def KeyAppWork (app : AppCheck) (merge : MergeCheck) (states : Slice Reached) (n : Usize)
    (z : KeyAppCursor) (step : ControlFlow KeyAppCursor KeyAppEnd) : Prop :=
  ∃ W h ch idx need k, z = tup W (h,ch,idx,need,k) ∧
    ((need.isSome ∨ ¬ k < states.len) ∧ step = .done (tup W (h,ch,need)) ∨
      ∃ s r V hv j, states.val[k.val]? = some s ∧ W.app_children h s n = ok (r,V,hv) ∧
        app W h s n (r,V,hv) ∧ match r with
        | .Err p => step = .cont (tup V (hv,ch,idx,some p,j))
        | .Ok add => ∃ out last, merge ch idx add out last ∧ step = .cont (tup V (hv,out,last,none,j)))

abbrev KeyAppPath (app : AppCheck) (merge : MergeCheck) (W : eval.query.world.World)
    (h : eval.heap.Heap) (states : Slice Reached) (n : Usize) (idx : KeyTable) :=
  History (keyAppBody states n) (KeyAppWork app merge states n)
    (tup W (h,alloc.vec.Vec.new _,idx,none,0#usize))

def KeyAppRun (app : AppCheck) (merge : MergeCheck) (W : eval.query.world.World)
    (h : eval.heap.Heap) (states : Slice Reached) (n : Usize) (q : ChildResult) : Prop :=
  ∃ idx out need, KeyTable.new = ok idx ∧
    KeyAppPath app merge W h states n idx (tup q.2.1 (q.2.2,out,need)) ∧
    q.1 = match need with | some p => .Err p | none => .Ok out

abbrev KeyRowCursor := eval.query.world.World × eval.heap.Heap × IdSet × Children × KeyTable × Usize

def SecondRow (row : RowCheck) (merge : MergeCheck) (s : Reached) (l j : Usize) (wild : Bool)
    (W : eval.query.world.World) (h : eval.heap.Heap) (ids : IdSet) (ch : Children) (idx : KeyTable)
    (step : ControlFlow KeyRowCursor MemberResult) : Prop :=
  (¬ (wild = true ∧ 1 ≤ j.val)) ∧ (∃ k, step = .cont (W,h,ids,ch,idx,k)) ∨
  (wild = true ∧ 1 ≤ j.val) ∧ ∃ r V hv,
    W.row_children h s l (some 0#usize) = ok (r,V,hv) ∧
    row W h s l (some 0#usize) (r,V,hv) ∧ match r with
    | .Err p => step = .done (.Err p,V,hv,ids)
    | .Ok add => ∃ out last k, merge ch idx add out last ∧ step = .cont (V,hv,ids,out,last,k)

def KeyRowWork (row : RowCheck) (merge : MergeCheck) (read : ListCheck) (states : Slice Reached)
    (l j : Usize) (wild : Bool) (z : KeyRowCursor) (step : ControlFlow KeyRowCursor MemberResult) : Prop :=
  let (W,h,lists,ch,idx,k) := z
  (¬ k < states.len) ∧ step = .done (.Ok ch,W,h,lists) ∨
  ∃ s X hx ids r V hv, states.val[k.val]? = some s ∧ read W h s l lists X hx ids ∧
    X.row_children hx s l (some j) = ok (r,V,hv) ∧ row X hx s l (some j) (r,V,hv) ∧
    match r with
    | .Err p => step = .done (.Err p,V,hv,ids)
    | .Ok add => ∃ out last, merge ch idx add out last ∧ SecondRow row merge s l j wild V hv ids out last step

def KeyRowRun (row : RowCheck) (merge : MergeCheck) (read : ListCheck) (W : eval.query.world.World)
    (h : eval.heap.Heap) (states : Slice Reached) (l j : Usize) (wild : Bool) (lists : IdSet)
    (q : MemberResult) : Prop :=
  ∃ idx, KeyTable.new = ok idx ∧
    History (fun (V,hv,ids,ch,t,k) =>
      eval.query.world.World.row_step_loop.body states l j wild V hv ids ch t k)
      (KeyRowWork row merge read states l j wild) (W,h,lists,alloc.vec.Vec.new _,idx,0#usize) q

end Lemma.Link.QueryWorld
