module
public import Proofs.Query.ChildTrace

/-! The two child batches have different failure boundaries. The application
loop returns the partially filled vector. The member loop drops its vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Machine

namespace Lemma.Link.QueryWorld

open Lemma.eval.query.world Lemma.eval.query.table

abbrev AppCursor := eval.query.world.World × eval.heap.Heap × Children × Usize
abbrev AppResult := core.result.Result Unit eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap × Children

def appBody (c : eval.context.Ctx) (d : Usize) (s : Reached) (leads : Slice Bool)
    (z : AppCursor) :=
  let t := c.tables
  eval.query.world.World.global_apps_loop.body d s leads c.program c.annotations t.members
    t.measure_tables t.unit_rows t.size_of t.application_of.entries t.application_of.slots
    t.applications t.member_anns t.unit_ranks c.request t.application_of.entries.len
    z.1 z.2.1 z.2.2.1 z.2.2.2

abbrev AppCheck := eval.query.world.World → eval.heap.Heap → Reached → Usize → ChildResult → Prop
abbrev RowCheck := eval.query.world.World → eval.heap.Heap → Reached → Usize → Option Usize → ChildResult → Prop

def AppWork (check : AppCheck) (c : eval.context.Ctx) (d : Usize) (s : Reached) (leads : Slice Bool)
    (z : AppCursor) (endStep : ControlFlow AppCursor AppResult) : Prop :=
  let (W,h,ch,k) := z
  (¬ k < c.tables.application_of.entries.len) ∨
    ∃ e, c.tables.application_of.entries.val[k.val]? = some e ∧
      (e.key.1 ≠ d ∨ applies_lead c d e.key.2.1 leads = ok false ∨
        ∃ res V hv, e.key.1 = d ∧ applies_lead c d e.key.2.1 leads = ok true ∧
          W.app_children h s e.key.2.1 = ok (res,V,hv) ∧
          check W h s e.key.2.1 (res,V,hv) ∧
          match res with
          | .Err p => endStep = .done (.Err p,V,hv,ch)
          | .Ok v => ∃ out j, push_reached ch v.deref = ok out ∧
              endStep = .cont (V,hv,out,j))

inductive AppPrefix : Children → Prop where
  | start : AppPrefix (alloc.vec.Vec.new _)
  | next {v out} {src : Children} : AppPrefix v → push_reached v src.deref = ok out → AppPrefix out

def PartialReads (limit : Nat) (v : Children) : Prop :=
  v.val.length ≤ limit ∧ ∃ ps, List.length ps ≤ 2^55 ∧ ReadsAll ps v.val

abbrev AppHistory (W : eval.query.world.World) (h : eval.heap.Heap) (d : Usize)
    (s : Reached) (leads : Slice Bool) :=
  fun (limit : Nat) => History (appBody W.ctx d s leads) (fun z r =>
    AppPrefix z.2.2.1 ∧ PartialReads limit z.2.2.1 ∧ AppWork AppRun W.ctx d s leads z r)
    (W,h,alloc.vec.Vec.new _,0#usize)

abbrev MemberCursor := eval.query.world.World × eval.heap.Heap × IdSet × Children × Usize
abbrev MemberResult := core.result.Result Children eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap × IdSet

def FirstWork (check : RowCheck) (W : eval.query.world.World) (h : eval.heap.Heap) (i l : Usize) (lead : Bool)
    (mine : IdSet) (q : MemberResult) : Prop :=
  (lead = false ∧ q = (.Ok (alloc.vec.Vec.new _),W,h,mine)) ∨
    (∃ h1, lead = true ∧ W.rows_place h i l = ok (none,h1) ∧
      q = (.Ok (alloc.vec.Vec.new _),W,h1,mine)) ∨
    ∃ p h1 V empty, lead = true ∧ W.rows_place h i l = ok (some p,h1) ∧
      W.insert_id p mine = ok (V,q.2.2.2) ∧ IdSet.new = ok empty ∧
      V.row_children h1 ⟨i,empty⟩ l none = ok (q.1,q.2.1,q.2.2.1) ∧
      check V h1 ⟨i,empty⟩ l none (q.1,q.2.1,q.2.2.1)

def MemberWork (check : RowCheck) (W : eval.query.world.World) (h : eval.heap.Heap) (i k : Usize)
    (site : Bool) (leads : Slice Bool) (mine : IdSet) (q : MemberResult) : Prop :=
  ∃ d l lead first, eval.cells.instance_definition h i = ok d ∧
    member_at W.ctx d k leads = ok (l,lead,first) ∧
    ((first = false ∧ q = (.Ok (alloc.vec.Vec.new _),W,h,mine)) ∨
      first = true ∧ FirstWork check W h i l (site && lead) mine q)

def MemberStep (check : RowCheck) (i : Usize) (site : Bool) (leads : Slice Bool) (count : Usize)
    (z : MemberCursor) (endStep : ControlFlow MemberCursor MemberResult) : Prop :=
  let (W,h,mine,ch,k) := z
  (¬ k < count) ∨ ∃ res V hv ids,
    W.global_rows h i k site leads mine = ok (res,V,hv,ids) ∧
    MemberWork check W h i k site leads mine (res,V,hv,ids) ∧
    match res with
    | .Err p => endStep = .done (.Err p,V,hv,ids)
    | .Ok v => ∃ out j, push_reached ch v.deref = ok out ∧ endStep = .cont (V,hv,ids,out,j)

/-- Successful turns before the member at index k. Both mutable buffers
start at the arguments of the generated loop. -/
inductive RowPrefix (W : eval.query.world.World) (h : eval.heap.Heap) (i : Usize)
    (site : Bool) (leads : Slice Bool) (initial : eval.query.table.IdSet) (count : Usize) :
    eval.query.world.World → eval.heap.Heap → eval.query.table.IdSet →
    alloc.vec.Vec eval.query.world.Reached → Usize → Prop where
  | start : RowPrefix W h i site leads initial count W h initial (alloc.vec.Vec.new _) 0#usize
  | next {V hv prior rows k X hx mine val out j} :
      RowPrefix W h i site leads initial count V hv prior rows k →
      k < count → V.global_rows hv i k site leads prior = ok (.Ok val,X,hx,mine) →
      eval.query.world.push_reached rows val.deref = ok out → k + 1#usize = ok j →
      RowPrefix W h i site leads initial count X hx mine out j

abbrev MemberHistory (W : eval.query.world.World) (h : eval.heap.Heap) (i : Usize)
    (site : Bool) (leads : Slice Bool) (mine : IdSet) (count : Usize) :=
  fun (limit : Nat) => History (fun (V,hv,ids,ch,k) =>
    eval.query.world.World.global_member_rows_loop.body i site leads count V hv ids ch k)
    (fun z r =>
      RowPrefix W h i site leads mine count z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
      SmallReads z.2.2.1 ∧ PartialReads limit z.2.2.2.1 ∧ MemberStep RowRun i site leads count z r)
    (W,h,mine,alloc.vec.Vec.new _,0#usize)

end Lemma.Link.QueryWorld
