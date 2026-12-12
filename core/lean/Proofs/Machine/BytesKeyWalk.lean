module
public import Proofs.Machine.BytesKeySteps

/-! Storage along a key walk, from the freshly pushed root through its
last body. The walk can stop with an empty state vector or a request. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.HeapSpec Lemma.Link.RoomLedger
open Lemma.eval.query.world Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

def StepReady (q : KeyEnd) : Prop :=
  Kept q.2.2.2 ∧ ∀ v, q.1 = .Ok v → Owned v.1

theorem stepStorage {W h segs i states wild lists q} (word : Usize.max = 2^64-1)
    (input : Sources states) (kept : Kept lists)
    (run : StepRun AppRun RowRun MergeRun ListRun W h segs i states wild lists q) :
    StepRun AppStorage RowStorage MergeStorage ListStorage W h segs i states wild lists q ∧
    StepReady q := by
  rcases run with ⟨stop,rfl⟩ | ⟨n,r,slot,call,⟨idx,out,need,new,path,eq⟩,same,finish⟩ |
    ⟨l,j,r,slot,pos,call,path,finish⟩
  · exact ⟨.inl ⟨stop,rfl⟩,kept,fun _ e => by cases e; exact emptyOwned⟩
  · obtain ⟨paid,done⟩ := keyApps word input path (bankNew word new)
    refine ⟨.inr (.inl ⟨n,r,slot,call,⟨idx,out,need,new,paid,eq⟩,same,finish⟩),
      same.symm ▸ kept,?_⟩
    change r = _ at eq
    subst r
    intro v hv
    cases need with
    | some p => rw [hv] at finish; cases finish
    | none =>
      obtain ⟨k,eq⟩ := finish
      cases hv.symm.trans eq
      exact done
  obtain ⟨paid,done⟩ := keyRows word input kept path
  refine ⟨.inr (.inr ⟨l,j,r,slot,pos,call,paid,finish⟩),done.1,?_⟩
  intro v hv
  cases r with
  | Err p => rw [hv] at finish; cases finish
  | Ok out =>
    obtain ⟨k,eq⟩ := finish
    cases hv.symm.trans eq
    exact done.2 out rfl

theorem keyPathStorage {segs wild z q} (word : Usize.max = 2^64-1)
    (run : KeyPath AppRun RowRun MergeRun ListRun segs wild z q)
    (kept : Kept z.2.2.1) (owned : Owned z.2.2.2.1) :
    KeyPath AppStorage RowStorage MergeStorage ListStorage segs wild z q ∧ StepReady q := by
  induction run with
  | @stop z t eq tag =>
    obtain ⟨W,h,lists,st,i⟩ := z
    rcases tag with ⟨stop,last⟩ | ⟨r,V,hv,ids,call,path,last⟩
    · cases last
      exact ⟨.stop eq (.inl ⟨stop,rfl⟩),kept,fun _ e => by cases e; exact owned⟩
    obtain ⟨paid,done⟩ := stepStorage (states := st.deref) word (by
      unfold Sources
      rw [show st.deref.val = st.val by simp [alloc.vec.Vec.deref]]
      exact owned.2) kept path
    cases r with
    | Err p =>
      cases last
      exact ⟨.stop eq (.inr ⟨.Err p,V,hv,ids,call,paid,rfl⟩),done⟩
    | Ok val => cases last
  | @more z u t eq tag _ ih =>
    obtain ⟨W,h,lists,st,i⟩ := z
    rcases tag with ⟨-,bad⟩ | ⟨r,V,hv,ids,call,path,last⟩
    · cases bad
    obtain ⟨paid,done⟩ := stepStorage (states := st.deref) word (by
      unfold Sources
      rw [show st.deref.val = st.val by simp [alloc.vec.Vec.deref]]
      exact owned.2) kept path
    cases r with
    | Err p => cases last
    | Ok val =>
      cases last
      obtain ⟨rest,endStep⟩ := ih done.1 (done.2 val rfl)
      exact ⟨.more eq (.inr ⟨.Ok val,V,hv,ids,call,paid,rfl⟩) rest,endStep⟩

def KeyStorage (W : eval.query.world.World) (h : eval.heap.Heap) (root : Usize) (wild : Bool)
    (q : WalkAnswer) : Prop :=
  KeyWalkRun AppStorage RowStorage MergeStorage ListStorage W h root wild q ∧
    ∀ x, q.1 = .Ok x → Owned x.1 ∧ Kept x.2

theorem keyStorage {W h root wild q} (word : Usize.max = 2^64-1)
    (run : KeyWalkRun AppRun RowRun MergeRun ListRun W h root wild q) : KeyStorage W h root wild q := by
  obtain ⟨segs,rid,h1,initial,st,r,lists,segments,mk,fresh,push,call,path,finish⟩ := run
  have kept := freshReads word fresh
  have owned : Owned st := by
    unfold Owned
    rw [Replay.vec_push_ok_val push]
    exact ⟨wideRoomOf (by simp) (by decide),fun x hx => by
      simp [alloc.vec.Vec.new] at hx
      subst x
      exact kept⟩
  obtain ⟨paid,done⟩ := keyPathStorage word path kept owned
  refine ⟨⟨segs,rid,h1,initial,st,r,lists,segments,mk,fresh,push,call,paid,finish⟩,?_⟩
  intro x hx
  cases r with
  | Err p => rw [hx] at finish; cases finish
  | Ok v =>
    cases hx.symm.trans finish
    exact ⟨done.2 v rfl,done.1⟩

/-- Both kinds of private walk, with the caller's actual context, base heap,
program and limits. Each ledger invocation includes the whole execution,
including unsuccessful visits. No result or successful call is assumed. -/
def KeyCalls (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (base : eval.heap.Heap) (L : Limits) : Prop :=
  let ns := ctx.program.exprs.nodes.val
  ∀ (B : WalkBudget) (Dr : Place → Nat) (W : eval.query.world.World) h ps T rs root R wild,
    UnivFits w.ctx.prog w.ctx.ann L.rows B Dr base → W.ctx = ctx →
    RequestRep h ctx.request w.ctx.req → WfHeap ns h → CellsSmall h →
    WalkState ns w.ctx.prog w.ctx.ann L.rows B base w true T rs W h ps →
    PathRep h root.val R → (wild = true → Segment.position 0 ∉ R) → WalkCover B w wild R →
    W.walk h root wild ⦃ q => KeyStorage W h root wild q ∧
      WalkOutL ns w.ctx.prog w.ctx.ann L.rows B base w true T rs W h ps wild R q ⦄

theorem keyCalls {ctx w base L} (word : Usize.max = 2^64-1)
    (E : Demand.Env w w.ctx.ann L) (wf : WfExprs ctx.program.exprs.nodes.val)
    (hc : WCtx ctx.program.exprs.nodes.val ctx w)
    (plan : w.ctx.prog.queryRoom w.ctx.ann L.rows ≤ roomCap)
    (room : 4 * S w.ctx.prog w.ctx.ann L.rows + 2 ≤ Usize.max) : KeyCalls ctx w base L := by
  intro B Dr W h ps T rs root R wild fit same req hw small state path positive cover
  subst ctx
  refine spec_mono (walk_W E word fit wf hc req hw small state path positive room cover) ?_
  exact fun _ post => ⟨keyStorage word (post.1 plan),post.2⟩

end Lemma.Machine.GlobalBytes
