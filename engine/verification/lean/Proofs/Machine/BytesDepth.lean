module
public import Proofs.Machine.BytesRepScratch

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

/-- Only the suffix added by grow can allocate. Walks start at a fresh one-entry
stack. A visit can push only when the live top equals its high water. -/
def DepthWork (h : eval.heap.Heap) (d : DepthTable) (id : Usize) (y : DepthTable) :=
  ∃ g, d.grow h.cells.len = ok g ∧
    (d.depths.val.length < h.cells.val.length → GraphRoom g.depths.val.length optUsizeBytes) ∧
    ((∃ n, g.depths.val[id.val]? = some (some n) ∧ y = g) ∨
     (g.depths.val[id.val]? = some none ∧ ∃ st,
      (alloc.vec.Vec.new eval.query.table.Visit).push ⟨id,0#usize⟩ = ok st ∧
      GraphRoom st.val.length pairBytes ∧
      History (QueryTable.depthBody h) (fun s _ =>
        GraphRoom s.2.2.val pairBytes ∧ (s.2.2.val = s.2.1.val.length →
          GraphRoom (s.2.1.val.length + 1) pairBytes)) (g.depths,st,1#usize) y.depths))

theorem depthWork {nodes h d id y o limit b} (wf : WfHeap nodes h)
    (cells : h.cells.val.length ≤ 2^55) (depth : DepthRep nodes h d)
    (out : OutcomeRep nodes h (.Val id) o) (call : d.within h (.Val id) limit = ok (b,y)) :
    DepthWork h d id y := by
  cases out with
  | val value =>
    obtain ⟨⟨n,u⟩,eq,⟨g,grow,path⟩,-⟩ := spec_imp_exists
      (QueryTable.depthTable_depth_spec wf depth (.inl ⟨_,value⟩))
    simp only [DepthTable.within,DepthTable.outcome_depth,eq,bind_ok,Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    refine ⟨g,grow,?_,?_⟩
    · intro lt
      obtain ⟨v,run,val⟩ := spec_imp_exists (QueryTable.grow_spec d h.cells.len)
      cases Result.ok_injective (run.symm.trans grow)
      rw [val]; simp
      exact wideRoomOf (by omega) (by decide)
    rcases path with hit | ⟨miss,st,push,walk⟩
    · exact .inl hit
    refine .inr ⟨miss,st,push,wideRoomOf (by rw [Replay.vec_push_ok_val push]; change 1 ≤ 2^55; decide)
      (by decide),?_⟩
    apply checkedHistory walk
    intro s step inv
    have top := inv.top
    exact ⟨wideRoomOf (by omega) (by decide),fun high => graphRoom
      (by unfold VecFits pairBytes isizeMax; omega) (by decide)⟩

def OutcomeDepthWork (h : eval.heap.Heap) (d : DepthTable) (o : eval.outcome.Outcome)
    (y : DepthTable) :=
  match o with
  | .Val id => DepthWork h d id y
  | .Violation _ => y = d

theorem outcomeDepthWork {nodes h d o v limit b y} (wf : WfHeap nodes h)
    (cells : h.cells.val.length ≤ 2^55) (depth : DepthRep nodes h d)
    (out : OutcomeRep nodes h o v) (call : d.within h o limit = ok (b,y)) :
    OutcomeDepthWork h d o y := by
  cases o with
  | Val => exact depthWork wf cells depth out call
  | Violation =>
    simp only [DepthTable.within,DepthTable.outcome_depth,bind_ok,Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    rfl

end Lemma.Machine.GlobalBytes
