module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.ExecutionTrace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


theorem same_words {xs ys : List Usize} {ns : List Nat}
    (a : List.Forall₂ WordRep xs ns) (b : List.Forall₂ WordRep ys ns) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons h t ih =>
    cases b with
    | cons h' t' =>
      rw [ih t']
      congr 1
      have := h.1.trans h'.1.symm
      scalar_tac

theorem RequiredHost.positions (b : RequiredHost host m live word entry place flag record row stride bound)
    {p : Usize} {Φ : Frame} (valid : WfHeap nodes heap) (rep : FrameRep nodes heap p.val Φ)
    (few : heap.cells.val.length ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, cells.try_positions (plan.typing.Slot.Blanket _ host) heap p state = ok (.Ok dst,next) ∧
        cells.try_positions (Lemma_irPlanTypingSlot _) heap p () = ok (.Ok dst,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ List.Forall₂ WordRep dst.val Φ.positions) ∨
      ∃ reason, cells.try_positions (plan.typing.Slot.Blanket _ host) heap p state = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨n,xs,bill,next,answer⟩ := tracePositions b.records.merge.ids b.records.width valid rep here paid
  have small := FrameRep.lt rep
  have len := s1_frame_bound_le valid.2.1 p.val rep
  have limit : Φ.positions.length ≤ bound := by simp [Frame.positions]; omega
  have le : n ≤ Φ.positions.length := answer.elim (fun h => h.1.le) (fun h => h.2.1)
  have size := b.records.merge.wordSize
  have bytes := b.layout.cells
  refine ⟨xs,bill.layout (Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) bytes),next,?_⟩
  rcases answer with ⟨-,dst,run,h,active,pass⟩ | ⟨-,-,stop⟩
  · have room := b.layout.room
    obtain ⟨⟨r,⟨⟩⟩,call,out,e,rel⟩ := spec_imp_exists (direct_positions valid (by omega) rep)
    have eq : dst = out := alloc.vec.Vec.ext _ _ (same_words h rel)
    dsimp only at e
    subst r out
    exact .inl ⟨dst,run,call,active,pass,h⟩
  · exact .inr stop

end Lemma.Ir.Execution
