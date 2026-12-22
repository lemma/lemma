module
public import Proofs.ExecutionStrict
public import Proofs.Steps.StepRaise

/-! Every enclosing row contributes one position. The frame parent
has a smaller address, even when two rows bind the same value. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {h : heap.Heap} {nodes : List ir.program.Node} {out : alloc.vec.Vec heap.Enclosing}

theorem StrictHost.rows {state : M} {prior : List Event} {f : Usize} {Φ : Frame}
    {acc : alloc.vec.Vec heap.Enclosing} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (frame : FrameRep nodes h f.val Φ)
    (le : acc.val.length + Φ.bound.length ≤ h.cells.val.length)
    (ordinary : cells.try_enclosing_loop (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      f h acc () = ok (.Ok out,())) (count : Nat) :
    ∃ writes, StrictWrites h.cells.val.length count writes ∧ ∃ next,
      (cells.try_enclosing_loop (plan.typing.Slot.Blanket heap.Enclosing host) f h acc state =
        ok (.Ok out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, cells.try_enclosing_loop (plan.typing.Slot.Blanket heap.Enclosing host) f h acc state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold cells.try_enclosing_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  cases frame with
  | root hc _ _ =>
    simp only [cells.try_enclosing_loop.body,cells.enclosing_parent,given_index_cell h f _ hc,
      bind_ok] at ordinary ⊢
    cases ok_injective ordinary
    exact ⟨[],.operands .empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | @cons _ _ parent _ a I bl ol t n e hc _ _ _ hn _ hp =>
    have lt := valid.2.1 _ _ hc parent.val (by simp [cellParts])
    simp only [Frame.bound,List.length_cons] at le
    have few : acc.val.length < h.cells.val.length := by omega
    obtain ⟨g,mid,⟨dst,save,eq,ready,passed⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write b.enclosing (v := acc) width here paid (S1Encl a)
        (lt_of_lt_of_le few h.cells.property)
    case inr =>
      refine ⟨_,.row (g := g) b.subjects.itemSize few,mid,.inr ⟨reason,?_,stop⟩⟩
      simp only [S1Encl] at save
      simp [cells.try_enclosing_loop.body,cells.enclosing_parent,given_index_cell h f _ hc,
        save,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨v,push,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec acc (S1Encl a)
      (lt_of_lt_of_le few h.cells.property))
    cases ok_injective (eq.symm.trans push)
    simp only [S1Encl] at save eq
    simp only [cells.try_enclosing_loop.body,cells.enclosing_parent,given_index_cell h f _ hc,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,eq,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    obtain ⟨_,cost,next,run⟩ := b.rows (acc := dst) width ready passed valid hp
      (by rw [grown]; simp [Frame.bound]; omega) ordinary count
    refine ⟨_,.append (.row (g := g) b.subjects.itemSize few) cost,next,?_⟩
    rw [← List.append_assoc]
    simpa only [cells.try_enclosing_loop,cells.try_enclosing_loop.body,cells.enclosing_parent,
      given_index_cell h f _ hc,save,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using run
termination_by f.val
decreasing_by assumption

end Lemma.Ir.Execution
