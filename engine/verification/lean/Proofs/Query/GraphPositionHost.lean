module
public import Proofs.Query.GraphPositionScan
public import Proofs.Query.GraphPruneHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {header flag word index edge : Usize} {bound : Nat}

/-- A dense row replaces an outgoing row of the same length. Each scratch
write carries the allocation history of the preceding slots. -/
theorem PruneHost.position_slots (h : PruneHost host m live header flag word index edge bound)
    (g : query.graph.KeyGraph) (row : Slice Usize) (small : row.val.length ≤ bound)
    (valid : ∀ e ∈ row.val, e.val < g.edges.val.length) :
    ∀ k : Nat, ∀ v : alloc.vec.Vec Usize, v.val.length + k = row.val.length →
      v.val = List.replicate v.val.length (alloc.vec.Vec.len g.edges) →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.KeyGraph.position_row_loop0 (plan.typing.Slot.Blanket _ host)
        g row state v ⦃ r => WorldEnded m live prior id
          (query.graph.KeyGraph.position_row_loop0 (Lemma_irPlanTypingSlot _) g row () v)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro v len rep state prior here paid
    have eq : v.val.length = row.val.length := by omega
    rw [eq] at rep
    have start : PositionPrefix g row.val v.val 0 := by rw [rep]; exact .start ..
    obtain ⟨⟨dst,flag⟩,call,_⟩ := spec_imp_exists (position_scan valid v start)
    have done : ¬ alloc.vec.Vec.len v < Slice.len row := by simpa using Nat.not_lt_of_ge eq.ge
    unfold query.graph.KeyGraph.position_row_loop0
    conv in (loop _ ((),v)) => rw [loop.eq_1]
    rw [loop.eq_1]
    cases flag <;>
      simp only [query.graph.KeyGraph.position_row_loop0.body,done,↓reduceIte,call,uncurry,
        bind_ok,Bool.false_eq_true,spec_ok] <;>
      exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro v len rep state prior here paid
    have lt : alloc.vec.Vec.len v < Slice.len row := by
      have l : v.val.length < row.val.length := by omega
      simpa using l
    unfold query.graph.KeyGraph.position_row_loop0
    conv in (loop _ ((),v)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.position_row_loop0.body,lt,↓reduceIte]
    obtain ⟨xs,a,t,⟨dst,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write_bounded h.positions h.width here paid (v := v) (alloc.vec.Vec.len g.edges)
        (by omega) h.room h.wordBytes
    case inr =>
      simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    have room := h.room
    obtain ⟨d1,e1,w1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
      (alloc.vec.Vec.len g.edges) (by omega))
    rw [push,ok.injEq] at e1
    subst d1
    simp only [save,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    apply ih dst _ _ h1 p1
    · rw [w1,List.length_append,List.length_singleton]
      omega
    · rw [w1,List.length_append,List.length_singleton,List.replicate_succ']
      exact congrArg (· ++ [alloc.vec.Vec.len g.edges]) rep

end Lemma.Ir.Execution
