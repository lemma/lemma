module
public import Proofs.Query.InspectionEdges
public import Proofs.Query.RustRequiredParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.InspectionMarks

open eval.query.inspection QueryRequired plan.occurrences.Direct.Insts

variable {memo : eval.outcome.Memo} {marks : Slice Bool} {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {c : Ctx} {es : List Entry} {n : Nat} {e : Entry}
    {p : eval.outcome.Place} {node : ir.program.Node} {v : alloc.vec.Vec Usize}

theorem strict_read (wf : WfHeap nodes heap) (exprs : WfExprs nodes)
    (rep : MemoRep c nodes heap memo es) (answer : IsAnswer c es) (get : es[n]? = some e)
    (space : n ≤ marks.val.length) (place : PlaceRep nodes heap p e.place)
    (form : nodes[p.expr.val]? = some node)
    (room : (strictIds node).length ≤ Usize.max)
    (parts : eval.query.machine.try_strict_parts (Lemma_irPlanTypingSlot _) node () =
      ok (.Ok v,())) :
    operands memo marks p.frame (alloc.vec.Vec.deref v) ⦃ next =>
      next.val.length = marks.val.length ∧ ∀ (j : Nat) (a : Entry), es[j]? = some a →
        (next.val[j]? = some true ↔ marks.val[j]? = some true ∨
          ∃ x ∈ e.place.expr.strictParts, a.place = ⟨e.place.frame,x⟩) ⦄ := by
  have work := try_strict_parts_spec node room
  rw [parts,spec_ok] at work
  obtain ⟨w,ok,ids⟩ := work
  simp only [core.result.Result.Ok.injEq] at ok
  subst w
  have args := strictIds_rep place.2 form
  rw [← ids,List.forall₂_map_left_iff] at args
  refine operands_read wf exprs rep answer get space place.1 ?_ (fun _ part => .strict part)
  simpa only [deref_val] using args

end Lemma.Link.InspectionMarks
