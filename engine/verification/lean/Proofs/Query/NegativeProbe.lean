module
public import Generated.Funs
public import Proofs.Query.InspectionReported
public import Proofs.Query.InspectionReturn
public import Proofs.Query.InspectionBound
public import Proofs.Query.Contract
public import Proofs.Query.RequiredParts

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.Execution.Inspection Lemma.eval plan.occurrences.Direct.Insts

def probe : Expr → Bool
  | .isVeto _ => true
  | .prim op args => negativeProbe op args
  | _ => false

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : outcome.Memo}
    {es : List Entry} {place : outcome.Place} {π : Place} {i : Usize}

theorem probe_spec (rep : PlaceRep ctx.program.exprs.nodes.val heap place π) :
    query.inspection.is_probe ctx place.expr = ok (probe π.expr) := by
  obtain ⟨_,expr⟩ := rep
  generalize π.expr = x at expr ⊢
  obtain ⟨node,cell⟩ : ∃ node, ctx.program.exprs.nodes.val[place.expr.val]? = some node := by
    cases expr <;> exact ⟨_,by assumption⟩
  unfold query.inspection.is_probe
  simp only [HeapSpec.vec_index_ok cell,bind_ok]
  cases expr <;> (simp_all only [Option.some.injEq]; subst node; try rfl)
  rename_i op args es h nodeCell
  cases op <;> try rfl
  by_cases one : alloc.vec.Vec.len args = 1#usize
  · have size : args.val.length = 1 := by simpa using congrArg (·.val) one
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp size
    rw [ids,ha,List.map_singleton] at h
    cases h with
    | cons child tail =>
      cases tail
      have index : args.val[(0#usize).val]? = some a := by rw [ha]; rfl
      obtain ⟨childNode,childCell⟩ : ∃ n, ctx.program.exprs.nodes.val[a.val]? = some n := by
        cases child <;> exact ⟨_,by assumption⟩
      simp only [one, ↓reduceIte,HeapSpec.vec_index_ok index,bind_ok,HeapSpec.vec_index_ok childCell]
      cases child <;> (simp_all only [Option.some.injEq]; subst childNode; rfl)
  · simp only [one, ↓reduceIte]
    have no : negativeProbe .not es = false := by
      by_contra! yes
      obtain ⟨_,x,hx⟩ := negativeProbe_iff.mp (by simpa using yes : negativeProbe .not es = true)
      have length := h.length_eq
      rw [ids,List.length_map,hx,List.length_singleton] at length
      exact one (by scalar_tac)
    change ok false = ok (negativeProbe .not es)
    rw [no]

end Lemma.Link.QueryContract
