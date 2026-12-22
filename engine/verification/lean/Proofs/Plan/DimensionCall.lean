module
public import Proofs.Plan.CheckedStorage

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Meas

open SC SC.DiscoveryWriter plan.reports

/-- Direct dimension arithmetic admits arbitrary vectors with room for
the merge. For planner dimensions we additionally prove every allocation
using the program's bound on the number of terms. -/
structure MergeCall {α : Type} (n : Nat) (run : ReadCall α) (x : α) : Prop where
  direct : run directReports () = ok (.Ok x,())
  checked : n ≤ nodeLimit → LocalRead run x

variable {α β : Type} {n : Nat} {x : α} {y : β}
  {first : ReadCall α} {second run : ReadCall β}

theorem merge_checked (call : LocalRead first x) : MergeCall n first x :=
  ⟨call.1,fun _ => call⟩

theorem MergeCall.thenCall (one : MergeCall n first x) (two : MergeCall n second y)
    (success : ∀ {M : Type} (inst : ReportBuffer M) (s next : M),
      first inst s = ok (.Ok x,next) → run inst s = second inst next)
    (failure : ∀ {M : Type} (inst : ReportBuffer M) (s : M) reason next,
      first inst s = ok (.Err reason,next) → run inst s = ok (.Err reason,next)) :
    MergeCall n run y :=
  ⟨(success _ _ _ one.direct).trans two.direct,
    fun h => (one.checked h).thenCall (two.checked h) success failure⟩

abbrev Terms := alloc.vec.Vec (Usize × plan.measures.Wide)

theorem term_checked (out : Terms) (item : Usize × plan.measures.Wide)
    (room : out.val.length < Usize.max) (small : out.val.length < n) :
    ∃ row, MergeCall n (fun inst state => inst.MeasureBufferInst.term state out item) row ∧
      row.val = out.val ++ [item] := by
  obtain ⟨row,push,eq⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.push_spec out item room)
  refine ⟨row,⟨?_,?_⟩,eq⟩
  · change (do let v ← alloc.vec.Vec.push out item; ok (core.result.Result.Ok v,())) = ok (core.result.Result.Ok row,())
    simp only [push,bind_ok]
  · intro hn
    obtain ⟨other,call,same⟩ := Checks.enqueue (nested := false) out item room (by omega)
      (fun inst state => inst.MeasureBufferInst.term state out item)
      InferenceLayout.dimensionTerms InferenceLayout.term (fun _ fits => fits.termSize.trans (by decide))
      (fun _ _ fits => fits.narrowTerm) rfl (by intros; rfl) (fun physical h => physical.dimensionTerms out h)
      (fun physical h => physical.dimensionTerms out h)
    have id : other = row := alloc.vec.Vec.ext _ _ (same.trans eq.symm)
    exact id ▸ call

end Lemma.Link.Meas
