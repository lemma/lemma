module
public import Proofs.Admission.Size
public import Proofs.Admission.Storage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link.Admission

variable {M : Type} {host : eval.storage.Storage M} {start finish : M}
  {p q : ir.program.Program} {a : ir.annotations.Annotations} {sizes : alloc.vec.Vec U64}

local macro "rejected" : tactic => `(tactic|
  simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_ok, ok.injEq] at *)

/-- Successful validation threads the actual host state through all three
checks. There is only one modified field, the expression index. -/
theorem stages
    (accepted : plan.admission.validate host start p a = ok (.Ok (.Ok sizes), finish, q)) :
    ∃ middle indexed e,
      plan.admission.declarations.declarations host start p = ok (.Ok none, middle) ∧
      plan.admission.expressions host middle p.exprs = ok (.Ok (.Ok sizes), indexed, e) ∧
      q = {p with exprs := e} ∧
      plan.admission.evidence.evidence host indexed q a (alloc.vec.Vec.deref sizes) =
        ok (.Ok none, finish) := by
  unfold plan.admission.validate at accepted
  obtain ⟨⟨d,middle⟩,decl,rest⟩ := (HeapSpec.bind_eq_ok ..).mp accepted
  cases d with
  | Err => rejected
  | Ok reason =>
    cases reason with
    | some => rejected
    | none =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
      obtain ⟨⟨r,indexed,e⟩,expr,body⟩ := (HeapSpec.bind_eq_ok ..).mp rest
      cases r with
      | Err => rejected
      | Ok result =>
        cases result with
        | Err => rejected
        | Ok values =>
          simp only [uncurry, bind_ok] at body
          obtain ⟨⟨o,afterScan⟩,ev,last⟩ := (HeapSpec.bind_eq_ok ..).mp body
          cases o with
          | Err => rejected
          | Ok error =>
            cases error with
            | some => rejected
            | none =>
              simp only [uncurry,bind_ok] at last
              cases ok_injective last
              exact ⟨middle,indexed,e,decl,expr,rfl,ev⟩

theorem expressions_preserve_nodes {before after : ir.program.Exprs}
    (checked : plan.admission.expressions host start before = ok (.Ok (.Ok sizes), finish, after)) :
    after.nodes = before.nodes := by
  unfold plan.admission.expressions at checked
  obtain ⟨_,_,reserve⟩ := (HeapSpec.bind_eq_ok ..).mp checked
  obtain ⟨⟨first,_,_⟩,_,remaining⟩ := (HeapSpec.bind_eq_ok ..).mp reserve
  cases first with
  | Err => rejected
  | Ok =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at remaining
    obtain ⟨⟨second,_,_⟩,_,clear⟩ := (HeapSpec.bind_eq_ok ..).mp remaining
    cases second with
    | Err => rejected
    | Ok =>
      simp only [uncurry,bind_ok] at clear
      obtain ⟨_,_,loopCall⟩ := (HeapSpec.bind_eq_ok ..).mp clear
      obtain ⟨⟨_,_,_⟩,_,done⟩ := (HeapSpec.bind_eq_ok ..).mp loopCall
      simp only [uncurry] at done
      cases ok_injective done
      rfl

theorem evidence_prefix (law : KeepsCells host)
    (accepted : plan.admission.evidence.evidence host start p a (alloc.vec.Vec.deref sizes) =
      ok (.Ok none, finish)) :
    ∃ counts, counts.length = a.nodes.val.length ∧ Prefix a.nodes.val counts := by
  unfold plan.admission.evidence.evidence at accepted
  obtain ⟨⟨result,next,initial⟩,reserve,body⟩ := (HeapSpec.bind_eq_ok ..).mp accepted
  cases result with
  | Err => rejected
  | Ok u =>
    cases u
    obtain rfl := reserve_keeps law reserve
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
    obtain ⟨⟨counts,valid⟩,scan,rest⟩ := (HeapSpec.bind_eq_ok ..).mp body
    cases valid with
    | false => rejected
    | true =>
      have spec := annotation_table a.nodes _ (by rfl : (alloc.vec.Vec.new U64).val = [])
      rw [scan, spec_ok] at spec
      exact ⟨counts.val, spec rfl⟩

/-- Both verdicts pass the same item count. A host stop is not a rejection
of the language program. No representation hypothesis is needed here. -/
theorem counted_before_verdict {verdict : core.result.Result Unit (alloc.vec.Vec plan.reports.Report)}
    (call : plan.try_plan host q a start = ok (.Ok verdict, finish)) :
    ∃ n, plan.room.count_items q a = ok (.Ok n) := by
  unfold plan.try_plan at call
  obtain ⟨⟨result,after⟩,index,rest⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases result with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_ok,ok.injEq] at rest
  | Ok table =>
    unfold plan.room.try_index at index
    obtain ⟨count,items,body⟩ := (HeapSpec.bind_eq_ok ..).mp index
    cases count with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_ok,ok.injEq] at body
    | Ok n => exact ⟨n,items⟩

end Lemma.Link.Admission
