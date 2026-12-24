module
public import Proofs.Admission.DeclarationCounts
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

open ControlFlow plan.admission.declarations

open plan.admission
variable {M : Type} {host : eval.storage.Storage M} {s t : M} {p : ir.program.Program}

structure DeclarationChecks (host : eval.storage.Storage M) (s t : M) (p : ir.program.Program) : Prop where
  root : p.root.val < nameLimit
  definitions : p.definitions.val.length < nameLimit
  measures : p.measures.val.length < nameLimit
  nodes : p.exprs.nodes.val.length < nameLimit
  tables : (p.definitions.val.map fun d => d.tables.val.length).sum < nameLimit
  rows : (p.definitions.val.map rowCount).sum < nameLimit
  fields : ∀ d ∈ p.definitions.val, DefinitionFields d
  factors : ∀ m ∈ p.measures.val, plan.admission.declarations.factors m = ok true
  sizes : p.exprs.nodes.val.length + (p.definitions.val.map rowCount).sum < nameLimit ∨
    ∃ k u, distinct_units host s p = ok (.Ok k,u) ∧ p.exprs.nodes.val.length + k.val < nameLimit
  dims : ∃ u, dimensions host u p = ok (.Ok true,t)

theorem declaration_checks
    (call : declarations host s p = ok (.Ok none,t)) : DeclarationChecks host s t p := by
  unfold declarations at call
  simp only [input_named,bind_ok,decide_eq_true_eq] at call
  iterate 4
    split at call
    case isFalse => cases ok_injective call
  obtain ⟨⟨err,counts⟩,counted,rest⟩ := (bind_eq_ok ..).mp call
  cases err with
  | some => cases ok_injective rest
  | none =>
    obtain ⟨tabs,rows,fields⟩ := definition_checks counted
    simp only [uncurry] at rest
    iterate 2
      split at rest
      case isFalse => cases ok_injective rest
    have limit : EXPRESSION_LIMIT = ok nodeLimitWord := by rw [EXPRESSION_LIMIT]; rfl
    simp only [limit,bind_ok] at rest
    obtain ⟨remaining,sub,branch⟩ := (bind_eq_ok ..).mp rest
    have rem := (usize_sub_eq_ok.mp sub).2
    rw [nodeLimitWord_val] at rem
    have enough : remaining.val + p.exprs.nodes.val.length < nameLimit := by scalar_tac
    suffices checks : (∀ m ∈ p.measures.val, factors m = ok true) ∧
        (p.exprs.nodes.val.length + counts.rows.val < nameLimit ∨
          ∃ k u, distinct_units host s p = ok (.Ok k,u) ∧ p.exprs.nodes.val.length + k.val < nameLimit) ∧
        ∃ u, dimensions host u p = ok (.Ok true,t) by
      rw [rows] at checks
      exact ⟨by assumption,by scalar_tac,by scalar_tac,by scalar_tac,by omega,by omega,
        fields,checks.1,checks.2.1,checks.2.2⟩
    suffices finish : ∃ u,
        (p.exprs.nodes.val.length + counts.rows.val < nameLimit ∨
          ∃ k u, distinct_units host s p = ok (.Ok k,u) ∧ p.exprs.nodes.val.length + k.val < nameLimit) ∧
        (do
          let b ← measures p
          if b then do
            let (r,next) ← dimensions host u p
            let flow ← core.result.Result.Insts.CoreOpsTry.branch r
            match flow with
            | core.ops.control_flow.ControlFlow.Continue yes =>
              if yes then ok (.Ok none,next) else ok (.Ok (some Invalid.Dimension),next)
            | core.ops.control_flow.ControlFlow.Break err => do
              let stop ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option Invalid) (core.convert.FromSame eval.storage.Stop) err
              ok (stop,next)
          else ok (.Ok (some Invalid.Factors),u)) =
            ok ((.Ok none : core.result.Result (Option Invalid) eval.storage.Stop),t) by
      obtain ⟨u,capacity,final⟩ := finish
      obtain ⟨b,ms,after⟩ := (bind_eq_ok ..).mp final
      cases b with
      | false => cases ok_injective after
      | true =>
        simp only [ite_true] at after
        obtain ⟨⟨out,next⟩,dims,done⟩ := (bind_eq_ok ..).mp after
        cases out with
        | Err =>
          simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,ok.injEq] at done
        | Ok yes =>
          cases yes <;> simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
            ok.injEq] at done
          subst next
          exact ⟨measure_checks ms,capacity,u,dims⟩
    split at branch
    · obtain ⟨⟨result,u⟩,units,rest⟩ := (bind_eq_ok ..).mp branch
      cases result with
      | Err =>
        simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,ok.injEq] at rest
      | Ok k =>
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest
        split at rest
        · cases ok_injective rest
        exact ⟨u,.inr ⟨k,u,units,by scalar_tac⟩,rest⟩
    · exact ⟨s,.inl (by scalar_tac),branch⟩

end Lemma.Link.Admission
