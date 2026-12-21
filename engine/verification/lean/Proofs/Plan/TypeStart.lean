module
public import Proofs.Plan.TypeCopy
public import Proofs.Plan.TypeRecord

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec eval.table plan.typing plan.occurrences CopyTrace plan.premises

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word : Usize} {s : BinderLayout}

theorem checked_new_index (physical : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    {t : KeyTable} (direct : KeyTable.new = ok t) :
    (checked m live).Returns (prior ++ typeStart word.val) (KeyTable.try_new host state) t := by
  obtain ⟨slots,copy,contents,_⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  obtain ⟨v,clear,_,zeros⟩ := spec_imp_exists (clear_slots 16#usize)
  have same : v = slots := by apply alloc.vec.Vec.ext; exact zeros.trans contents.symm
  subst v
  unfold KeyTable.new at direct
  rw [copy,bind_ok] at direct
  cases ok_injective direct
  obtain ⟨⟨decision,next,row⟩,reserve,rfl,status⟩ := spec_imp_exists
    (fresh_reserve_checked physical 16#usize here passed width)
  refine ⟨next,?_⟩
  simp only [KeyTable.try_new,reserve,bind_ok,uncurry]
  cases decision with
  | Ok => exact .inl ⟨by simp [core.result.Result.Insts.CoreOpsTry.branch,clear],status.1,status.2.1⟩
  | Err reason =>
    obtain ⟨kind,fail⟩ := status
    refine .inr ⟨reason,by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],16 * word.val,?_⟩
    rcases kind with rfl | rfl
    · exact .inl ⟨rfl,by simpa [stopAt,typeStart] using fail []⟩
    · exact .inr ⟨rfl,by simpa [stopAt,typeStart] using fail []⟩

theorem checked_typer (physical : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (d : Usize) {out : Typer} (direct : Typer.new d = ok out) :
    (checked m live).Returns (prior ++ typeStart word.val)
      (Typer.try_new (InferenceBuffer.Blanket host) d state) out := by
  obtain ⟨t,run,_⟩ := spec_imp_exists TableSpec.new_spec
  simp only [Typer.new,Typer.try_new,Direct.Insts.Lemma_irPlanTypingInferenceBuffer.start,
    run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied] at direct
  cases ok_injective direct
  apply (checked_new_index physical here passed width run).map
  · intro next call
    simp [Typer.try_new,InferenceBuffer.Blanket.start,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro next reason call
    simp [Typer.try_new,InferenceBuffer.Blanket.start,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.PlanRoom
