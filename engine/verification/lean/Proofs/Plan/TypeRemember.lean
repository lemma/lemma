module
public import Proofs.Plan.TypeStart
public import Proofs.Plan.TypingMachineOps

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec eval.table plan.typing plan.occurrences CopyTrace plan.premises

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry row result : Usize} {s : BinderLayout} {g : TypeGrowth}

/-- A miss and a stored negative result both cost nothing, but only the
latter lets inference skip the expression. -/
theorem checked_recall (physical : BinderHost host m live s)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (t : Typer) (x scope : Usize) {out : Option (Option ir.syntax.Ty)}
    (direct : directRecall t x scope () = ok (.Ok out,())) :
    (checked m live).Returns (prior ++ s.sizes.cached out.join)
      (Typer.try_recall (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
        (TableBuffer.Blanket ir.syntax.KeyPart host) t x scope state) out := by
  unfold directRecall Typer.try_recall at direct
  obtain ⟨hit,lookup,rest⟩ := (bind_eq_ok ..).mp direct
  cases hit with
  | none =>
    have eq := core.result.Result.Ok.inj (Prod.mk.inj (ok_injective rest)).1
    subst out
    simpa [Typer.try_recall,lookup,BinderStorage.cached] using
      (done (c := checked m live) (state := state) (prior := prior)
        (none : Option (Option ir.syntax.Ty)) ⟨here,passed⟩)
  | some value =>
    simp only [cached_direct,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at rest
    have eq := core.result.Result.Ok.inj (Prod.mk.inj (ok_injective rest)).1
    subst out
    apply (physical.cached width here passed value).map
    · intro next call
      simp [Typer.try_recall,lookup,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [Typer.try_recall,lookup,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem checked_remember {t : Typer} (value : Option ir.syntax.Ty)
    (physical : MemoSpace host m live word entry row g t.memo
      (publishAt (prior ++ s.sizes.cached value) g result t.memo))
    (copies : BinderHost host m live s) (here : live state prior) (passed : Passed m prior)
    {x scope : Usize} {nodes : Nat}
    (buffer : ∀ next, live next (prior ++ s.sizes.cached value) →
      resultSpace t.memo x g host m live result next (prior ++ s.sizes.cached value))
    (h : TypeRows t.memo.index nodes t.memo.rows.val.length)
    (bound : nodes ≤ Usize.max) (inside : x.val < nodes)
    (room : ∀ v, memoAt t.memo x.val = some v → v.val.length < Usize.max) :
    let history := prior ++ s.sizes.cached value ++ recordEvents t.memo x g word entry row result
    let call := Typer.try_remember (InferenceBuffer.Blanket host)
      (Slot.Blanket (Usize × Option ir.syntax.Ty) host)
      (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
      (TableBuffer.Blanket ir.syntax.KeyPart host) t x scope value state
    ∃ next, (∃ out, directRemember t x scope value () = ok (.Ok (),out,()) ∧ call = ok (.Ok (),out,next) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,t,next) ∧ GrowthStop m history reason := by
  dsimp only
  unfold Typer.try_remember
  obtain ⟨mid,⟨copy,alive,pass⟩ | ⟨reason,copy,denied⟩⟩ :=
    copies.cached physical.width here passed value
  · obtain ⟨next,⟨out,run,write,valid,granted⟩ | ⟨reason,write,failed⟩⟩ :=
      record_checked physical alive pass (buffer mid alive) (scope,value) h bound inside room
    · refine ⟨next,.inl ⟨{t with memo := out},?_,?_,valid,granted⟩⟩
      · simp [directRemember,Typer.try_remember,cached_direct,run,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,write]
    · exact ⟨next,.inr ⟨reason,by simp [copy,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,write],failed⟩⟩
  · refine ⟨mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [copy,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · obtain ⟨bytes,⟨rfl,fail⟩ | ⟨rfl,fail⟩⟩ := denied
      all_goals exact ⟨bytes,SC.failure_append fail _⟩

end Lemma.Link.PlanRoom
