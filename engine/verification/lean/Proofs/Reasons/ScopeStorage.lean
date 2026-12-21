module
public import Proofs.ExecutionWrites
public import Proofs.Plan.OccParts
public import Proofs.Reasons.ScopeEvents

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

open plan.reports

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride word : Usize} {g : Growth}

/-- The checked copy starts empty and extends only after reservation. The
result has the original indices, in order, even for an empty root path. -/
theorem checked_path (physical : FreshHost Usize host m live word)
    (source : alloc.vec.Vec Usize)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    let history := prior ++ freshEvents source.val.length word.val
    ∃ next, (ReportBuffer.Blanket.path host state source.deref = ok (.Ok source,next) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, ReportBuffer.Blanket.path host state source.deref = ok (.Err reason,next) ∧
        (reason = .Refused ∨ reason = .Layout) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest)
          (stopAt source.val.length word reason)) := by
  have length : (Slice.len source.deref).val = source.val.length := by
    simp [alloc.vec.Vec.deref]
  obtain ⟨⟨result,next,cells⟩,call,same,post⟩ := spec_imp_exists
    (fresh_reserve_checked physical (Slice.len source.deref) here passed width)
  change cells = alloc.vec.Vec.new Usize at same
  subst cells
  refine ⟨next,?_⟩
  simp only [ReportBuffer.Blanket.path,call,uncurry,bind_ok]
  cases result with
  | Err reason =>
    obtain ⟨kind,fail⟩ := post
    right
    refine ⟨reason,?_,kind,by simpa only [length] using fail⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨alive,success,backed⟩ := post
    obtain ⟨v,copy,contents⟩ := spec_imp_exists
      (extend_usize_spec (alloc.vec.Vec.new Usize) source.deref (by
        simp [alloc.vec.Vec.new,deref_val]))
    have same : v = source := by
      apply alloc.vec.Vec.ext
      simpa [alloc.vec.Vec.new,deref_val] using contents
    subst v
    left
    exact ⟨by simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,copy],
      by simpa only [length] using alive,by simpa only [length] using success⟩

/-- At the actual report write a spare slot needs no grant. A layout
failure or refusal leaves the vector untouched. -/
theorem checked_report {cells : alloc.vec.Vec plan.reports.Report}
    (physical : g.At host m live stride state prior cells) (value : plan.reports.Report)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max) :
    let history := prior ++ g.push stride.val cells.val.length
    ∃ next, (∃ v, cells.push value = ok v ∧
        ReportBuffer.Blanket.report host state cells value = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, ReportBuffer.Blanket.report host state cells value = ok (.Err reason,next,cells) ∧
        (reason = .Refused ∨ reason = .Layout) ∧ ∀ rest, ResourceFailureAt m
          (history ++ rest) (stopAt (cells.val.length + 1) stride reason)) := by
  obtain ⟨⟨result,next,v⟩,call,post⟩ := spec_imp_exists
    (Growth.append_checked physical value here passed width small)
  refine ⟨next,?_⟩
  simp only [ReportBuffer.Blanket.report,call,uncurry,bind_ok]
  cases result with
  | Err reason =>
    obtain ⟨kind,same,fail⟩ := post
    change v = cells at same
    right
    refine ⟨reason,?_,kind,fail⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,same,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨_,push,alive,success,_⟩ := post
    left
    exact ⟨v,push,by simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok],alive,success⟩

/-- The selected fault decides what to emit, independently of memory.
Only a fresh reason needs a copy and a write. -/
theorem checked_add (out : alloc.vec.Vec plan.reports.Report) (spot : plan.reports.Spot)
    (start : Usize) (holds repeated : Bool) (fault : plan.scope_reasons.Fault)
    (path : alloc.vec.Vec Usize) (reason : plan.reports.Reason)
    (tag : plan.scope_reasons.at_path fault path = ok reason)
    (seen : holds = true → plan.scope_reasons.present out.deref start fault path.deref = ok repeated)
    (physical : FreshHost Usize host m live word)
    (output : ∀ next, live next (prior ++ freshEvents path.val.length word.val) →
      g.At host m live stride next (prior ++ freshEvents path.val.length word.val) out)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : holds = true → repeated = false → out.val.length < Usize.max) :
    let history := prior ++ diagnosticEvents g word.val stride.val out.val.length holds repeated path.val
    let call := plan.scope_reasons.add (ReportBuffer.Blanket host) (state,out) (spot,start)
      holds fault path.deref
    ∃ next, (∃ v, call = ok (.Ok v,next) ∧ live next history ∧ Passed m history ∧
        v.val = out.val ++ (diagnosticPath holds repeated path.val).toList.map
          (fun _ => ⟨spot,.Scope,reason,false⟩)) ∨
      (∃ stop, call = ok (.Err stop,next) ∧ WriteStop m history stop) := by
  dsimp only
  cases holds
  · exact ⟨state,.inl ⟨out,rfl,by simpa [diagnosticEvents,diagnosticPath] using here,
      by simpa [diagnosticEvents,diagnosticPath] using passed,by simp [diagnosticPath]⟩⟩
  have observed := seen rfl
  dsimp only [plan.scope_reasons.add]
  simp only [uncurry,observed,bind_ok]
  cases repeated
  · simp only [diagnosticEvents,diagnosticPath,Bool.not_false,Bool.and_self,ite_true,
      ← List.append_assoc]
    obtain ⟨mid,copy | failed⟩ := checked_path physical path here passed width
    · obtain ⟨made,alive,success⟩ := copy
      obtain ⟨next,written | stopped⟩ :=
        checked_report (output mid alive) ⟨spot,.Scope,reason,false⟩ alive success width (small rfl rfl)
      · obtain ⟨v,push,write,after,pass⟩ := written
        obtain ⟨other,eq,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out
          (⟨spot,.Scope,reason,false⟩ : plan.reports.Report) (small rfl rfl))
        rw [push,ok.injEq] at eq
        subst other
        refine ⟨next,.inl ⟨v,?_,after,pass,by simpa using contents⟩⟩
        simp [made,tag,write,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      · obtain ⟨stop,write,kind,failure⟩ := stopped
        refine ⟨next,.inr ⟨stop,?_,?_⟩⟩
        · simp [made,tag,write,bind_ok,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · specialize failure []
          rw [List.append_nil] at failure
          rcases kind with rfl | rfl
          · exact ⟨_,.inl ⟨rfl,failure⟩⟩
          · exact ⟨_,.inr ⟨rfl,failure⟩⟩
    · obtain ⟨stop,denied,kind,failure⟩ := failed
      refine ⟨mid,.inr ⟨stop,?_,?_⟩⟩
      · simp [denied,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rcases kind with rfl | rfl
        · exact ⟨_,.inl ⟨rfl,failure _⟩⟩
        · exact ⟨_,.inr ⟨rfl,failure _⟩⟩
  · exact ⟨state,.inl ⟨out,rfl,by simpa [diagnosticEvents,diagnosticPath] using here,
      by simpa [diagnosticEvents,diagnosticPath] using passed,by simp [diagnosticPath]⟩⟩

end Lemma.Link.SC
