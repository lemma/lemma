module
public import Proofs.Plan.IndexStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Lemma.Bytes eval.table eval.context

structure SearchPlatform {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word : Usize) : Prop where
  width : m.bits = Usize.numBits
  slots : FreshHost Usize host m live word

/-- A duplicate does not inspect either vector's capacity. On a miss, the
application write observes the host after index insertion and any rebuild. -/
structure RecordReady {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry app : Usize) (g : SearchGrowth)
    (prior : List Event) (t : KeyTable) (v : alloc.vec.Vec Application)
    (key : Usize × Usize × Usize) : Prop where
  entries : (okOpt (t.position key)).join.isSome = false →
    ∀ {s}, live s prior → Passed m prior → g.entries.At host m live entry s prior t.entries
  apps : (okOpt (t.position key)).join.isSome = false →
    let after := prior ++ keyInsertEvents g.entries entry word t key
    ∀ {s}, live s after → Passed m after → g.applications.At host m live app s after v

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry app : Usize} {g : SearchGrowth}

/-- The name index and the application vector share one ordinal. A refusal
between the two writes discards the private search without publishing it. -/
theorem search_record (physical : SearchPlatform host m live word)
    (here : live state prior) (passed : Passed m prior)
    {t out : KeyTable} {v apps : alloc.vec.Vec Application}
    {key : Usize × Usize × Usize} {value : Application}
    (ready : RecordReady host m live word entry app g prior t v key)
    (aligned : t.entries.val.length = v.val.length)
    (ordinary : Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record () t v key value =
      ok (.Ok (),(),out,apps)) :
    let history := prior ++ g.record entry.val word.val app.val t.entries.val.length
      t.slots.val.length (grownSlots t.slots.val.length) (okOpt (t.position key)).join.isSome
    ∃ next, (SearchBuffer.Blanket.record host state t v key value = ok (.Ok (),next,out,apps) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason partialIndex partialApps, SearchBuffer.Blanket.record host state t v key value =
        ok (.Err reason,next,partialIndex,partialApps) ∧ GrowthStop m history reason := by
  unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record at ordinary
  obtain ⟨⟨added,t'⟩,insert,rest⟩ := (bind_eq_ok ..).mp ordinary
  have known : (okOpt (t.position key)).join.isSome = !added := by
    unfold KeyTable.insert at insert
    obtain ⟨o,h,run⟩ := (bind_eq_ok ..).mp insert
    rw [h,show okOpt (ok o) = some o from rfl]
    cases o with
    | some i =>
      have eq := (Prod.mk.inj (ok_injective run)).1
      rw [← eq]
      rfl
    | none =>
      simp only [core.option.Option.is_none,Option.isNone_none,ite_true] at run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      rw [← (Prod.mk.inj (ok_injective run)).1]
      rfl
  dsimp only
  unfold SearchBuffer.Blanket.record SearchGrowth.record
  have appsReady := ready.apps
  unfold keyInsertEvents at appsReady
  obtain ⟨s,status⟩ := insert_at (g := g.entries) physical.width physical.slots here passed
    (fun miss => ready.entries miss here passed) insert
  unfold keyInsertEvents at status
  rw [← List.append_assoc]
  rcases status with ⟨call,alive,pass⟩ | ⟨reason,call,stop⟩
  · simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases added with
    | false =>
      simp only [uncurry,Bool.false_eq_true,ite_false,ok.injEq,Prod.mk.injEq] at rest
      obtain ⟨_,_,rfl,rfl⟩ := rest
      simp only [known, Bool.not_false,ite_true,List.append_nil] at alive pass ⊢
      exact ⟨s,.inl ⟨rfl,alive,pass⟩⟩
    | true =>
      simp only [uncurry,ite_true] at rest
      obtain ⟨v',write,last⟩ := (bind_eq_ok ..).mp rest
      simp only [ok.injEq,Prod.mk.injEq] at last
      obtain ⟨_,_,rfl,rfl⟩ := last
      have available := appsReady (by rw [known]; rfl) alive pass
      simp only [known,Bool.not_true,Bool.false_eq_true,ite_false] at alive pass available ⊢
      have small : v.val.length < Usize.max := by
        unfold alloc.vec.Vec.push at write
        dsimp only at write
        split at write
        · rename_i fit
          simp only [Bool.or_eq_true, decide_eq_true_eq] at fit
          scalar_tac
        · simp at write
      obtain ⟨⟨decision,next,result⟩,call',status⟩ := spec_imp_exists
        (Growth.append_checked available value alive pass physical.width small)
      simp only [aligned] at status ⊢
      simp only [call',bind_ok,uncurry,ite_true]
      cases decision with
      | Ok i =>
        rw [write,ok.injEq] at status
        obtain ⟨_,rfl,h,p,_⟩ := status
        exact ⟨next,.inl ⟨by simp,h,p⟩⟩
      | Err reason =>
        exact ⟨next,.inr ⟨reason,t',result,by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],growthStop_of status.1
          (by simpa using status.2.2 [])⟩⟩
  · exact ⟨s,.inr ⟨reason,t,v,by simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],stop.extend _⟩⟩

end Lemma.Link.PlanRoom
