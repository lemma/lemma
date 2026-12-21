module
public import Specification.Ir.TypeStorage
public import Proofs.Plan.IndexStorage
public import Proofs.Plan.TypeRows
public import Proofs.Reasons.PositionStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Lemma.Bytes eval.table plan.typing plan.occurrences

structure TypeHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry row : Usize) (g : TypeGrowth) : Prop where
  index : IndexHost host m live word entry g.entries
  rows : ∀ {s prior} (memo : TypeMemo), live s prior →
    g.rows.At host m live row s prior memo.rows

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry row result : Usize} {g : TypeGrowth}

/-- The row and entry reservations refer to this memo only. Neither buffer
is modified by the copy of the value or the push to its result vector. -/
structure MemoSpace (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry row : Usize) (g : TypeGrowth)
    (t : TypeMemo) (base : List Event) : Prop where
  width : m.bits = Usize.numBits
  slots : FreshHost Usize host m live word
  rows : ∀ {s}, live s base → g.rows.At host m live row s base t.rows
  entries : ∀ {s}, live s (base ++ g.rows.push row.val t.rows.val.length) →
    g.entries.At host m live entry s (base ++ g.rows.push row.val t.rows.val.length) t.index.entries

theorem TypeHost.space (physical : TypeHost host m live word entry row g) (t : TypeMemo) (base : List Event) :
    MemoSpace host m live word entry row g t base :=
  ⟨physical.index.width,physical.index.slots,physical.rows t,physical.index.entries t.index⟩

theorem publish_row {t : TypeMemo} (physical : MemoSpace host m live word entry row g t prior)
    (here : live state prior) (passed : Passed m prior)
    {out : TypeMemo} {x : Usize} {v : TypeRow}
    (aligned : t.index.entries.val.length = t.rows.val.length)
    (miss : t.index.get (x,0#usize,0#usize) = ok none)
    (small : t.rows.val.length < Usize.max)
    (direct : Direct.Insts.Lemma_irPlanTypingInferenceBuffer.publish () t x v = ok (.Ok (),(),out)) :
    let history := prior ++ g.rows.push row.val t.rows.val.length ++
      indexedEvents g.entries entry.val word.val t.rows.val.length t.index.slots.val.length
        (grownSlots t.index.slots.val.length) false
    ∃ next, (InferenceBuffer.Blanket.publish host state t x v = ok (.Ok (),next,out) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, InferenceBuffer.Blanket.publish host state t x v = ok (.Err reason,next,t) ∧
        GrowthStop m history reason := by
  unfold KeyTable.get at miss
  obtain ⟨hit,find,rest⟩ := (bind_eq_ok ..).mp miss
  cases hit with
  | some i =>
    obtain ⟨_,_,impossible⟩ := (bind_eq_ok ..).mp rest
    cases ok_injective impossible
  | none =>
    unfold Direct.Insts.Lemma_irPlanTypingInferenceBuffer.publish at direct
    obtain ⟨⟨added,idx⟩,insert,tail⟩ := (bind_eq_ok ..).mp direct
    obtain ⟨rows,push,last⟩ := (bind_eq_ok ..).mp tail
    simp only [ok.injEq,Prod.mk.injEq] at last
    obtain ⟨_,_,rfl⟩ := last
    obtain ⟨⟨decision,s,cells⟩,reserve,same,status⟩ := spec_imp_exists
      (Growth.reserve_next (physical.rows here) here passed physical.width small)
    change cells = t.rows at same
    subst cells
    dsimp only
    unfold InferenceBuffer.Blanket.publish
    simp only [reserve,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases decision with
    | Err reason =>
      refine ⟨s,.inr ⟨reason,?_,(growthStop_of status.1 (by simpa using status.2 [])).extend _⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok =>
      obtain ⟨alive,pass,_⟩ := status
      obtain ⟨next,h⟩ := insert_at physical.width physical.slots alive pass (fun _ => physical.entries alive) insert
      simp only [keyInsertEvents,find,show okOpt (ok (none : Option Usize)) = some none from rfl,
        Option.join_some,Option.isSome_none,aligned] at h
      rcases h with ⟨run,valid,granted⟩ | ⟨reason,run,failed⟩
      · exact ⟨next,.inl ⟨by simp [run,uncurry,push],
          valid,granted⟩⟩
      · exact ⟨next,.inr ⟨reason,by simp [run,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],failed⟩⟩

end Lemma.Link.PlanRoom
