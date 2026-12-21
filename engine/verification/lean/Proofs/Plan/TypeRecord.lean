module
public import Proofs.Plan.TypeStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Lemma.Bytes eval.table plan.typing plan.occurrences

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry row result : Usize} {g : TypeGrowth}

/-- The request for result space observes only the row being written.
Other rows of the same length need not have the same spare capacity. -/
def resultSpace (t : TypeMemo) (x : Usize) (g : TypeGrowth)
    (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (result : Usize) (state : M) (prior : List Event) : Prop :=
  match keyGet t.index x.val 0 0 with
  | none => (g.results t.rows.val.length).At host m live result state prior
      (alloc.vec.Vec.new (Usize × Option ir.syntax.Ty))
  | some i => ∀ v, t.rows.val[i]? = some v →
      (g.results i).At host m live result state prior v

def recordEvents (t : TypeMemo) (x : Usize) (g : TypeGrowth)
    (word entry row result : Usize) :=
  g.record word.val entry.val row.val result.val t.rows.val.length t.index.slots.val.length
    (grownSlots t.index.slots.val.length)
    ((keyGet t.index x.val 0 0).bind fun i => t.rows.val[i]?.map fun v => (i,v.val.length))

def publishAt (prior : List Event) (g : TypeGrowth) (result : Usize) (t : TypeMemo) :=
  prior ++ (g.results t.rows.val.length).push result.val 0

theorem record_checked {t : TypeMemo} (physical : MemoSpace host m live word entry row g t
    (publishAt prior g result t))
    (here : live state prior) (passed : Passed m prior)
    {x : Usize} {nodes : Nat}
    (buffer : resultSpace t x g host m live result state prior)
    (item : Usize × Option ir.syntax.Ty)
    (h : TypeRows t.index nodes t.rows.val.length)
    (bound : nodes ≤ Usize.max) (inside : x.val < nodes)
    (room : ∀ v, memoAt t x.val = some v → v.val.length < Usize.max) :
    let history := prior ++ recordEvents t x g word entry row result
    ∃ next, (∃ out, TypeMemo.try_record Direct.Insts.Lemma_irPlanTypingInferenceBuffer
          (Direct.Insts.Lemma_irPlanTypingSlot (Usize × Option ir.syntax.Ty)) t x item () = ok (.Ok (),out,()) ∧
        TypeMemo.try_record (InferenceBuffer.Blanket host)
          (Slot.Blanket (Usize × Option ir.syntax.Ty) host) t x item state = ok (.Ok (),out,next) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, TypeMemo.try_record (InferenceBuffer.Blanket host)
          (Slot.Blanket (Usize × Option ir.syntax.Ty) host) t x item state = ok (.Err reason,t,next) ∧
        GrowthStop m history reason := by
  obtain ⟨o, lookup, key⟩ := spec_imp_exists (TableSpec.get_spec t.index (x,0#usize,0#usize) h.valid)
  change o.map (·.val) = keyGet t.index x.val 0 0 at key
  dsimp only
  unfold resultSpace at buffer
  unfold recordEvents TypeGrowth.record TypeMemo.try_record
  rw [← key] at buffer ⊢
  cases o with
  | none =>
    let empty : TypeRow := alloc.vec.Vec.new _
    have small : empty.val.length < Usize.max := by simp [empty,alloc.vec.Vec.new]; scalar_tac
    have miss : keyGet t.index x.val 0 0 = none := key.symm
    obtain ⟨s,⟨v,push,write,alive,pass⟩ | ⟨reason,write,fail⟩⟩ :=
      SC.checked_slot (queue := empty) buffer item here passed physical.width small
    · obtain ⟨out,publish,_⟩ := memo_row t x v h bound inside miss
      obtain ⟨next,status⟩ := publish_row physical alive pass h.count lookup
        (h.insert x t.rows.len bound inside (by simp) miss).1 publish
      change Slot.Blanket.store host state empty item = _ at write
      simp only [lookup,bind_ok,Direct.Insts.Lemma_irPlanTypingSlot.store,
        ← show empty = alloc.vec.Vec.new _ from rfl,write,push,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,publish,Option.map_none,Option.bind_none]
      rcases status with ⟨run,valid,granted⟩ | ⟨err,run,failed⟩
      · exact ⟨next,.inl ⟨out,rfl,by simp [run,uncurry],
          by simpa [publishAt,List.append_assoc] using valid,by simpa [publishAt,List.append_assoc] using granted⟩⟩
      · exact ⟨next,.inr ⟨err,by simp [run,uncurry],by simpa [publishAt,List.append_assoc] using failed⟩⟩
    · change Slot.Blanket.store host state empty item = _ at write
      refine ⟨s,.inr ⟨reason,?_,?_⟩⟩
      · simp [lookup,← show empty = alloc.vec.Vec.new _ from rfl,write,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · obtain ⟨bytes,⟨rfl,denied⟩ | ⟨rfl,denied⟩⟩ := fail
        all_goals
          refine ⟨bytes,?_⟩
          simp only [Option.map_none,Option.bind_none,← List.append_assoc]
          exact SC.failure_append (SC.failure_append denied _) _
  | some slot =>
    have hit : keyGet t.index x.val 0 0 = some slot.val := key.symm
    have lt := h.bounded _ _ hit
    obtain ⟨⟨v,back⟩,get,hv,hback⟩ := spec_imp_exists
      (alloc.vec.Vec.index_mut_usize_spec t.rows slot lt)
    have found : t.rows.val[slot.val]? = some v := by rw [hv,List.getElem?_eq_getElem lt]
    have same : back v = t.rows := by
      apply alloc.vec.Vec.ext
      rw [hback,alloc.vec.Vec.set_val_eq,hv]
      exact List.set_getElem_self lt
    have small := room v (by simp [memoAt,hit,found])
    obtain ⟨s,⟨new,push,write,alive,pass⟩ | ⟨reason,write,fail⟩⟩ :=
      SC.checked_slot (buffer v found) item here passed physical.width small
    · change Slot.Blanket.store host state v item = _ at write
      refine ⟨s,.inl ⟨{t with rows := back new},?_,?_,?_,?_⟩⟩
      · simp [lookup,alloc.vec.Vec.index_mut_slice_index,get,uncurry,
          Direct.Insts.Lemma_irPlanTypingSlot.store,push]
      · simp [lookup,alloc.vec.Vec.index_mut_slice_index,get,uncurry,write]
      · simpa [found] using alive
      · simpa [found] using pass
    · change Slot.Blanket.store host state v item = _ at write
      refine ⟨s,.inr ⟨reason,?_,?_⟩⟩
      · simp [lookup,alloc.vec.Vec.index_mut_slice_index,get,uncurry,write,same]
      · obtain ⟨bytes,⟨rfl,denied⟩ | ⟨rfl,denied⟩⟩ := fail
        all_goals exact ⟨bytes,by simpa [found] using denied⟩

end Lemma.Link.PlanRoom
