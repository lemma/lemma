module
public import Proofs.Query.WideRefineDirect

/-! A successful host call returns the same Closed value as the direct
call. The history includes the guard preparation and the actual field
cache and exclusion traffic, in order. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.conditions query.machine PlanRoom CloseLoop

variable {c : Ctx} {es : List Entry} {memo : outcome.Memo} {W : query.world.World}
  {h : heap.Heap} {ms : Requireds} {ps : List Place} {root : outcome.Place} {π : Place}
  {target : Usize} {pending : Option Requireds} {before : Closed}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {stride word slot bit size : Usize} {bound : Nat}

abbrev pendingChecked (host : storage.Storage M) (W : query.world.World) (h : heap.Heap)
    (memo : outcome.Memo) (target : Usize) (before : Closed) (pending : Option Requireds) (state : M) :=
  query.machine.refine (RequiredBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
    (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
    W h memo target (before,pending) state

def RefineResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (c : Ctx) (π : Place) (es : List Entry) (before : Closed) (h : heap.Heap)
    (direct : RefineCall Unit) (r : core.result.Result Closed storage.Stop × heap.Heap × M) : Prop :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ after, r.1 = .Ok after ∧ direct = ok (.Ok after,h,()) ∧ RefinedClosed c π es before after) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem RefineResult.prepend {r : core.result.Result Closed storage.Stop × heap.Heap × M}
    {direct : RefineCall Unit} {writes : List Event}
    (result : RefineResult m live (prior ++ writes) c π es before h direct r)
    (fit : Addressable m.bits writes) :
    RefineResult m live prior c π es before h direct r := by
  obtain ⟨eq,more,space,answer⟩ := result
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

theorem WideRows.checked_filtered
    (rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps)
    (inside : rows.region.active π) (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (enabled : shouldFilter W ms before)
    {a : Answers} {bits : alloc.vec.Vec Bool} {ids : Indices}
    (built : WideColumns rows.region es a bits) (picked : Selected rows.region es ids)
    (small : before.givens.val.length ≤ bound)
    (ready : ActiveReady rows.region host m live word slot stride bit bound es)
    (here : live state prior) (paid : Passed m prior) :
    afterFilter before (checkedFilter host W.ctx h memo target before state ids bits)
      ⦃ RefineResult m live prior c π es before h (directRefine W h memo target before ms) ⦄ := by
  obtain ⟨guards,mapped⟩ := picked.mapped
  obtain ⟨⟨r,g,t⟩,call,eq,writes,fit,result⟩ := spec_imp_exists
    (rows.checked_filter (ids := ids.deref) (seeds := bits.deref)
      inside input (fun q _ => wideBit_spec _ q) built.marks atTarget
      (by rw [deref_val]; exact mapped) before.givens small ready here paid)
  dsimp only at eq result
  subst g
  unfold checkedFilter
  rw [call]
  rcases result with ⟨alive,grants,out,rfl,selected⟩ | ⟨rfl,denied⟩
  · obtain ⟨dst,direct,valid,kept⟩ := rows.direct_filtered inside input atTarget enabled
    rw [picked.guard_set input.total mapped] at selected
    have same := alloc.vec.Vec.ext _ _ (selected.trans kept.symm)
    subst dst
    simp only [afterFilter,uncurry,bind_ok,spec_ok]
    exact ⟨rfl,_,fit,.inl ⟨alive,grants,_,rfl,direct,valid⟩⟩
  · simp only [afterFilter,uncurry,bind_ok,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩

theorem checked_refine
    (retained : Retained W.ctx.program.exprs.nodes.val c π W h ps pending)
    (input : QueryInputs W.ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π) (before : Closed)
    (budget : ∀ ms, pending = some ms → ∀ rows : WideRows c W.ctx.program.exprs.nodes.val W h ms ps,
      ActiveReady rows.region host m live word slot stride bit bound es ∧ es.length ≤ bound ∧
      before.givens.val.length ≤ bound ∧ SlotsAt KeySet host m live size ∧
      (ms.sets.val.length + 1) * size.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    pendingChecked host W h memo target before pending state
      ⦃ RefineResult m live prior c π es before h (pendingDirect W h memo target before pending) ⦄ := by
  cases pending with
  | none =>
    have call : pendingChecked host W h memo target before none state = ok (.Ok before,h,state) := rfl
    rw [call,spec_ok]
    exact ⟨rfl,[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,
      before,rfl,rfl,.inactive retained⟩⟩
  | some ms =>
    obtain ⟨rows,inside⟩ := retained.rows
    obtain ⟨ready,space,small,slots,sets⟩ := budget ms rfl rows
    obtain ⟨writes,fit,next,setup⟩ := rows.checked_setup input target before ready.cost space
      slots ready.bits sets ready.marks here paid
    change checkedRefine host W h memo target before ms state
      ⦃ RefineResult m live prior c π es before h (directRefine W h memo target before ms) ⦄
    rcases setup with ⟨active,pass,setup⟩ | ⟨call,denied⟩
    case inr =>
      rw [call,spec_ok]
      exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
    rcases setup with ⟨off,why,call⟩ | ⟨enabled,a,bits,ids,built,picked,call⟩
    · rcases rows.direct_setup input target before with ⟨_,_,direct⟩ | ⟨on,_⟩
      · rw [call,spec_ok]
        exact ⟨rfl,_,fit,.inl ⟨active,pass,before,rfl,direct,.skip (d := rows.region) inside why⟩⟩
      exact (off on).elim
    · rw [call]
      refine spec_mono (rows.checked_filtered inside input atTarget enabled built picked
        small ready active pass) ?_
      exact fun _ result => result.prepend fit

end Lemma.Ir.Execution.Conditions
