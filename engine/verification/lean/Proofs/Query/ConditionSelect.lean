module
public import Proofs.Query.ConditionColumn

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable {answers : Answers} {target wordSize bit idx : Usize} {ids : Slice Usize}
  {guards : List Place} {chosen : Indices}

abbrev KeyWrite (M : Type) := core.result.Result Unit storage.Stop × heap.Heap × Indices × M

def Kept (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (src : Indices) (idx : Usize) (goal : Prop) (r : KeyWrite M) : Prop :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      r.1 = .Ok () ∧ ((goal ∧ r.2.2.1.val = src.val ++ [idx]) ∨
        (¬ goal ∧ r.2.2.1 = src))) ∨
    (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem Kept.prepend {goal : Prop} {writes : List Event} {call : Result (KeyWrite M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => Kept m live (prior ++ writes) h chosen idx goal r ⦄) :
    call ⦃ r => Kept m live prior h chosen idx goal r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨eq,more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

variable [DecidableEq Place]

set_option maxHeartbeats 650000 in
theorem select_key_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers) (key : PathRep h idx.val k)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (small : chosen.val.length < bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.select (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h ⟨memo,target,ids⟩ idx chosen state ⦃ r =>
        Kept m live prior h chosen idx (RefinedRequired c c.ann π {g | g ∈ guards} k) r ⦄ := by
  classical
  let seed := fun q => decide (region.seed q k)
  have meaning : ∀ q, HasEntry es q → (seed q = true ↔ region.seed q k) :=
    fun _ _ => decide_eq_true_eq.to_iff
  obtain ⟨bits,init,t,step⟩ := column input.wf.2.2.1 key rep meaning ready.bits
    ready.cost.width ready.marks active paid
  have fit : Addressable m.bits (freshEvents es.length bit.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,ready.marks]
  unfold Answers.select
  rcases step with ⟨first,live1,pass1⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [bad,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [first,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine Kept.prepend fit ?_
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
    (mandatory_checked_active within input meaning init atTarget mapped ready live1 pass1)
  dsimp only at eq res
  subst h1
  change query.conditions.mandatory _ _ _ _ (table.IndexBuffer.Blanket host).plantypingSlotSelfUsizeInst
    _ _ _ _ _ _ _ = _ at call
  simp only [call,uncurry,bind_ok]
  rcases res with ⟨here,pass,out,rfl,answer⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩
  cases out with
  | false =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte,spec_ok]
    exact ⟨rfl,_,space,.inl ⟨here,pass,rfl,.inr ⟨fun hit => Bool.false_ne_true (answer.mpr hit),rfl⟩⟩⟩
  | true =>
    simp only [bind_ok,↓reduceIte]
    refine Kept.prepend space ?_
    obtain ⟨xs,layout,next,⟨dst,save,app,granted,passed⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write_bounded ready.cost.merge.ids ready.cost.width here pass (v := chosen) idx small
        ready.cost.room ready.cost.bytes
    · obtain ⟨vec,push,contents⟩ := gv_push_ok chosen idx (by have := ready.cost.room; omega)
      rw [push,ok.injEq] at app
      subst vec
      simp only [save,uncurry,bind_ok,spec_ok]
      exact ⟨rfl,_,layout,.inl ⟨granted,passed,rfl,.inl ⟨answer.mp rfl,contents⟩⟩⟩
    · have eq := (stop.denied pass layout).1
      subst reason
      simp only [save,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact ⟨rfl,_,layout,.inr ⟨rfl,stop⟩⟩

theorem select_key (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers) (key : PathRep h idx.val k)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : Ready host m live word slot wordSize bit bound es)
    (small : chosen.val.length < bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.select (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h ⟨memo,target,ids⟩ idx chosen state ⦃ r =>
        Kept m live prior h chosen idx (RefinedRequired c c.ann π {g | g ∈ guards} k) r ⦄ := by
  exact select_key_active within input rep key atTarget mapped
    (ready.active region) small active paid

end Lemma.Ir.Execution.Conditions
