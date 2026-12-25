module
public import Proofs.Query.ConditionAgreementOrder
public import Proofs.Query.ConditionPool
public import Proofs.Query.ConditionOrigin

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

theorem Delivered.keys {required : Key → Prop} {r : ResultKeys M}
    (result : Delivered m live prior h
      (fun out => KeyFound required h out ∧ Ordered answers h target required out) r) :
    Delivered m live prior h (KeyFound required h) r := by
  obtain ⟨eq,writes,fit,answer⟩ := result
  exact ⟨eq,writes,fit,answer.imp_left fun ⟨here,pass,out,call,keys,_⟩ => ⟨here,pass,out,call,keys⟩⟩

variable [DecidableEq Place]

theorem finite_order_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (finite : ¬ RefinedRequired c c.ann π {g | g ∈ guards} [])
    (active : live state prior) (paid : Passed m prior) :
    answers.finite (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (fun output =>
          KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h output ∧
          Ordered answers h target (RefinedRequired c c.ann π {g | g ∈ guards}) output) r ⦄ := by
  obtain ⟨⟨r,s⟩,call,writes,fit,res⟩ := spec_imp_exists
    (candidates_order rep atTarget ready.cost space active paid)
  dsimp only at res
  simp only [Answers.finite,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases res with ⟨here,pass,keys,rfl,direct,pool⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,stop⟩⟩
  simp only [bind_ok]
  refine Delivered.prepend fit ?_
  have enough := pool.length
  have full : ∀ k, RefinedRequired c c.ann π {g | g ∈ guards} k →
      ∃ i ∈ keys.val, PathRep h i.val k := by
    intro k hit
    obtain ⟨y,mem,need,no⟩ :=
      region.origin input.setup input.total within (entry_of_at atTarget) finite hit
    exact (pool.cover _ mem _ need).resolve_left no
  refine spec_mono (finite_loop_active (chosen := alloc.vec.Vec.new Usize) (i := 0#usize)
    within input rep atTarget mapped ready (by omega) pool.paths (by simp [alloc.vec.Vec.new]) here pass) ?_
  rintro r ⟨eq,extra,fits,success | denial⟩
  · obtain ⟨ok1,ok2,_,returned,out,rfl,selected⟩ := success
    exact ⟨eq,_,fits,.inl ⟨ok1,ok2,_,returned,filtered_keys pool.unique pool.paths full selected,
      finite,keys,direct,selected⟩⟩
  · exact ⟨eq,_,fits,.inr denial⟩

theorem finite_keys_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (finite : ¬ RefinedRequired c c.ann π {g | g ∈ guards} [])
    (active : live state prior) (paid : Passed m prior) :
    answers.finite (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact spec_mono (finite_order_active within input rep atTarget mapped ready space finite active paid)
    (fun _ result => result.keys)

theorem finite_keys (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : Ready host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (finite : ¬ RefinedRequired c c.ann π {g | g ∈ guards} [])
    (active : live state prior) (paid : Passed m prior) :
    answers.finite (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact finite_keys_active within input rep atTarget mapped
    (ready.active region) space finite active paid

/-- All keys, or the exact finite result in candidate order. The empty
path is tested first so a universal answer needs no candidate table. -/
theorem collect_order_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (fun output =>
          KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h output ∧
          Ordered answers h target (RefinedRequired c c.ann π {g | g ∈ guards}) output) r ⦄ := by
  classical
  let seed := fun q => decide (region.seed q [])
  have meaning : ∀ q, HasEntry es q → (seed q = true ↔ region.seed q []) :=
    fun _ _ => decide_eq_true_eq.to_iff
  have empty : PathRep h (0#usize).val [] := .nil input.wf.2.2.1.1
  obtain ⟨bits,init,t,step⟩ := column input.wf.2.2.1 empty rep meaning ready.bits
    ready.cost.width ready.marks active paid
  have fit : Addressable m.bits (freshEvents es.length bit.val) := by
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,ready.marks]
  unfold Answers.collect
  rcases step with ⟨first,live1,pass1⟩ | ⟨bad,denied⟩
  case inr =>
    simp only [bad,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact ⟨rfl,_,fit,.inr ⟨rfl,denied⟩⟩
  simp only [first,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine Delivered.prepend fit ?_
  obtain ⟨⟨r,h1,s⟩,call,eq,writes,layout,res⟩ := spec_imp_exists
    (mandatory_checked_active within input meaning init atTarget mapped ready live1 pass1)
  dsimp only at eq res
  subst h1
  erw [call]
  simp only [uncurry,bind_ok]
  rcases res with ⟨here,pass,out,rfl,answer⟩ | ⟨rfl,stop⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,layout,.inr ⟨rfl,stop⟩⟩
  cases out with
  | false =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
    refine Delivered.prepend layout ?_
    exact finite_order_active within input rep atTarget mapped ready space (fun hit =>
      Bool.false_ne_true (answer.mpr hit)) here pass
  | true =>
    simp only [bind_ok,↓reduceIte,spec_ok]
    exact ⟨rfl,_,layout,.inl ⟨here,pass,_,rfl,(fun _ => (answer.mp rfl).empty_all),answer.mp rfl⟩⟩

theorem collect_keys_active (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact spec_mono (collect_order_active within input rep atTarget mapped ready space active paid)
    (fun _ result => result.keys)

theorem collect_keys (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : Ready host m live word slot wordSize bit bound es)
    (space : h.cells.val.length + h.cells.val.length ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    answers.collect (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      ctx h memo target ids state ⦃ r =>
        Delivered m live prior h (KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h) r ⦄ := by
  exact collect_keys_active within input rep atTarget mapped
    (ready.active region) space active paid

end Lemma.Ir.Execution.Conditions
