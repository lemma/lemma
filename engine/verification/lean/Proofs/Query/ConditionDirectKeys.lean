module
public import Proofs.Query.ConditionDirectKeysPool
public import Proofs.Query.ConditionFinite
public import Proofs.Query.ConditionOrigin
public import Proofs.Query.ConditionAgreementOrder

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work plan.occurrences.Direct.Insts

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π : Place}
  {answers : Answers} {target idx : Usize} {ids : Slice Usize} {guards : List Place}
  {chosen keys : Indices} {k : Key} {nodes : List ir.program.Node}

/-- Each check uses the same guard indices and target. The bits supplied
    to it must describe the key currently being tested. -/
def DirectChecks {c : Ctx} (region : Region c) (es : List Entry) (ctx : eval.context.Ctx)
    (h : heap.Heap) (memo : outcome.Memo) (target : Usize) (ids : Slice Usize)
    (π : Place) (guards : List Place) :=
  ∀ {k : Key} {base : Place → Bool} {seeds : Slice Bool},
    (∀ q, HasEntry es q → (base q = true ↔ region.seed q k)) →
    FlagsFor (es.map Entry.place) seeds.val base →
    ∃ b, query.conditions.mandatory Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ctx h memo seeds target ids () = ok (.Ok b,h,()) ∧
      (b = true ↔ RefinedRequired c c.ann π {g | g ∈ guards} k)

theorem DirectChecks.read (check : DirectChecks region es ctx h memo target ids π guards)
    (wf : WfHeap nodes h) (rep : Columns region h es answers) (key : PathRep h idx.val k) :
    ∃ bits : alloc.vec.Vec Bool, ∃ b,
      answers.column (Lemma_irPlanPremisesTableBuffer _) idx () = ok (.Ok bits,()) ∧
      query.conditions.mandatory Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
        (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
        ctx h memo bits.deref target ids () = ok (.Ok b,h,()) ∧
      (b = true ↔ RefinedRequired c c.ann π {g | g ∈ guards} k) := by
  classical
  let base := fun q => decide (region.seed q k)
  have meaning : ∀ q, HasEntry es q → (base q = true ↔ region.seed q k) :=
    fun _ _ => decide_eq_true_eq.to_iff
  obtain ⟨bits,run,built⟩ := spec_imp_exists (column_loop (bits := alloc.vec.Vec.new Bool) (i := 0#usize)
    wf key rep meaning (by simp [alloc.vec.Vec.new]) (by simp))
  have flags : FlagsFor (es.map Entry.place) bits.deref.val base := by
    intro j q get
    rw [deref_val,built,List.getElem?_map,get]
    rfl
  obtain ⟨b,call,result⟩ := check (seeds := bits.deref) meaning flags
  refine ⟨bits,b,?_,call,result⟩
  simp only [Answers.column,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,run]

theorem DirectChecks.select (check : DirectChecks region es ctx h memo target ids π guards)
    (wf : WfHeap nodes h) (rep : Columns region h es answers) (key : PathRep h idx.val k)
    (small : chosen.val.length < Usize.max) :
    ∃ dst : Indices, answers.select Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) Lemma_irEvalTableIndexBuffer
      ctx h ⟨memo,target,ids⟩ idx chosen () = ok (.Ok (),h,dst,()) ∧
      dst.val = chosen.val ++ [idx].filter (keep h (RefinedRequired c c.ann π {g | g ∈ guards})) := by
  obtain ⟨bits,b,column,call,result⟩ := check.read wf rep key
  simp only [Answers.select,column,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  erw [call]
  simp only [uncurry,bind_ok]
  cases b
  · exact ⟨chosen,rfl,by simp [keep_iff key,← result]⟩
  · obtain ⟨dst,push,eq⟩ := gv_push_ok chosen idx small
    refine ⟨dst,?_,by simp [eq,keep_iff key,← result]⟩
    simp only [↓reduceIte,Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry]

theorem DirectChecks.finite_loop {i : Usize} {chosen : Indices}
    (check : DirectChecks region es ctx h memo target ids π guards)
    (wf : WfHeap nodes h) (rep : Columns region h es answers)
    (paths : ∀ j ∈ keys.val, ∃ k, PathRep h j.val k)
    (seen : chosen.val = (keys.val.take i.val).filter
      (keep h (RefinedRequired c c.ann π {g | g ∈ guards}))) :
    ∃ out : Indices, Answers.finite_loop Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) Lemma_irEvalTableIndexBuffer
      answers ctx.program ctx.annotations ctx.tables ctx.request h memo target ids () keys chosen i =
      ok (.Ok (.Keys out),h,()) ∧ out.val =
        keys.val.filter (keep h (RefinedRequired c c.ann π {g | g ∈ guards})) := by
  unfold Answers.finite_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i.val < keys.val.length
  case neg =>
    have done : ¬ i < keys.len := by simpa using lt
    rw [List.take_of_length_le (Nat.le_of_not_gt lt)] at seen
    simp only [Answers.finite_loop.body,done,↓reduceIte,bind_ok]
    exact ⟨chosen,rfl,seen⟩
  have more : i < keys.len := by simpa using lt
  have cap := keys.property
  obtain ⟨j,add,inc⟩ := ga_add_one i (by omega)
  have few : chosen.val.length < Usize.max := by
    rw [seen]
    exact lt_of_le_of_lt (List.length_filter_le ..) (by rw [List.length_take]; omega)
  obtain ⟨k,path⟩ := paths _ (List.getElem_mem lt)
  obtain ⟨dst,call,eq⟩ := check.select (idx := keys.val[i.val]) wf rep path few
  simp only [Answers.finite_loop.body,more,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem lt),
    bind_ok]
  erw [call]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
  refine check.finite_loop (i := j) (chosen := dst) wf rep paths ?_
  rw [inc,List.take_succ_eq_append_getElem lt,List.filter_append,← seen,eq]
  rfl
termination_by keys.val.length - i.val
decreasing_by omega

theorem direct_collect_keys (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (check : DirectChecks region es ctx h memo target ids π guards) :
    ∃ out, answers.collect Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) Lemma_irEvalTableIndexBuffer
      ctx h memo target ids () = ok (.Ok out,h,()) ∧
      KeyFound (RefinedRequired c c.ann π {g | g ∈ guards}) h out ∧
      Ordered answers h target (RefinedRequired c c.ann π {g | g ∈ guards}) out := by
  have empty : PathRep h (0#usize).val [] := .nil input.wf.2.2.1.1
  obtain ⟨bits,b,column,call,result⟩ := check.read input.wf.2.2.1 rep empty
  simp only [Answers.collect,column,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  erw [call]
  simp only [uncurry,bind_ok]
  cases b
  case true => exact ⟨.All,rfl,(fun _ => (result.mp rfl).empty_all),result.mp rfl⟩
  have finite : ¬ RefinedRequired c c.ann π {g | g ∈ guards} [] := fun hit =>
    Bool.false_ne_true (result.mpr hit)
  obtain ⟨keys,picked,pool⟩ := direct_candidates rep atTarget
  obtain ⟨out,run,kept⟩ := check.finite_loop (chosen := alloc.vec.Vec.new Usize) (i := 0#usize)
    input.wf.2.2.1 rep pool.paths (by simp [alloc.vec.Vec.new])
  refine ⟨.Keys out,?_,filtered_keys pool.unique pool.paths ?_ kept,finite,keys,picked,kept⟩
  · simp only [Bool.false_eq_true,↓reduceIte,Answers.finite,picked,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,run]
  · intro k hit
    obtain ⟨y,mem,need,no⟩ :=
      region.origin input.setup input.total within (entry_of_at atTarget) finite hit
    exact (pool.cover _ mem _ need).resolve_left no

end Lemma.Ir.Execution.Conditions
