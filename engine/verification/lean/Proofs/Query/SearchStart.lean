module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SearchResumeWrites
public import Proofs.Query.GatherWrites
public import Proofs.Query.RustSearchLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.table eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {dense witness : Usize}

/-- All initial reservations are made in order. Even with no fixed entries
the memo, three outcome indexes, read index and miss index have distinct
allocations. No branch runs before the last index has been granted. -/
theorem ChoiceHost.search_start (b : ChoiceHost host m live word place dense witness)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (entries : FreshHost outcome.Entry host m live dense)
    (step : SearchStep M) (h : heap.Heap) (look : Look) (target : outcome.Place)
    (mode : eval.query.astep.Mode) (fixed : Slice outcome.Entry) (more : alloc.vec.Vec outcome.Place)
    (distinct : (fixed.val.map (·.place)).Nodup) (room : fixed.val.length + 2 ≤ Usize.max)
    (data : fixed.val.length * dense.val < 2 ^ (m.bits - 1))
    (index : max 16 (4 * fixed.val.length) * word.val < 2 ^ (m.bits - 1))
    (small : 16 * 8 < 2 ^ (m.bits - 1)) :
    let run := try_search (SearchBuffer.Blanket host) step h look target mode fixed more state
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ memo c g seen, MemoAt memo fixed.val [] ∧ ChoicesRep c [] ∧
        Lemma.Link.QueryLists.directNew = ok g ∧ table.KeyTable.new = ok seen ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        try_search Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
          h look target mode fixed more () =
          try_search_loop Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep h
            look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
            target mode more () look.ctx.program look.ctx.annotations look.ctx.tables
            look.ctx.request look.reps memo c g (alloc.vec.Vec.new outcome.Place) seen true 0#usize ∧
        run = try_search_loop (SearchBuffer.Blanket host) step h
          look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
          target mode more next look.ctx.program look.ctx.annotations look.ctx.tables
          look.ctx.request look.reps memo c g (alloc.vec.Vec.new outcome.Place) seen true 0#usize) ∨
      ∃ reason, run = ok (.Err (.Stop reason),h,more,next) ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨⟨decision,s⟩,init,xs,cx,result⟩ := spec_imp_exists
    (b.initial_memo width here paid entries fixed distinct room data index)
  cases decision with
  | Err reason =>
    refine ⟨_,cx,s,.inr ⟨reason,?_,result⟩⟩
    simp [try_search,SearchBuffer.Blanket,init,lists.allocated,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok memo =>
    obtain ⟨active,pass,memoCall,base⟩ := result
    obtain ⟨c,empty,rep⟩ : ∃ c, Choices.new = ok c ∧ ChoicesRep c [] :=
      ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,fun i f hf => by simp at hf⟩
    obtain ⟨ys,cy,t,status⟩ := merge.gather_start width active pass
    have minimal : (0 + 1) * 96 < 2 ^ (m.bits - 1) := by omega
    have gathered := cx.append (cy.layout minimal small)
    rcases status with ⟨g,found,ready,okG,direct⟩ | ⟨reason,found,stop⟩
    · obtain ⟨seen,new,_⟩ := spec_imp_exists TableSpec.new_spec
      obtain ⟨u,last⟩ := checked_new_index merge.slots ready okG width new
      have sizes : MergeWrites 0 (typeStart word.val) := .start merge.wordSize
      refine ⟨_,gathered.append (sizes.layout minimal small),u,?_⟩
      simp only [← List.append_assoc]
      rcases last with ⟨save,live',paid'⟩ | ⟨reason,save,bytes,denied⟩
      · refine .inl ⟨memo,c,g,seen,base,rep,direct,new,live',paid',?_,?_⟩
        · have start : Gathered.try_new Lemma_irEvalTableIndexBuffer () = ok (.Ok g,()) := by
            unfold Lemma.Link.QueryLists.directNew at direct
            obtain ⟨⟨r,⟨⟩⟩,ht,res⟩ := (bind_eq_ok ..).mp direct
            cases r <;> simp [uncurry,plan.types.copied] at res
            subst res
            exact ht
          simp only [try_search,memoCall,empty,start,uncurry,bind_ok,lists.allocated,
            core.result.Result.Insts.CoreOpsTry.branch,Lemma_irEvalTableIndexBuffer.index,new]
        simp [try_search,SearchBuffer.Blanket,init,empty,found,table.IndexBuffer.Blanket.index,
          save,lists.allocated,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inr ⟨reason,?_,?_⟩
        · simp [try_search,SearchBuffer.Blanket,init,empty,found,table.IndexBuffer.Blanket.index,
            save,lists.allocated,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    · refine ⟨_,gathered,t,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
      simp [try_search,SearchBuffer.Blanket,init,empty,found,lists.allocated,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- Once backtracking is exhausted, returning a complete result needs no
allocation. A suspension appends the remaining misses to the caller's
existing vector. Only the successfully returned prefix is usable. -/
theorem ChoiceHost.search_return (b : ChoiceHost host m live word place dense witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (step : SearchStep M) (h : heap.Heap) (look : Look) (target : outcome.Place)
    (mode : eval.query.astep.Mode) (more : alloc.vec.Vec outcome.Place)
    (memo : outcome.Memo) (c : Choices) (g : Gathered) (missing : alloc.vec.Vec outcome.Place)
    (seen : table.KeyTable) (cursor : Usize) {L : LoopEnv}
    (finished : LoopInv L look target (h,(),memo,c,g,missing,seen,false,cursor))
    (small : more.val.length ≤ heapRoom)
    (room : more.val.length + missing.val.length ≤ Usize.max)
    (layout : (more.val.length + missing.val.length) * place.val < 2 ^ (m.bits - 1)) :
    let run := try_search_loop.body (SearchBuffer.Blanket host) step
      look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
      target mode more look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      look.reps h state memo c g missing seen false cursor
    ∃ writes, Addressable m.bits writes ∧ ∃ next out,
      (∃ result, run = ok (.done (result,h,out,next)) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ SearchPost L more (result,h,out) ∧
        try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
          look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request look.reps
          target mode more look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
          look.reps h () memo c g missing seen false cursor = ok (.done (result,h,out,()))) ∨
      ∃ reason, run = ok (.done (.Err (.Stop reason),h,out,next)) ∧
        GrowthStop m (prior ++ writes) reason ∧ reason = .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false := by
  obtain ⟨⟨p,a,t,r⟩,reps⟩ := look
  have direct := search_end (mode := mode) small h memo c g missing seen cursor 0 finished
  simp only [try_search_loop.body,Bool.false_eq_true,↓reduceIte,alloc.vec.Vec.is_empty,bind_ok]
    at direct ⊢
  by_cases empty : missing.val.length = 0
  · simp only [empty,decide_true,↓reduceIte,spec_ok] at direct ⊢
    exact ⟨[],by simp [Addressable],state,more,.inl ⟨.Ok g,rfl,by simpa using here,
      by simpa using paid,direct,rfl⟩⟩
  simp only [empty,decide_false,Bool.false_eq_true,↓reduceIte] at direct ⊢
  obtain ⟨⟨answer,out,next⟩,save,xs,space,res⟩ := spec_imp_exists
    (b.remaining width here paid more missing room layout)
  refine ⟨xs,space,next,out,?_⟩
  cases answer with
  | Err reason =>
    refine .inr ⟨reason,?_,res,GrowthStop.denied res paid space⟩
    simp [save,lists.allocated,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok u =>
    obtain ⟨active,pass,contents⟩ := res
    obtain ⟨_,copy,dst,rfl,eq⟩ := spec_imp_exists (remaining_needs_spec more missing room)
    have same : out = dst := by apply alloc.vec.Vec.ext; exact contents.trans eq.symm
    subst dst
    have atHead : ∃ first, missing.val[(0#usize).val]? = some first := by
      exact ⟨_,List.getElem?_eq_getElem (by simp; omega)⟩
    obtain ⟨first,atZero⟩ := atHead
    refine .inl ⟨.Err (.Need first),?_,active,pass,?_,?_⟩
    · simp [save,lists.allocated,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok atZero]
    · simp only [copy,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        vec_index_ok atZero,spec_ok] at direct
      exact direct
    · simp only [copy,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        vec_index_ok atZero]

end Lemma.Ir.Execution
