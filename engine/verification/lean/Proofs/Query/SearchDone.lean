module
public import Proofs.Query.SearchMiss
public import Proofs.Query.SearchGatherWrites

@[expose] public section

open Classical Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QuerySearch QueryTable eval.query.table eval.query.astep
open Lemma.Link.WorldEnsure (Fit)
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state mid : M} {prior xs : List Event} {word place dense witness entry : Usize}
    {L : LoopEnv} {look : Look} {target : outcome.Place} {more : alloc.vec.Vec outcome.Place}
    {cost : Nat}

open Lemma.Link.WorldEnsure (from_halt)

/-- Completed leaves contribute their reads and outcome before advancing the cursor. -/
theorem ChoiceHost.completed (b : ChoiceHost host m live word place dense witness)
    (merge : MergeHost host m live word entry) (width : m.bits = Usize.numBits)
    (paid : Passed m prior) (cx : Addressable m.bits xs)
    (here : live mid (prior ++ xs)) (pass : Passed m (prior ++ xs))
    (step : SearchStep M) (h h' : heap.Heap) (mode : eval.query.astep.Mode)
    (memo : outcome.Memo) (c : Choices) (g : Gathered) (ms : alloc.vec.Vec outcome.Place)
    (seen : table.KeyTable) (cursor : Usize)
    (reads : eval.query.table.room g.reads.len = ok (.Ok ()))
    (missing : eval.query.table.room ms.len = ok (.Ok ()))
    (pool : eval.query.table.room c.pool.len = ok (.Ok ()))
    {v : alloc.vec.Vec outcome.Place} {o : outcome.Outcome} {O : Outcome} {rs : List Place}
    (plainStep : concrete_step look h memo target cursor = ok (.Ok (.Done v o),h'))
    (call : step.resume state look h memo target cursor = ok (.Ok (.Done v o),mid,h'))
    (hn : WfExprs L.nodes) (hk : Kept L.nodes L.heap0 h')
    (hr : List.Forall₂ (PlaceRep L.nodes h') v.deref.val rs) (ho : OutcomeRep L.nodes h' o O)
    (fit : Fit h' 5) (few : ms.val.length ≤ heapRoom)
    (bounded : WitBound L) (fixed : L.fixedR.length + L.D + 2 ≤ Usize.max)
    {fs : List QuerySearch.Frame} {lfs : List LFrame}
    (current : Live L h' memo c fs lfs)
    (extend : AfterOperation L look target h' g ms (.Done v o) (L.TB + 1 - rankAux L.B L.D fs))
    (acc : AccAt L.nodes h' L.K (Before L.K lfs) g ms seen)
    (leaf : L.K lfs = .leaf (.done rs O))
    {bound : Nat} (size : h'.cells.val.length ≤ bound)
    (space : ∀ a prev any, GatheredRep L.nodes h' g a prev any → a.size + 1 ≤ bound)
    (count : g.reads.val.length + rs.dedup.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (small : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    try_search_loop.body (SearchBuffer.Blanket host) step look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps target mode more look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps h state memo c g ms seen true cursor
      ⦃ SearchTurn m live prior L look target more (L.TB + 1 - rankAux L.B L.D fs)
        (ordinaryTurn look target mode more h memo c g ms seen cursor) ⦄ := by
  have limit : 4294967295 ≤ Usize.max := by scalar_tac
  have terminal : (L.K lfs).IsLeaf := by rw [leaf]; trivial
  have union : ∀ gs, (fun gs => Before L.K lfs gs ∨ gs = lfs) gs ↔ Before L.K lfs gs ∨ gs = lfs :=
    fun _ => Iff.rfl
  have copy := acc
  obtain ⟨a,prev,any,_,hg,_⟩ := copy
  have len := hg.2.1.1.length_eq
  obtain ⟨ys,cy,s,status⟩ := merge.gather_add_prefix b.places width here pass hn hk.2.1 hg hr ho
    size (space _ _ _ hg) (by
      intro i _
      exact lt_of_le_of_lt (length_readsAdd_take hg.2.1.2.1 rs i)
        (lt_of_le_of_lt (length_readsAdd_distinct hg.2.1.2.1 rs) (by omega))) room cells small bytes
  have bill := cx.append cy
  generalize same : ordinaryTurn look target mode more h memo c g ms seen cursor = original
  simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,plainStep,
    Lemma_irEvalQueryAstepSearchStep.resume,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma_irEvalQueryAstepSearchBuffer.collect_leaf,Std.bind_assoc,lists.allocated] at same
  have complete (replay : (do
      let dst ← Gathered.add g h' v.deref o
      let (active,c',memo') ← Choices.advance c memo
      ok (cont (h',(),memo',c',dst,ms,seen,active,0#usize))) = original) : (do
      let (r,t,dst) ← SearchBuffer.Blanket.collect_leaf host mid g h' v.deref o
      let result ← lists.allocated r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch result
      match cf with
      | .Continue _ =>
        let (active,c',memo') ← Choices.advance c memo
        ok (cont (h',t,memo',c',dst,ms,seen,active,0#usize))
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Gathered (core.convert.FromSame Halt) residual
        ok (done (err,h',more,t)))
      ⦃ SearchTurn m live prior L look target more (L.TB + 1 - rankAux L.B L.D fs)
        original ⦄ := by
    rcases status with ⟨dst,save,active,passed,direct⟩ | ⟨reason,discard,save,stop⟩
    · obtain ⟨dst',plain,post⟩ := spec_imp_exists (acc_done hn hk.2.1 union leaf hr ho fit
        (by omega) acc)
      have count := (Lemma.Size.eval_query_astep_Gathered_add g h' v.deref o).out direct
      rw [show v.deref.val = v.val by simp [alloc.vec.Vec.deref]] at count
      cases ok_injective (plain.symm.trans direct)
      obtain ⟨⟨ready,c',memo'⟩,advance,inv⟩ := spec_imp_exists (after_leaf
        (look := look) (place := target) bounded fixed hk current fit (by omega) terminal post)
      simp only [SearchBuffer.Blanket.collect_leaf,save,uncurry,bind_ok,lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,advance,spec_ok]
      simp only [direct,bind_ok,advance,uncurry] at replay
      exact ⟨_,bill,by rwa [← List.append_assoc],by rwa [← List.append_assoc],replay.symm,inv.1,inv.2,
        extend _ _ _ _ _ _ _ _ ((Lemma.Size.Grew.refl h').mono (by decide)) count (by omega) inv.2⟩
    · simp [SearchBuffer.Blanket.collect_leaf,save,lists.allocated,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact SearchTurn.denied bill paid (by rwa [← List.append_assoc]) h' s
  simp only [try_search_loop.body,↓reduceIte,reads,missing,pool,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | Violation => exact complete same
  | Val x =>
    cases ho with
    | val hv =>
      obtain ⟨n,test,hn⟩ := spec_imp_exists (Lists.list_len_spec h' x _ hv)
      simp only [test,bind_ok] at same ⊢
      cases n with
      | none => exact complete same
      | some n =>
        obtain ⟨r,testRoom,result⟩ := spec_imp_exists (table_step_room_spec n)
        simp only [testRoom,bind_ok] at same ⊢
        cases r with
        | Ok => simp only [bind_ok] at same ⊢; exact complete same
        | Err reason =>
          simp only [bind_ok, from_halt, spec_ok] at same ⊢
          subst result
          exact ⟨xs,cx,.inl ⟨here,pass,same.symm,fun _ eq => (nomatch eq),hk,rfl⟩⟩

end Lemma.Ir.Execution
