module
public import Proofs.Query.SearchMiss
public import Proofs.Query.WitnessWrites

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open AbsStep HeapSpec Lemma.eval PlanRoom QuerySearch QueryTable eval.query.table eval.query.astep
open Lemma.Link.WorldEnsure (Fit)
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state mid : M} {prior xs : List Event} {word place dense witness entry : Usize}
    {L : LoopEnv} {look : Look} {target : outcome.Place} {more : alloc.vec.Vec outcome.Place}
    {cost : Nat}

/-- A represented dependency either closes the branch or opens its first witness.
The latter retains the cursor and the initial step that justified it. -/
theorem ChoiceHost.represented (b : ChoiceHost host m live word place dense witness)
    (strict : StrictHost host m live) (width : m.bits = Usize.numBits)
    (paid : Passed m prior) (cx : Addressable m.bits xs)
    (here : live mid (prior ++ xs)) (pass : Passed m (prior ++ xs))
    (step : SearchStep M) (h h' : heap.Heap) (mode : eval.query.astep.Mode)
    (memo : outcome.Memo) (c : Choices) (g : Gathered) (ms : alloc.vec.Vec outcome.Place)
    (seen : table.KeyTable) (cursor : Usize)
    (reads : eval.query.table.room g.reads.len = ok (.Ok ()))
    (missing : eval.query.table.room ms.len = ok (.Ok ()))
    (pool : eval.query.table.room c.pool.len = ok (.Ok ()))
    {q : outcome.Place} {k : Usize} {π : Place}
    (plainStep : concrete_step look h memo target cursor = ok (.Ok (.Need q k),h'))
    (call : step.resume state look h memo target cursor = ok (.Ok (.Need q k),mid,h'))
    {rep : eval.query.table.Rep} (found : look.reps.rep q = ok (some rep))
    (facts : LoopFacts L look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request mode look.reps)
    (env : CtxRep look.ctx h' L.c) (wf : WfCtx look.ctx h')
    (hk : Kept L.nodes L.heap0 h') (hp : PlaceRep L.nodes h' q π)
    (fit : Fit h' 0) (few : ms.val.length ≤ heapRoom) (poolSize : c.pool.val.length ≤ heapRoom)
    {fs : List QuerySearch.Frame} {lfs : List LFrame}
    (current : Live L h' memo c fs lfs)
    (extend : AfterOperation L look target h' g ms (.Need q k) (L.TB + 1 - rankAux L.B L.D fs))
    (acc : AccAt L.nodes h' L.K (Before L.K lfs) g ms seen)
    (atNode : NodeAt L lfs h memo)
    (direct : concrete_step look h memo target 0#usize = ok (.Ok (.Need q k),h'))
    (need : L.S (nodeEntries L.fixedL lfs) = .need π)
    (fresh : Memo.ofEntries (nodeEntries L.fixedL lfs) π = none)
    (cells : (h'.cells.val.length + 5) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 h'.cells.val.length * 16 < 2 ^ (m.bits - 1))
    (bytes : (3 + repLen rep) * witness.val < 2 ^ (m.bits - 1))
    (layout : ∀ ws : alloc.vec.Vec outcome.Outcome,
      ws.val.length = (witnesses L.c π (L.R π).rep L.m).length →
      ws.val ≠ [] → ChoiceRoom m.bits word place dense witness c memo ws.deref) :
    try_search_loop.body (SearchBuffer.Blanket host) step look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps target mode more look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps h state memo c g ms seen true cursor
      ⦃ SearchTurn m live prior L look target more (L.TB + 1 - rankAux L.B L.D fs)
        (ordinaryTurn look target mode more h memo c g ms seen cursor) ⦄ := by
  have limit : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨ro,run,_,known⟩ := spec_imp_exists (readReps_rep_mem_spec facts.wfe hk.2.1
    (readRepsRep_mono hk.1 facts.repsRep) hp)
  cases ok_injective (run.symm.trans found)
  obtain ⟨inside,representation,member⟩ := known rep rfl
  have frame := hp.1
  rw [← facts.nodes] at frame representation
  have room : WitRoom h' := by unfold WitRoom; unfold Fit at fit; omega
  obtain ⟨ys,cy,s,checked⟩ := strict.witnesses_checked (p := q) (ρ := π) b.outcomes width
    here pass env wf facts.raise.2.2.1 frame hk.2.2 room cells items representation mode
    (fun hm => facts.values hm lfs π current.2.2.2.1 need inside) (facts.repLen _ member) bytes
  obtain ⟨⟨result,h2,next⟩,save,eq,status⟩ := spec_imp_exists checked
  dsimp only at eq status
  subst next
  have bill := cx.append cy
  generalize same : ordinaryTurn look target mode more h memo c g ms seen cursor = original
  simp only [try_search_loop.body,↓reduceIte,reads,missing,pool,call,found,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,save,lists.allocated]
  cases result with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    exact SearchTurn.denied bill paid (by rw [← List.append_assoc]; exact status.2.1) h2 s
  | Ok ws =>
    obtain ⟨active,passed,directW,ext,valid,small,bound,hws⟩ := status
    simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,plainStep,
      Lemma_irEvalQueryAstepSearchStep.resume,found,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,witness_buffer directW,lists.allocated,
      alloc.vec.Vec.is_empty] at same
    rw [facts.nodes] at valid hws
    rw [← facts.modeEq] at hws
    have kept := hk.trans ⟨ext,valid,small⟩
    have large : Fit h2 5 := by unfold Fit at fit ⊢; omega
    have current' := live_mono ext current
    have update := accAt_mono ext acc
    have len := hws.length_eq
    simp only [alloc.vec.Vec.is_empty]
    by_cases empty : ws.length = 0
    · have nil : witnesses L.c π (L.R π).rep L.m = [] := by
        have : ws.val.length = 0 := empty
        exact List.eq_nil_of_length_eq_zero (by omega)
      have leaf : L.K lfs = .leaf .empty := by
        simp only [LoopEnv.K,kindOf,need,inside,↓reduceIte,nil]
      have terminal : (L.K lfs).IsLeaf := by rw [leaf]; trivial
      obtain ⟨⟨ready,c',memo'⟩,advance,inv⟩ := spec_imp_exists (after_leaf
        (look := look) (place := target) facts.wit facts.fixed kept current' large (by omega)
        terminal (acc_skip (fun _ => Iff.rfl) leaf update))
      simp only [empty,decide_true,↓reduceIte,advance,uncurry,bind_ok,spec_ok]
      simp only [empty,decide_true,↓reduceIte,advance,uncurry,bind_ok] at same
      exact ⟨_,bill,by rwa [← List.append_assoc],by rwa [← List.append_assoc],same.symm,inv.1,inv.2,
        extend _ _ _ _ _ _ _ _ ⟨ext.1,bound⟩ (by simp) (by omega) inv.2⟩
    have ne : ws.val ≠ [] := fun nil => empty (show ws.val.length = 0 by rw [nil]; rfl)
    have nonempty : witnesses L.c π (L.R π).rep L.m ≠ [] := by
      intro nil
      rw [nil] at len
      exact ne (List.eq_nil_of_length_eq_zero len)
    have branch : L.K lfs = .branch π (witnesses L.c π (L.R π).rep L.m) := by
      simp only [LoopEnv.K,kindOf,need,inside,↓reduceIte,nonempty]
    obtain ⟨first,new,roomPool,depth,advance⟩ := opening facts.wit facts.fixed facts.branching
      kept current' poolSize branch fresh (heapExtends_place ext hp) (ws := ws) hws update
      (look := look) (place := target) (k := k)
      (fun _ hm => .inr ⟨lfs,h,h',memo,q,atNode,direct,ext,hm⟩)
    obtain ⟨zs,cz,t,opened⟩ := b.open_checked width active passed (layout ws len ne)
      current.1 current.2.1 first new roomPool depth
    obtain ⟨⟨result,c',memo',last⟩,write,eq,history⟩ := spec_imp_exists opened
    dsimp only at eq history
    subst last
    have all := bill.append cz
    simp only [empty,decide_false,Bool.false_eq_true,↓reduceIte,SearchBuffer.Blanket.choose_first,
      write,uncurry,bind_ok]
    cases result with
    | Err reason =>
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact SearchTurn.denied all paid (by rw [← List.append_assoc,← List.append_assoc]; exact history.2.2.1) h2 t
    | Ok granted =>
      obtain ⟨valid,grant,plain,_⟩ := history
      obtain ⟨⟨c2,m2⟩,runNext,inv⟩ := spec_imp_exists advance
      cases ok_injective (runNext.symm.trans plain)
      simp only [bind_ok,spec_ok]
      simp only [empty,decide_false,Bool.false_eq_true,↓reduceIte,
        Lemma_irEvalQueryAstepSearchBuffer.choose_first,plain,uncurry,bind_ok] at same
      exact ⟨_,all,by rwa [← List.append_assoc,← List.append_assoc],
        by rwa [← List.append_assoc,← List.append_assoc],same.symm,inv.1,inv.2,
        extend _ _ _ _ _ _ _ _ ⟨ext.1,bound⟩ (by simp) (by omega) inv.2⟩

end Lemma.Ir.Execution
