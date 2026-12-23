module
public import Proofs.Query.SearchTurns

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QuerySearch QueryTable eval.query.table eval.query.astep
open Lemma.Link.WorldEnsure (Fit)
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state mid : M} {prior xs : List Event} {word place dense witness entry : Usize}
    {L : LoopEnv} {look : Look} {target : outcome.Place} {more : alloc.vec.Vec outcome.Place}
    {cost : Nat} {direct : Result (ControlFlow LState (SearchResult Unit))}

theorem SearchTurn.prepend {r : ControlFlow (SearchState M) (SearchResult M)}
    (turn : SearchTurn m live (prior ++ xs) L look target more cost direct r)
    (space : Addressable m.bits xs) (paid : Passed m prior) :
    SearchTurn m live prior L look target more cost direct r := by
  cases r with
  | done =>
    unfold SearchTurn at turn ⊢
    exact SearchEnded.prepend turn space paid
  | cont =>
    obtain ⟨ys,sy,active,pass,inv,lt⟩ := turn
    exact ⟨_,space.append sy,by rwa [← List.append_assoc],by rwa [← List.append_assoc],inv,lt⟩

theorem SearchTurn.denied {reason : storage.Stop} (space : Addressable m.bits xs)
    (paid : Passed m prior) (stop : GrowthStop m (prior ++ xs) reason)
    (h : heap.Heap) (next : M) :
    SearchTurn m live prior L look target more cost direct (.done (.Err (.Stop reason),h,more,next)) :=
  ⟨xs,space,.inr ⟨reason,rfl,stop,stop.denied paid space⟩⟩

/-- A missing dependency is inserted at most once. If the index accepts
the key but appending its place fails, the branch cannot resume. -/
theorem ChoiceHost.miss (b : ChoiceHost host m live word place dense witness)
    (merge : MergeHost host m live word entry) (width : m.bits = Usize.numBits)
    (paid : Passed m prior) (cx : Addressable m.bits xs)
    (here : live mid (prior ++ xs)) (pass : Passed m (prior ++ xs))
    (step : SearchStep M) (h h' : heap.Heap) (mode : eval.query.astep.Mode)
    (memo : outcome.Memo) (c : Choices) (g : Gathered) (ms : alloc.vec.Vec outcome.Place)
    (seen : table.KeyTable) (cursor : Usize)
    (reads : eval.query.table.room g.reads.len = ok (.Ok ()))
    (missing : eval.query.table.room ms.len = ok (.Ok ()))
    (pool : eval.query.table.room c.pool.len = ok (.Ok ()))
    {q : outcome.Place} {k : Usize} {π : Place}
    (plain : concrete_step look h memo target cursor = ok (.Ok (.Need q k),h'))
    (call : step.resume state look h memo target cursor = ok (.Ok (.Need q k),mid,h'))
    (absent : look.reps.rep q = ok none)
    (hn : WfExprs L.nodes) (hk : Kept L.nodes L.heap0 h') (hp : PlaceRep L.nodes h' q π)
    (fit : Fit h' 5) (few : ms.val.length ≤ heapRoom)
    (bounded : WitBound L) (fixed : L.fixedR.length + L.D + 2 ≤ Usize.max)
    {fs : List QuerySearch.Frame} {lfs : List LFrame}
    (current : Live L h' memo c fs lfs)
    (extend : AfterOperation L look target h' g ms (.Need q k) (L.TB + 1 - rankAux L.B L.D fs))
    (acc : AccAt L.nodes h' L.K (Before L.K lfs) g ms seen)
    (leaf : L.K lfs = .leaf (.miss π))
    (cells : (ms.val.length + 1 + 1) * 96 < 2 ^ (m.bits - 1))
    (small : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : (ms.val.length + 1) * place.val < 2 ^ (m.bits - 1)) :
    try_search_loop.body (SearchBuffer.Blanket host) step look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps target mode more look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps h state memo c g ms seen true cursor
      ⦃ SearchTurn m live prior L look target more (L.TB + 1 - rankAux L.B L.D fs)
        (ordinaryTurn look target mode more h memo c g ms seen cursor) ⦄ := by
  have limit : 4294967295 ≤ Usize.max := by scalar_tac
  have keyCount : seen.entries.val.length < ms.val.length + 1 := by
    obtain ⟨_,_,_,ps,_,_,_,_,record,_⟩ := acc
    have := seenRep_entries record
    have := record.1.length_eq
    omega
  have terminal : (L.K lfs).IsLeaf := by rw [leaf]; trivial
  have union : ∀ gs, (fun gs => Before L.K lfs gs ∨ gs = lfs) gs ↔ Before L.K lfs gs ∨ gs = lfs :=
    fun _ => Iff.rfl
  obtain ⟨⟨added,t⟩,insert,post⟩ := spec_imp_exists
    (acc_miss hn hk.2.1 union leaf hp (by omega) acc)
  obtain ⟨ys,cy,s,status⟩ := merge.mark width here pass keyCount insert
  have bill := cx.append (cy.layout cells small)
  generalize same : ordinaryTurn look target mode more h memo c g ms seen cursor = original
  simp only [ordinaryTurn,try_search_loop.body,↓reduceIte,reads,missing,pool,plain,
    Lemma_irEvalQueryAstepSearchStep.resume,absent,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irEvalTableIndexBuffer.remember,
    insert,lists.allocated] at same
  simp only [try_search_loop.body,↓reduceIte,reads,missing,pool,call,absent,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,table.IndexBuffer.Blanket.remember]
  rcases status with ⟨save,active,passed⟩ | ⟨reason,save,stop⟩
  case inr =>
    simp [save,lists.allocated,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    exact SearchTurn.denied bill paid (by rwa [← List.append_assoc]) h' s
  simp only [save,uncurry,bind_ok,lists.allocated]
  cases added with
  | false =>
    obtain ⟨⟨a,c',memo'⟩,advance,inv⟩ := spec_imp_exists (after_leaf
      (look := look) (place := target) bounded fixed hk current fit (by omega) terminal (post.1 rfl))
    simp only [Bool.false_eq_true,↓reduceIte,advance,uncurry,bind_ok,spec_ok]
    simp only [Bool.false_eq_true,↓reduceIte,advance,uncurry,bind_ok] at same
    exact ⟨_,bill,by rwa [← List.append_assoc],by rwa [← List.append_assoc],same.symm,inv.1,inv.2,
        extend _ _ _ _ _ _ _ _ ((Lemma.Size.Grew.refl h').mono (by decide)) (by simp) (by omega) inv.2⟩
  | true =>
    obtain ⟨room,keep⟩ := post.2 rfl
    obtain ⟨growth,next,result⟩ := SlotsAt.write b.places width active passed (v := ms) q (by omega)
    have total := bill.append (growth.push_layout bytes)
    rcases result with ⟨dst,write,push,ready,grant⟩ | ⟨reason,write,stop⟩
    · obtain ⟨dst',push',values⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ms q (by omega))
      cases ok_injective (push'.symm.trans push)
      obtain ⟨⟨a,c',memo'⟩,advance,inv⟩ := spec_imp_exists (after_leaf
        (look := look) (place := target) bounded fixed hk current fit
        (by rw [values]; simp; omega) terminal (keep _ values))
      simp only [↓reduceIte,write,uncurry,bind_ok,
        advance,spec_ok]
      simp only [↓reduceIte,Lemma_irPlanTypingSlot.store,push,advance,uncurry,bind_ok] at same
      exact ⟨_,total,by rwa [← List.append_assoc,← List.append_assoc],
        by rwa [← List.append_assoc,← List.append_assoc],same.symm,inv.1,inv.2,
        extend _ _ _ _ _ _ _ _ ((Lemma.Size.Grew.refl h').mono (by decide)) (by simp) (by rw [values]; simp) inv.2⟩
    · simp [write,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,spec_ok]
      exact SearchTurn.denied total paid (by rwa [← List.append_assoc,← List.append_assoc]) h' next

end Lemma.Ir.Execution
