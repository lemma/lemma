module
public import Proofs.Query.GraphFollow
public import Proofs.Query.GraphPruneHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {header flag word index edge : Usize} {bound : Nat}

/-- Each entry is an index into the already pruned graph. The row can
grow at most once per edge visited, even when every edge has the same source. -/
theorem PruneHost.out_rows (h : PruneHost host m live header flag word index edge bound)
    (g : query.graph.KeyGraph) (wf : GraphWf g) (few : g.edges.val.length ≤ bound) :
    ∀ k : Nat, ∀ (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) (i : Usize),
      i.val + k = g.edges.val.length → outs.val.length = g.nodes.val →
      (∀ (j : Nat) (row : alloc.vec.Vec Usize), outs.val[j]? = some row → row.val.length ≤ i.val) →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.KeyGraph.try_out_edges_loop1 (plan.typing.Slot.Blanket _ host)
        g.edges state outs i ⦃ r => WorldEnded m live prior id
          (query.graph.KeyGraph.try_out_edges_loop1 (Lemma_irPlanTypingSlot _) g.edges () outs i)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro outs i len count rows state prior here paid
    have done : ¬ i < alloc.vec.Vec.len g.edges := by simpa using Nat.not_lt_of_ge (le_of_eq len.symm)
    unfold query.graph.KeyGraph.try_out_edges_loop1
    conv in (loop _ ((),outs,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.try_out_edges_loop1.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro outs i len count rows state prior here paid
    have lt : i < alloc.vec.Vec.len g.edges := by
      have l : i.val < g.edges.val.length := by omega
      simpa using l
    obtain ⟨⟨x,p,y⟩,get⟩ : ∃ t, g.edges.val[i.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hx : x.val < outs.val.length := by rw [count]; exact (wf.1 _ (List.mem_of_getElem? get)).1
    obtain ⟨o,go⟩ : ∃ o, outs.val[x.val]? = some o := ⟨_,List.getElem?_eq_getElem hx⟩
    have lo := rows _ _ go
    unfold query.graph.KeyGraph.try_out_edges_loop1
    conv in (loop _ ((),outs,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [uncurry,query.graph.KeyGraph.try_out_edges_loop1.body,lt,↓reduceIte,
      vec_index_ok get,vec_index_mut_ok go,bind_ok]
    obtain ⟨xs,a,next,⟨dst,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write_bounded h.positions h.width here paid (v := o) i (by omega) h.room h.wordBytes
    case inr =>
      simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    have room := h.room
    obtain ⟨j,step,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using hj
    obtain ⟨d1,e1,w1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o i (by omega))
    rw [push,ok.injEq] at e1
    subst d1
    simp only [save,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,step,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    apply ih (outs.set x dst) j (by omega) (by simp [alloc.vec.Vec.set_val_eq,count]) _ h1 p1
    intro pos row atRow
    rw [alloc.vec.Vec.set_val_eq,List.getElem?_set] at atRow
    by_cases same : x.val = pos
    · subst pos
      simp only [hx,↓reduceIte,Option.some.injEq] at atRow
      subst row
      rw [w1,List.length_append,List.length_singleton]
      omega
    · simp only [same,↓reduceIte] at atRow
      exact le_trans (rows _ _ atRow) (by omega)

theorem PruneHost.out_edges (h : PruneHost host m live header flag word index edge bound)
    (g : query.graph.KeyGraph) (wf : GraphWf g) (nn : g.nodes.val ≤ bound)
    (ne : g.edges.val.length ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.KeyGraph.try_out_edges (plan.premises.TableBuffer.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) g state ⦃ r => WorldEnded m live prior id
        (do let outs ← query.graph.KeyGraph.out_edges g; ok (.Ok outs,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨outs,init,ho⟩ := spec_imp_exists (out_edges_loop0_spec g (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp))
  obtain ⟨dst,run,rep⟩ := spec_imp_exists (out_edges_spec g wf)
  rw [run,bind_ok]
  have direct := QueryTable.direct_copy_result (call := query.graph.KeyGraph.try_out_edges
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) g ()) run
  unfold query.graph.KeyGraph.try_out_edges at direct ⊢
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,init] at direct
  refine WorldEnded.stage paid (WorldEnded.reserve_row h.headers h.width here paid
    g.nodes (lt_of_le_of_lt (Nat.mul_le_mul_right _ nn) h.headerBytes)) rfl (by
      intros
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,init]
  rw [← direct]
  apply h.out_rows g wf ne g.edges.val.length outs 0#usize (by simp) (by simp [ho]) _ active pass
  intro j row get
  rw [ho,List.getElem?_replicate] at get
  split at get
  · cases get; simp
  · cases get

end Lemma.Ir.Execution
