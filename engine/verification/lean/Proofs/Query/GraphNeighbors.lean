module
public import Proofs.Query.RustGraphFinish
public import Proofs.Query.GraphWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {bound : Nat}

/-- The first store adds the destination to the outgoing row. Its payment
remains in the history if the reverse row cannot grow. -/
theorem SlotsAt.graph_neighbors (slots : SlotsAt Usize host m live stride)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (b : GraphBuilder) (ht : GraphTables b) (few : b.edges.val.length ≤ bound) :
    ∀ k : Nat, ∀ (outs ins : alloc.vec.Vec (alloc.vec.Vec Usize)) (i : Usize),
      i.val + k = b.edges.val.length →
      AdjOf b.edges.val true outs.val b.nodes.val i.val →
      AdjOf b.edges.val false ins.val b.nodes.val i.val →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      GraphBuilder.try_neighbors_loop (plan.typing.Slot.Blanket _ host) b outs ins state i ⦃ r =>
        WorldEnded m live prior id
          (GraphBuilder.try_neighbors_loop (Lemma_irPlanTypingSlot _) b outs ins () i)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro outs ins i len ho hi state prior here paid
    have done : ¬ i < alloc.vec.Vec.len b.edges := by
      intro lt
      have := vec_len_lt _ _ lt
      omega
    unfold GraphBuilder.try_neighbors_loop
    conv in (loop _ (_,_,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [GraphBuilder.try_neighbors_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro outs ins i len ho hi state prior here paid
    have lt : i < alloc.vec.Vec.len b.edges := by
      have := alloc.vec.Vec.len_val b.edges
      simp only [alloc.vec.Vec.length] at this
      scalar_tac
    obtain ⟨⟨x,p,y⟩,get⟩ : ∃ t, b.edges.val[i.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hx,_,hy⟩ := ht.edges_lt _ (List.mem_of_getElem? get)
    dsimp only at hx hy
    obtain ⟨o,go⟩ : ∃ o, outs.val[x.val]? = some o :=
      ⟨_,List.getElem?_eq_getElem (by rw [ho.1]; exact hx)⟩
    obtain ⟨v,gi⟩ : ∃ v, ins.val[y.val]? = some v :=
      ⟨_,List.getElem?_eq_getElem (by rw [hi.1]; exact hy)⟩
    have lo := (ho.2 _ _ go).1
    have li := (hi.2 _ _ gi).1
    unfold GraphBuilder.try_neighbors_loop
    conv in (loop _ (_,_,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [uncurry,GraphBuilder.try_neighbors_loop.body,lt,↓reduceIte,vec_index_ok get,
      vec_index_mut_ok go,vec_index_mut_ok gi,bind_ok]
    obtain ⟨xs,a,next,⟨dst,save,push,h1,p1⟩ | ⟨reason,save,stop⟩⟩ :=
      slots.write_bounded width here paid (v := o) y (by omega) room bytes
    case inr =>
      simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    simp only [save,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Lemma_irPlanTypingSlot.store,push]
    refine WorldEnded.after_writes a paid ?_
    obtain ⟨ys,c,last,⟨src,save2,push2,h2,p2⟩ | ⟨reason,save2,stop⟩⟩ :=
      slots.write_bounded width h1 p1 (v := v) x (by omega) room bytes
    case inr =>
      simp only [save2,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 c stop rfl
    obtain ⟨j,step,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using hj
    obtain ⟨d1,e1,w1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o y (by omega))
    obtain ⟨d2,e2,w2⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x (by omega))
    rw [push,ok.injEq] at e1
    rw [push2,ok.injEq] at e2
    subst d1 d2
    simp only [save2,push2,uncurry,bind_ok,step]
    refine WorldEnded.after_writes c p1 ?_
    apply ih (outs.set x dst) (ins.set y src) j (by omega) _ _ h2 p2
    · rw [alloc.vec.Vec.set_val_eq,jv]
      exact adjOf_push ho get (by simp) go w1
    · rw [alloc.vec.Vec.set_val_eq,jv]
      exact adjOf_push hi get (by simp) gi w2

end Lemma.Ir.Execution
