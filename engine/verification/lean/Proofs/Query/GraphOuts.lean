module
public import Proofs.Query.GraphPositions
public import Proofs.Heap.Slots
public import Proofs.Query.RustIdSet
public import Proofs.QueryStepFacts
public import Proofs.QueryBasic


/-! The size and membership of the outgoing edges of each node. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable
open plan.occurrences.Direct.Insts
/-! ## The out-edges -/

/-- The out-edges of each node of a graph: the indices of the edges that leave it. -/
def OutsRep (g : eval.query.graph.KeyGraph) (outs : List (alloc.vec.Vec Usize)) : Prop :=
  outs.length = g.nodes.val ∧ ∀ n es, outs[n]? = some es → ∀ e : Usize,
    e ∈ es.val ↔ ∃ ed, g.edges.val[e.val]? = some ed ∧ ed.1.val = n

def RowsBounded (g : eval.query.graph.KeyGraph) (outs : List (alloc.vec.Vec Usize)) : Prop :=
  ∀ (n : Nat) (es : alloc.vec.Vec Usize), outs[n]? = some es → es.val.length ≤ g.edges.val.length

theorem out_edges_loop0_spec (g : eval.query.graph.KeyGraph) (outs : alloc.vec.Vec (alloc.vec.Vec Usize))
    (n : Usize) (h : outs.val = List.replicate n.val (alloc.vec.Vec.new Usize))
    (hn : n.val ≤ g.nodes.val) :
    eval.query.graph.KeyGraph.try_out_edges_loop0 g.nodes outs n ⦃ r =>
      r.val = List.replicate g.nodes.val (alloc.vec.Vec.new Usize) ⦄ := by
  unfold eval.query.graph.KeyGraph.try_out_edges_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) => g.nodes.val - s.2.val)
    (inv := fun s => s.1.val = List.replicate s.2.val (alloc.vec.Vec.new Usize) ∧
      s.2.val ≤ g.nodes.val)
  · rintro ⟨o, i⟩ ⟨ho, hi⟩
    simp only at ho hi ⊢
    unfold eval.query.graph.KeyGraph.try_out_edges_loop0.body
    by_cases hc : i < g.nodes
    · simp only [hc, ↓reduceIte]
      have hlt : i.val < g.nodes.val := hc
      have hlen : o.val.length < Usize.max := by
        rw [ho, List.length_replicate]; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o (alloc.vec.Vec.new Usize) hlen)
      rw [ho1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      rw [hi2, bind_ok, spec_ok]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [ho1v, ho, hi2v]
        simp [List.replicate_succ']
      · simp only [hi2v]; scalar_tac
      · simp only [hi2v]; scalar_tac
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = g.nodes.val := by
        have : ¬ i.val < g.nodes.val := hc
        omega
      rw [← this]
      exact ho
  · exact ⟨h, hn⟩

theorem out_edges_loop1_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g)
    (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) (e : Usize) (he : e.val ≤ g.edges.val.length)
    (h : outs.val.length = g.nodes.val ∧ ∀ n es, outs.val[n]? = some es →
      es.val.length ≤ e.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < e.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n) :
    eval.query.graph.KeyGraph.try_out_edges_loop1 (Lemma_irPlanTypingSlot Usize)
      g.edges () outs e ⦃ r => ∃ dst, r = (.Ok dst,()) ∧ OutsRep g dst.val ∧ RowsBounded g dst.val ⦄ := by
  unfold eval.query.graph.KeyGraph.try_out_edges_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : Unit × alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      g.edges.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ g.edges.val.length ∧ s.2.1.val.length = g.nodes.val ∧
      ∀ n es, s.2.1.val[n]? = some es → es.val.length ≤ s.2.2.val ∧ ∀ x : Usize,
        x ∈ es.val ↔ x.val < s.2.2.val ∧ ∃ ed, g.edges.val[x.val]? = some ed ∧ ed.1.val = n)
  · rintro ⟨⟨⟩, o, i⟩ ⟨hi, hol, ho⟩
    simp only at hi hol ho ⊢
    unfold eval.query.graph.KeyGraph.try_out_edges_loop1.body
    by_cases hc : i < alloc.vec.Vec.len g.edges
    · have hil : i.val < g.edges.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨ed, hed⟩ : ∃ ed, g.edges.val[i.val]? = some ed :=
        ⟨_, List.getElem?_eq_getElem hil⟩
      rw [vec_index_ok hed, bind_ok]
      obtain ⟨x, pat, y⟩ := ed
      simp only [uncurry]
      have hx : x.val < g.nodes.val := (hw.1 _ (List.mem_of_getElem? hed)).1
      obtain ⟨es, hes⟩ : ∃ es, o.val[x.val]? = some es :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_mut_ok hes, bind_ok]
      simp only [uncurry]
      have hesl : es.val.length < Usize.max := by
        have := (ho _ _ hes).1
        scalar_tac
      obtain ⟨es1, hes1, hes1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec es i hesl)
      simp only [Lemma_irPlanTypingSlot.store,hes1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · simp [alloc.vec.Vec.set_val_eq, hol]
      · intro n es' hn
        simp only [alloc.vec.Vec.set_val_eq] at hn
        rw [List.getElem?_set] at hn
        by_cases hnx : x.val = n
        · subst hnx
          simp only [↓reduceIte] at hn
          have hxl : x.val < o.val.length := (List.getElem?_eq_some_iff.mp hes).1
          simp only [hxl, ↓reduceIte] at hn
          cases hn
          refine ⟨by rw [hes1v, hi2v]; simp; exact (ho _ _ hes).1, fun z => ?_⟩
          rw [hes1v, List.mem_append, (ho _ _ hes).2 z, List.mem_singleton, hi2v]
          constructor
          · rintro (⟨hz, ed', hed', hed'1⟩ | rfl)
            · exact ⟨by omega, ed', hed', hed'1⟩
            · exact ⟨by omega, _, hed, rfl⟩
          · rintro ⟨hz, ed', hed', hed'1⟩
            by_cases hzi : z.val = i.val
            · exact Or.inr (UScalar.eq_of_val_eq hzi)
            · exact Or.inl ⟨by omega, ed', hed', hed'1⟩
        · simp only [hnx, ↓reduceIte] at hn
          refine ⟨by rw [hi2v]; have := (ho _ _ hn).1; omega, fun z => ?_⟩
          rw [(ho _ _ hn).2 z, hi2v]
          constructor
          · rintro ⟨hz, ed', hed', hed'1⟩
            exact ⟨by omega, ed', hed', hed'1⟩
          · rintro ⟨hz, ed', hed', hed'1⟩
            refine ⟨?_, ed', hed', hed'1⟩
            by_cases hzi : z.val = i.val
            · rw [hzi, hed] at hed'
              cases hed'
              exact absurd hed'1 hnx
            · omega
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = g.edges.val.length := by
        have : ¬ i.val < g.edges.val.length := by simpa using hc
        omega
      refine ⟨o,rfl,⟨hol, fun n es hn z => ?_⟩, fun n es hn => by rw [← this]; exact (ho _ _ hn).1⟩
      rw [(ho _ _ hn).2 z]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro ⟨ed, hed, h1⟩
        exact ⟨by rw [this]; exact (List.getElem?_eq_some_iff.mp hed).1, ed, hed, h1⟩
  · exact ⟨he, h⟩

theorem bounded_out_edges_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g) :
    eval.query.graph.KeyGraph.out_edges g ⦃ outs => OutsRep g outs.val ∧ RowsBounded g outs.val ⦄ := by
  unfold eval.query.graph.KeyGraph.out_edges eval.query.graph.KeyGraph.try_out_edges
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨outs,init,ho⟩ := spec_imp_exists (out_edges_loop0_spec g (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp))
  rw [init,bind_ok]
  refine spec_bind (out_edges_loop1_spec g hw outs 0#usize (by simp) ⟨by simp [ho], ?_⟩) ?_
  · intro n es hn

    rw [ho, List.getElem?_replicate] at hn
    split at hn
    · cases hn
      refine ⟨by simp, fun x => ?_⟩
      simp
    · cases hn
  · rintro _ ⟨dst,rfl,ok⟩
    simpa only [uncurry,plan.types.copied,spec_ok] using ok


theorem out_edges_spec (g : eval.query.graph.KeyGraph) (hw : GraphWf g) :
    eval.query.graph.KeyGraph.out_edges g ⦃ outs => OutsRep g outs.val ⦄ :=
  spec_mono (bounded_out_edges_spec g hw) (fun _ h => h.1)

end Lemma.Link.QueryGraph
