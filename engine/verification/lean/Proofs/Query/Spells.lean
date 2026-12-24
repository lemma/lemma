module
public import Proofs.Query.GraphFollow

/-! `KeyGraph::spells` of `engine/src/core/eval/query/graph.rs`: on a graph whose edges and ends
are between its nodes and whose nodes leave two indices free, it returns, and it returns `true`
exactly when the graph spells the key of the parts it is given (`spells_spec`). It is composed from
the theorems of the four functions it calls: `out_edges_spec`, `start_spec`, `follow_spec` and
`ends_in_spec`. The first premise holds of both graphs that `query` returns (`QueryGood`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable
open plan.occurrences.Direct.Insts

/-- **The loop of `KeyGraph::spells`**: from the nodes reached along the empty key, the nodes
reached along the key of the parts. -/
theorem spells_loop_spec {kg : eval.query.graph.KeyGraph} (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max) (segs : Slice eval.heap.Seg) {κ : Key}
    (hs : List.Forall₂ SegRep segs.val κ) (outs : alloc.vec.Vec (alloc.vec.Vec Usize))
    (ho : OutsRep kg outs.val) (start : eval.query.table.IdSet)
    (hstart : NodeSet kg start (Reached kg [])) :
    eval.query.graph.KeyGraph.spells_loop kg segs outs start 0#usize ⦃ r =>
      NodeSet kg r (Reached kg κ) ⦄ := by
  have hlen : segs.val.length = κ.length := hs.length_eq
  have hsl : segs.val.length ≤ Usize.max := Slice.length_ineq segs
  unfold eval.query.graph.KeyGraph.spells_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.table.IdSet × Usize) => segs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ segs.val.length ∧
      NodeSet kg q.1 (Reached kg (κ.take q.2.val)))
  · rintro ⟨cur, i⟩ ⟨hi, hcur⟩
    simp only at hi hcur ⊢
    unfold eval.query.graph.KeyGraph.spells_loop.body
    by_cases hc : i < Slice.len segs
    · have hil : i.val < segs.val.length := (slice_len_lt segs i).mp hc
      have hiκ : i.val < κ.length := by omega
      simp only [hc, ↓reduceIte]
      have hsg : segs.val[i.val]? = some segs.val[i.val] := List.getElem?_eq_getElem hil
      rw [slice_index_ok hsg, bind_ok]
      have hrep : SegRep segs.val[i.val] κ[i.val] :=
        (List.forall₂_iff_get.mp hs).2 i.val hil hiκ
      have houts : OutsRep kg (alloc.vec.Vec.deref outs).val := by
        simpa [alloc.vec.Vec.deref] using ho
      refine spec_bind (follow_spec hwg hroom hrep _ houts cur hcur) ?_
      intro next hnext
      obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have hkey : κ.take i2.val = κ.take i.val ++ [κ[i.val]] := by
        rw [hi2v, List.take_succ_eq_append_getElem hiκ]
      obtain ⟨ys, h1, h2, h3⟩ := hnext
      refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
      rw [hkey, reached_snoc hwg]
    · simp only [hc, ↓reduceIte, spec_ok]
      have hie : i.val = segs.val.length := by
        have : ¬ i.val < segs.val.length := fun h => hc ((slice_len_lt segs i).mpr h)
        omega
      have hk : κ.take i.val = κ := by rw [hie, hlen, List.take_length]
      rw [hk] at hcur
      exact hcur
  · refine ⟨by simp, ?_⟩
    simpa using hstart

/-- **`KeyGraph::spells`**: whether the graph spells the key of the parts. -/
theorem spells_spec (kg : eval.query.graph.KeyGraph) (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max) (segs : Slice eval.heap.Seg) {κ : Key}
    (hs : List.Forall₂ SegRep segs.val κ) :
    eval.query.graph.KeyGraph.spells kg segs ⦃ b =>
      (b = true ↔ (decodeGraph kg).Spells κ) ⦄ := by
  unfold eval.query.graph.KeyGraph.spells
  refine spec_bind (out_edges_spec kg hwg) ?_
  intro outs houts
  refine spec_bind (start_spec kg hroom) ?_
  intro st hst
  refine spec_bind (spells_loop_spec hwg hroom segs hs outs houts st hst) ?_
  intro cur hcur
  refine spec_mono (ends_in_spec kg hcur) ?_
  intro b hb
  rw [hb, spells_iff_walk]
  constructor
  · rintro ⟨n, hn, hw', -⟩
    exact ⟨n.val, hw', by simp only [decodeGraph, List.mem_map]; exact ⟨n, hn, rfl⟩⟩
  · rintro ⟨z, hwz, hz⟩
    simp only [decodeGraph, List.mem_map] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    exact ⟨n, hn, hwz, hwg.2 n hn⟩

end Lemma.Link.QueryGraph
