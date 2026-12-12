module
public import Proofs.Query.RustGraphKnownState

/-! Re-inserting a chain already in a builder only looks up existing entries. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryGraph

/-- Number the nodes of the represented run in forward order. The reverse
builder loop can then look up each predecessor at its original index. -/
theorem suffix_nodes {G : KeyGraph} {S : Nat → Prop} {x z : Nat} {ps : List SegPat}
    (path : SuffixPath G S x ps z) :
    ∃ f : Nat → Nat, f 0 = x ∧ f ps.length = z ∧
      ∀ i (hi : i < ps.length), S (f i) ∧ (f i, ps[i], f (i+1)) ∈ G.edges := by
  induction path with
  | stop => exact ⟨fun _ => _, rfl, rfl, by simp⟩
  | @step y next z p ps suf edge tail ih =>
    obtain ⟨f, start, stop, steps⟩ := ih
    refine ⟨fun i => match i with | 0 => y | j+1 => f j, rfl, stop, ?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨suf, by simpa [start] using edge⟩
    | succ i => exact steps i (by simpa using hi)

theorem run_nodes {G : KeyGraph} {S : Nat → Prop} {x z : Nat} {ps : List SegPat}
    (run : Run G S x ps z) :
    ∃ f : Nat → Nat, f 0 = x ∧ f ps.length = z ∧
      ∀ i (hi : i < ps.length), (0 < i → S (f i)) ∧ (f i, ps[i], f (i+1)) ∈ G.edges := by
  obtain ⟨p, y, tail, edge, path, rfl⟩ := run
  obtain ⟨f, start, stop, steps⟩ := suffix_nodes path
  refine ⟨fun i => match i with | 0 => x | j+1 => f j, rfl, stop, ?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨by simp, by simpa [start] using edge⟩
  | succ i =>
    obtain ⟨suf, e⟩ := steps i (by simpa using hi)
    exact ⟨fun _ => suf, e⟩

theorem chain_to_hit {b : eval.query.graph.GraphBuilder} {A : Built} (rep : BuilderRep b A)
    (fr dst : Usize) (segs : Slice eval.heap.Seg) (k : Key) (parts : List.Forall₂ SegRep segs.val k)
    (used : (fr.val, k.map SegPat.ofSegment, dst.val) ∈ A.runs) :
    eval.query.graph.GraphBuilder.chain_to b fr segs dst = ok b := by
  have tables := builderRep_tables rep
  have run := (rep.runs _ (rep.runs_lt _ used).2.2.1 _ _).mpr used
  obtain ⟨f, start, stop, steps⟩ := run_nodes run
  dsimp only at start
  rw [List.length_map] at stop
  have path (i : Nat) (hi : i < k.length) :
      (0 < i → IsSuffix b (f i)) ∧
        (f i, SegPat.ofSegment k[i], f (i+1)) ∈ (builderGraph b).edges := by
    obtain ⟨suffix, edge⟩ := steps i (by simpa using hi)
    refine ⟨suffix, ?_⟩
    convert edge using 1
    congr 2
    rw [List.getElem_map]
  have read (i : Usize) (hi : i.val < k.length) :
      ∃ s p, Slice.index_usize segs i = ok s ∧ eval.query.graph.of_segment s = ok p ∧
        decodeSegPat p = SegPat.ofSegment k[i.val] := by
    have si : i.val < segs.val.length := by rw [parts.length_eq]; exact hi
    obtain ⟨p, e, eq⟩ := spec_imp_exists (of_segment_spec ((List.forall₂_iff_get.mp parts).2 i.val si hi))
    exact ⟨_, p, slice_index_ok (List.getElem?_eq_getElem si), e, eq⟩
  have pos : 0 < k.length := by
    have ne := run_ne_nil run
    by_contra! h
    simp [List.eq_nil_of_length_eq_zero (by omega : k.length = 0)] at ne
  have len := parts.length_eq
  have loopHit (i cur : Usize) (hi : i.val < k.length) (hc : cur.val = f (i.val+1)) :
      eval.query.graph.GraphBuilder.chain_to_loop b segs cur i ⦃ r => r.1 = b ∧ r.2.val = f 1 ⦄ := by
    unfold eval.query.graph.GraphBuilder.chain_to_loop
    apply loop.spec_decr_nat (measure := fun q : eval.query.graph.GraphBuilder × Usize × Usize => q.2.2.val)
      (inv := fun q => q.1 = b ∧ q.2.2.val < k.length ∧ q.2.1.val = f (q.2.2.val+1))
    · rintro ⟨gb, atN, j⟩ ⟨eq, jl, atEq⟩
      dsimp only at eq jl atEq ⊢
      subst gb
      unfold eval.query.graph.GraphBuilder.chain_to_loop.body
      by_cases positive : j > 0#usize
      · simp only [positive, ↓reduceIte]
        obtain ⟨s, p, se, pe, dp⟩ := read j jl
        obtain ⟨sf, edge⟩ := path j.val jl
        obtain ⟨a, ix, key⟩ := sf (by scalar_tac)
        obtain ⟨-, -, q, iq, out⟩ := rep.suffix a ix _ key
        obtain ⟨lab, next⟩ := (out _ _).mp edge
        have same : q = p := decodeSegPat_inj (lab.symm.trans dp.symm)
        subst q
        obtain ⟨idx, pat, idxEq⟩ := pat_hit tables iq
        let keyU := (eval.query.graph.NODE_SUFFIX, atN, idx)
        have keyEq : keyGet b.keys keyU.1.val keyU.2.1.val keyU.2.2.val = some (f j.val) := by
          simpa [keyU, eval.query.graph.NODE_SUFFIX, atEq, next, idxEq] using key
        obtain ⟨o, get, eq⟩ := spec_imp_exists (get_spec b.keys keyU rep.keys)
        rw [keyEq] at eq
        cases o with
        | none => cases eq
        | some before =>
          have beforeEq : before.val = f j.val := Option.some.inj eq
          have node : eval.query.graph.GraphBuilder.node b keyU = ok (before, b) := by
            simp [eval.query.graph.GraphBuilder.node, get]
          have hit := edge_hit tables before atN p (by simpa [beforeEq, atEq, dp] using edge)
          obtain ⟨j', sub, num⟩ := usize_sub_ok (x := j) (y := 1#usize) (by scalar_tac)
          dsimp only [keyU] at node
          simp only [se, pe, pat, bind_ok, Std.uncurry_apply_pair, node, hit, sub, spec_ok]
          have jv : j'.val + 1 = j.val := by simp at num; scalar_tac
          exact ⟨⟨trivial, by omega, by rw [jv]; exact beforeEq⟩, by omega⟩
      · have zero : j.val = 0 := by scalar_tac
        simp [positive, atEq, zero]
    · exact ⟨rfl, hi, hc⟩
  have notEmpty : segs.val ≠ [] := fun h => by rw [h] at len; exact (by omega : ¬ 0 = k.length) len
  unfold eval.query.graph.GraphBuilder.chain_to
  simp only [core.slice.Slice.is_empty, bind_ok]
  rw [(massert_ok _).mpr (by simpa [Slice.length] using notEmpty), bind_ok]
  obtain ⟨j, sub, num⟩ := usize_sub_ok (x := Slice.len segs) (y := 1#usize) (by simp; omega)
  have jv : j.val + 1 = k.length := by simp at num; omega
  obtain ⟨⟨gb, atN⟩, loopEq, same, atEq⟩ := spec_imp_exists (loopHit j dst (by omega) (by rw [jv, stop]))
  dsimp only at same atEq
  subst gb
  obtain ⟨s, p, se, pe, dp⟩ := read 0#usize pos
  have hit := edge_hit tables fr atN p (by rw [atEq, dp, ← start]; exact (path 0 pos).2)
  simp [sub, loopEq, se, pe, hit]

end Lemma.Link.QueryGraphKnown
