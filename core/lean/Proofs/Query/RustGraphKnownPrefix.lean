module
public import Proofs.Machine.BytesPathStores
public import Proofs.Steps.ListsFound
public import Proofs.Encode.IntakeKey
public import Proofs.Query.RustCanonPath

/-! A prefix of a represented factor path is already interned. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir

theorem path_push_hit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : Usize} {sg : eval.heap.Seg} {k : Key} {g : Segment}
    (hp : PathRep heap p.val k) (hs : SegRep sg g) {j : Nat} (hj : PathRep heap j (k ++ [g])) :
    eval.cells.path_push heap p sg ⦃ r => r.2 = heap ∧ PathRep heap r.1.val (k ++ [g]) ⦄ := by
  unfold eval.cells.path_push
  apply spec_mono (Lists.intern_found heap (.PathPush p sg) hw ?_)
  · rintro ⟨id, h⟩ ⟨rfl, c, hc, hv⟩
    exact ⟨rfl, (pathRep_iff_view hc hv).mpr ⟨k, g, rfl, hp, hs⟩⟩
  · generalize eq : k ++ [g] = kk at hj
    cases hj with
    | nil => simp at eq
    | @push _ p' s' k' g' hc hp' hs' =>
      obtain ⟨hk, hg⟩ := List.append_inj' eq rfl
      simp only [List.cons.injEq, and_true] at hg
      subst hk hg
      obtain rfl : p' = p := UScalar.eq_of_val_eq (hw.2.2.1 _ _ _ hp' hp)
      obtain rfl := seg_ext hs' hs
      exact ⟨_, _, hc, (view_eq_ok_iff _ _ _).mpr (by simp [CellDraft])⟩

theorem path_of_prefix_hit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k) {path : Nat} (hp : PathRep heap path k)
    (count : Usize) (hc : count.val ≤ k.length) :
    eval.cells.path_of_prefix heap segs count ⦃ r => r.2 = heap ∧
      PathRep heap r.1.val (k.take count.val) ⦄ := by
  unfold eval.cells.path_of_prefix eval.cells.path_of_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => count.val - q.2.2.val)
    (inv := fun q => q.1 = heap ∧ q.2.2.val ≤ count.val ∧ PathRep heap q.2.1.val (k.take q.2.2.val))
  · rintro ⟨h, p, i⟩ ⟨rfl, hi, hpr⟩
    dsimp only at hi hpr ⊢
    unfold eval.cells.path_of_prefix_loop.body
    by_cases hlt : i < count
    · simp only [hlt, ↓reduceIte]
      have lt : i.val < count.val := hlt
      have hiK : i.val < k.length := by omega
      have hiS : i.val < segs.val.length := hs.length_eq.symm ▸ hiK
      step as ⟨sg, hsg⟩
      have hrep := QueryCanon.forall₂_get hs i.val hiS
      rw [← hsg] at hrep
      obtain ⟨j, hj⟩ := Encode.pathRep_prefixes hp (i.val + 1) (by omega)
      have next : k.take (i.val + 1) = k.take i.val ++ [k[i.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hiK]; rfl
      rw [next] at hj
      refine spec_bind (path_push_hit hw hpr hrep hj) ?_
      rintro ⟨p', h'⟩ ⟨rfl, hpr'⟩
      step as ⟨i', hi'⟩
      exact ⟨by omega, by rw [hi', next]; exact hpr', by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have eq : i.val = count.val := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      exact ⟨trivial, eq ▸ hpr⟩
  · exact ⟨rfl, Nat.zero_le _, by simpa using PathRep.nil hw.1⟩

/-- When the normalized key is already held, every intern in normalization is a hit. -/
theorem zero_to_one_hit {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    {j : Nat} (held : PathRep heap j (k.map QueryCanon.zeroToOne)) :
    eval.query.canon.zero_to_one heap path ⦃ r => r.2 = heap ∧
      PathRep heap r.1.val (k.map QueryCanon.zeroToOne) ∧
      ∃ v : Slice eval.heap.Seg, List.Forall₂ SegRep v.val (k.map QueryCanon.zeroToOne) ∧
        Machine.GlobalBytes.PathBuilt heap v r.1 heap ⦄ := by
  unfold eval.query.canon.zero_to_one
  refine spec_bind (Encode.path_segments_spec heap hw path k hp) ?_
  rintro segs ⟨hs, -⟩
  refine spec_bind (QueryCanon.zero_to_one_segments segs k hs) ?_
  intro normalized hn
  let s := alloc.vec.Vec.deref normalized
  have rep : List.Forall₂ SegRep s.val (k.map QueryCanon.zeroToOne) := by simpa [s, alloc.vec.Vec.deref] using hn
  have len : (Slice.len s).val = (k.map QueryCanon.zeroToOne).length := rep.length_eq
  change eval.cells.path_of_prefix heap s (Slice.len s) ⦃ _ ⦄
  obtain ⟨⟨id,last⟩,call,same,pathRep⟩ := spec_imp_exists (path_of_prefix_hit hw s _ rep held _ len.le)
  change last = heap at same
  subst last
  rw [call,spec_ok]
  exact ⟨rfl,by simpa only [len, List.take_length] using pathRep,
    s,rep,Machine.GlobalBytes.pathBuiltWith (h := heap) (segs := s) call (.inr rfl)⟩

end Lemma.Link.QueryGraphKnown
