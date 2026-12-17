module
public import Proofs.Heap.NumericStorage

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open TableSpec HeapSpec eval.numeric

variable {s t w : Graph} {id : Usize} {a : Node}

theorem unique_id (ix : Valid s) {a : eval.numeric.Node} {i j : Nat}
    (hi : s.nodes.val[i]? = some a) (hj : s.nodes.val[j]? = some a) : i = j := by
  obtain ⟨e,he,hv,hk⟩ := ix.complete i a hi
  obtain ⟨f,hf,hw,hl⟩ := ix.complete j a hj
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨v,hv'⟩ := List.mem_iff_getElem?.mp hf
  have eq := Result.ok_injective (hl.symm.trans hk)
  have ep := find?_of_position ix.valid hu (rfl : e.key = e.key)
  have fp := find?_of_position ix.valid hv' eq
  cases Option.some.inj (ep.symm.trans fp)
  exact hv.symm.trans hw

theorem repeated (ix : Valid s) {id : Usize} {a : eval.numeric.Node}
    (pos : s.nodes.val[id.val]? = some a) : s.intern a = ok (id,s) := by
  have mem := List.mem_of_getElem? pos
  obtain ⟨⟨j,t⟩,call,_,alt⟩ := spec_imp_exists (intern s a ix (fun absent => absurd mem absent))
  rcases alt with ⟨eq,hj⟩ | ⟨absent,_⟩
  · have same := UScalar.eq_of_val_eq (i := j) (j := id) (unique_id ix hj pos)
    change t = s at eq
    rwa [same,eq] at call
  · exact absurd mem absent

/-- A successful write proves room when the operation was absent. A hit needs
no additional slot, even when the index is full. -/
theorem intern_return (ix : Valid s) (call : s.intern a = ok (id,t)) :
    Valid t ∧ s.nodes.val <+: t.nodes.val ∧ t.nodes.val[id.val]? = some a := by
  have room : a ∉ s.nodes.val → s.nodes.val.length + 1 ≤ Usize.max := by
    intro absent
    obtain ⟨k,hk,_⟩ := spec_imp_exists (key_spec a)
    obtain ⟨o,ho,post⟩ := spec_imp_exists (ix.lookup key_inj hk)
    cases o with
    | some j => exact (absent (List.mem_of_getElem? post)).elim
    | none =>
      simp only [Graph.intern,hk,ho,bind_ok] at call
      cases ins : s.index.insert k s.nodes.len with
      | ret pair =>
        obtain ⟨b,table⟩ := pair
        simp only [ins,bind_ok,uncurry,alloc.vec.Vec.push] at call
        split at call
        · scalar_tac
        · simp at call
      | vis | div => simp [ins] at call
  have post := intern s a ix room
  rw [call,spec_ok] at post
  refine ⟨post.1,?_⟩
  rcases post.2 with ⟨eq,pos⟩ | ⟨_,added,atId⟩
  · change t = s at eq
    subst t
    exact ⟨List.prefix_refl _,pos⟩
  · change t.nodes.val = _ at added
    change id.val = _ at atId
    rw [added,atId]
    exact ⟨⟨[a],rfl⟩,by simp⟩

theorem record_reuse (ix : Valid s) (call : s.record a = ok (id,t)) :
    Valid t ∧ s.nodes.val <+: t.nodes.val ∧
      ∀ w : Graph, Valid w → t.nodes.val <+: w.nodes.val → w.record a = ok (id,w) := by
  have keep (run : s.intern a = ok (id,t))
      (same : ∀ w : Graph, s.nodes.val <+: w.nodes.val → w.record a = w.intern a) :
      Valid t ∧ s.nodes.val <+: t.nodes.val ∧
        ∀ w : Graph, Valid w → t.nodes.val <+: w.nodes.val → w.record a = ok (id,w) := by
    obtain ⟨valid,pre,pos⟩ := intern_return ix run
    refine ⟨valid,pre,fun w hw later => ?_⟩
    rw [same w (pre.trans later)]
    exact repeated hw (prefix_getElem? later pos)
  cases a with
  | Leaf => exact keep call (fun _ _ => rfl)
  | Power i n =>
    simp only [Graph.record,massert] at call
    split at call
    · simp only [bind_ok] at call
      apply keep call
      intro w ext
      have := ext.length_le
      simp only [Graph.record,massert,ite_eq_left (show i < w.nodes.len by scalar_tac),bind_ok]
    · simp at call
  | Binary op i j =>
    simp only [Graph.record,massert] at call
    split_ifs at call <;> simp at call
    apply keep call
    intro w ext
    have := ext.length_le
    simp only [Graph.record,massert,ite_eq_left (show i < w.nodes.len by scalar_tac),
      ite_eq_left (show j < w.nodes.len by scalar_tac),bind_ok]
  | Unary op i =>
    have inside : i.val < s.nodes.val.length := by
      by_contra outside
      simp [Graph.record,Graph.inverse,Graph.node,alloc.vec.Vec.index_slice_index,
        alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_gt outside)] at call
    have atI := List.getElem?_eq_getElem inside
    have fixed : ∀ w : Graph, s.nodes.val <+: w.nodes.val → w.inverse op i = s.inverse op i := by
      intro w pre
      rw [Graph.inverse,Graph.inverse,read atI,read (prefix_getElem? pre atI)]
    cases inv : s.inverse op i with
    | ret out =>
      cases out with
      | none =>
        apply keep (by simpa only [Graph.record,inv,bind_ok] using call)
        intro w pre
        simp [Graph.record,fixed w pre,inv]
      | some original =>
        simp only [Graph.record,inv,bind_ok] at call
        cases Result.ok_injective call
        exact ⟨ix,List.prefix_refl _,fun w _ pre => by simp [Graph.record,fixed w pre,inv]⟩
    | vis | div => simp [Graph.record,inv] at call

end Lemma.Link.NumericStorage
