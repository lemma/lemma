module
public import Proofs.Encode.IntakePaths2
public import Proofs.Steps.GivenRequest
public import Proofs.Heap.Intern

/-! `path_push` and `path_of_prefix` of paths that the heap already has: the heap is not changed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Encode

open Lemma.Ir

theorem segRep_inj {s s' : eval.heap.Seg} {g : Segment} (h : SegRep s g) (h' : SegRep s' g) :
    s = s' := by
  cases s <;> cases s' <;> cases g <;> simp only [SegRep, NatRep, WordRep] at h h' <;>
    (congr 1; apply UScalar.eq_of_val_eq; omega)

theorem pathRep_snoc_inv {heap : eval.heap.Heap} {q : Nat} {kp : Key} {g : Segment}
    (h : PathRep heap q (kp ++ [g])) : ∃ p s, heap.cells.val[q]? = some (.PathPush p s) ∧
    PathRep heap p.val kp ∧ SegRep s g := by
  generalize hk : kp ++ [g] = k at h
  cases h with
  | nil _ => simp at hk
  | @push i p s kp' g' hcell hpp hs =>
    have := List.append_inj' hk (by simp)
    obtain ⟨rfl, hg⟩ := this
    simp only [List.cons.injEq, and_true] at hg
    subst hg
    exact ⟨p, s, hcell, hpp, hs⟩

/-- `path_push` of a key that the heap has: the id of the key, and the same heap. -/
theorem path_push_known {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (p : Usize) (s : eval.heap.Seg) (kp : Key) (g : Segment)
    (hp : PathRep heap p.val kp) (hs : SegRep s g)
    (hq : ∃ q, PathRep heap q (kp ++ [g])) :
    eval.cells.path_push heap p s ⦃ r => r.2 = heap ∧
      PathRep heap r.1.val (kp ++ [g]) ⦄ := by
  unfold eval.cells.path_push eval.heap.Heap.intern
  obtain ⟨q, hq⟩ := hq
  have hcq : heap.cells.val[q]? = some (eval.heap.Cell.PathPush p s) := by
    obtain ⟨p', s', hcell, hpp, hs'⟩ := pathRep_snoc_inv hq
    have hpe : p' = p := UScalar.eq_of_val_eq (hw.inv.path p'.val p.val kp hpp hp)
    subst hpe
    have hse : s' = s := segRep_inj hs' hs
    subst hse
    exact hcell
  have hvq : eval.heap.view heap (eval.heap.Cell.PathPush p s) = ok (.PathPush p s) :=
    (view_eq_ok_iff _ _ _).mpr ⟨rfl, rfl⟩
  refine spec_bind (find_spec heap (eval.heap.Draft.PathPush p s) hw.inv.index) ?_
  intro o ho
  cases o with
  | none => exact absurd hvq (ho q _ hcq)
  | some id =>
    simp only [spec_ok]
    obtain ⟨c, hc, hv⟩ := ho
    exact ⟨trivial, (pathRep_iff_view hc hv).mpr ⟨kp, g, rfl, hp, hs⟩⟩

/-- `path_of_prefix` of the first parts of a key that the heap has: the id of the prefix, and the
same heap. -/
theorem path_of_prefix_known {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k) (count : Usize) (hc : count.val ≤ segs.val.length)
    (hpre : ∀ i ≤ count.val, ∃ q, PathRep heap q (k.take i)) :
    eval.cells.path_of_prefix heap segs count ⦃ r => r.2 = heap ∧
      PathRep heap r.1.val (k.take count.val) ⦄ := by
  unfold eval.cells.path_of_prefix eval.cells.path_of_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => count.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ count.val ∧ q.1 = heap ∧
      PathRep heap q.2.1.val (k.take q.2.2.val))
  · rintro ⟨h1, p1, i⟩ ⟨hi, rfl, hp1⟩
    simp only at hi hp1 ⊢
    unfold eval.cells.path_of_prefix_loop.body
    by_cases hlt : i < count
    · have hlt' : i.val < count.val := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      have hil : i.val < segs.val.length := by omega
      step as ⟨sg, hsg⟩
      have hik : i.val < k.length := by have := hs.length_eq; omega
      have hseg := forall₂_getElem?' hs i.val
      have hkl : k[i.val]? = some (k[i.val]'hik) := List.getElem?_eq_getElem hik
      have hsl : segs.val[i.val]? = some sg := by rw [List.getElem?_eq_getElem hil, hsg]
      rw [hsl, hkl] at hseg
      have htk : k.take (i.val + 1) = k.take i.val ++ [k[i.val]'hik] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hik]; rfl
      refine spec_bind (path_push_known h1 hw p1 sg (k.take i.val) _ hp1 hseg
        (by rw [← htk]; exact hpre _ (by omega))) ?_
      rintro ⟨p2, h2⟩ ⟨rfl, hp2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, htk]
      exact hp2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = count.val := by
        have : ¬ i.val < count.val := by simpa using hlt
        omega
      rw [this] at hp1
      exact ⟨trivial, hp1⟩
  · exact ⟨by simp, rfl, by simpa using PathRep.nil hw.1⟩

end Lemma.Link.Encode
