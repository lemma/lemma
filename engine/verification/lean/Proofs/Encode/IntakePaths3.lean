module
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Parts
public import Proofs.Steps.GivenRequest
public import Proofs.Heap.Intern

/-! `path_push` and `path_of_prefix` of paths that the heap already has: the heap is not changed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Encode

open Lemma.Ir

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

end Lemma.Link.Encode
