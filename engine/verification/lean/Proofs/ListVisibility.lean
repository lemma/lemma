module
public import Proofs.ListEdges

/-! The planner checks outgoing edges only at marked definitions, by the index of the definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

def VisibleMissing (P : Program) (A : Annotations)
    (edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (sites : alloc.vec.Vec Bool) (d l : Nat) : Prop :=
  ∃ i v, edges.val[i]? = some v ∧ sites.val[i]? = some true ∧ MissingOn P A i v.val d l

/-- The pair is found at the first marked definition, by index, that has an edge with a missing
list, and at the first such edge. -/
def FirstVisible (P : Program) (A : Annotations)
    (edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (sites : alloc.vec.Vec Bool) (d l : Nat) : Prop :=
  ∃ k v, edges.val[k]? = some v ∧ sites.val[k]? = some true ∧ FirstOn P A k v.val d l ∧
    ∀ j < k, ∀ w, edges.val[j]? = some w → sites.val[j]? = some true →
      ∀ d' l', ¬MissingOn P A j w.val d' l'

theorem visible_missing_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (env : ListCheck ctx P A) (edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (sites : alloc.vec.Vec Bool) (len : sites.val.length = edges.val.length)
    (valid : ∀ i v, edges.val[i]? = some v → ∀ x ∈ v.val, EdgeOk P A i x) :
    plan.input_lists.check_parents ctx (alloc.vec.Vec.deref edges)
      (alloc.vec.Vec.deref sites) ⦃ r => match r with
        | none => ∀ d l, ¬VisibleMissing P A edges sites d l
        | some (d,l) => VisibleMissing P A edges sites d.val l.val ∧
            FirstVisible P A edges sites d.val l.val ⦄ := by
  unfold plan.input_lists.check_parents plan.input_lists.check_parents_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => edges.val.length - i.val)
    (inv := fun i => i.val ≤ edges.val.length ∧ ∀ k < i.val, ∀ v, edges.val[k]? = some v →
      sites.val[k]? = some true → ∀ d l, ¬MissingOn P A k v.val d l)
  · rintro i ⟨le,prior⟩
    unfold plan.input_lists.check_parents_loop.body
    by_cases hi : i.val < edges.val.length
    · have lt : i < Slice.len (alloc.vec.Vec.deref edges) := by simpa [Slice.len,deref_val,UScalar.lt_equiv] using hi
      have hv := List.getElem?_eq_getElem hi
      have hs := List.getElem?_eq_getElem (by omega : i.val < sites.val.length)
      generalize sites.val[i.val] = marked at hs
      have read := slice_at (s := alloc.vec.Vec.deref sites) i (by rw [deref_val]; exact hs)
      simp only [lt,↓reduceIte,read,bind_ok]
      have next (clear : marked = true → ∀ d l, ¬MissingOn P A i.val edges.val[i.val].val d l) :
          ∀ k < i.val + 1, ∀ v, edges.val[k]? = some v → sites.val[k]? = some true →
            ∀ d l, ¬MissingOn P A k v.val d l := by
        intro k hk v hv' hs'
        by_cases eq : k = i.val
        · subst k
          rw [hv] at hv'
          cases hv'
          exact clear (Option.some.inj (hs.symm.trans hs'))
        · exact prior k (by omega) v hv' hs'
      cases marked with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj]
        exact next (by simp)
      | true =>
        have row := slice_at (s := alloc.vec.Vec.deref edges) i (by rw [deref_val]; exact hv)
        simp only [↓reduceIte,row,bind_ok]
        refine spec_bind (check_edges_spec env i (alloc.vec.Vec.deref edges.val[i.val]) ?_) ?_
        · rw [deref_val]
          exact valid _ _ hv
        intro result post
        rw [deref_val] at post
        cases result with
        | none =>
          step as ⟨j,hj⟩
          refine ⟨by omega,?_,by omega⟩
          rw [hj]
          exact next (fun _ => post)
        | some pair =>
          obtain ⟨d,l⟩ := pair
          obtain ⟨on,first⟩ := post
          simp only [spec_ok]
          exact ⟨⟨i.val,_,hv,hs,on⟩,i.val,_,hv,hs,first,prior⟩
    · have stop : ¬ i < Slice.len (alloc.vec.Vec.deref edges) := by
        simpa [Slice.len,deref_val,UScalar.lt_equiv] using hi
      simp only [stop,↓reduceIte,spec_ok]
      rintro d l ⟨k,v,hv,hs,missing⟩
      have := (List.getElem?_eq_some_iff.mp hv).1
      exact prior k (by omega) v hv hs d l missing
  · simp

end Lemma.Link.RoomUnit
