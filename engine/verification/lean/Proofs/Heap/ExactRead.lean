module
public import Proofs.Math.Biquadratic
public import Proofs.Steps.GivenCells
public import Proofs.Steps.HeapReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.F1

/-- The number that a value is. -/
theorem num_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize} {x : Value}
    (hv : ValueRep nodes heap v.val x) :
    eval.cells.num_of heap v ⦃ r =>
      match numOf x with
      | none => r = none
      | some q => ∃ r', r = some r' ∧ Rational.Valid r' ∧ Rational.toQ r' = q ⦄ := by
  unfold eval.cells.num_of
  cases hv with
  | num h hr hv hq =>
    rw [given_index_cell heap v _ h]
    step with rational_spec heap hr as ⟨r', hr'⟩
    subst hr'
    simp only [numOf]
    exact ⟨_, rfl, hv, hq⟩
  | amt h hr hv hq hm =>
    rw [given_index_cell heap v _ h]
    step with rational_spec heap hr as ⟨r', hr'⟩
    subst hr'
    simp only [numOf]
    exact ⟨_, rfl, hv, hq⟩
  | radical h _ _ _ _ _ | pair h _ _ _ _ _ _ _ _ _ => rw [given_index_cell heap v _ h]; simp [numOf]
  | bool h => rw [given_index_cell heap v _ h]; simp [numOf]
  | text h hs hp => rw [given_index_cell heap v _ h]; simp [numOf]
  | range h hx hy => rw [given_index_cell heap v _ h]; simp [numOf]
  | list h hs ht => rw [given_index_cell heap v _ h]; simp [numOf]
  | inst h hj => rw [given_index_cell heap v _ h]; simp [numOf]
  | keyed h hs hv hr => rw [given_index_cell heap v _ h]; simp [numOf]

end Lemma.Link.F1

namespace Lemma.Link.ExactHeap

variable {nodes : List ir.program.Node} {h : eval.heap.Heap}

theorem number_read {i : Usize} {q : ℚ} (slot : ValueRep nodes h i.val (.num q)) :
    ∃ r, eval.exact.number h i = ok r ∧ Rational.Valid r ∧ Rational.toQ r = q := by
  obtain ⟨o, ho, hr⟩ := spec_imp_exists (F1.num_of_spec slot)
  simp only [numOf] at hr
  obtain ⟨r, rfl, vr, er⟩ := hr
  exact ⟨r, by simp only [eval.exact.number, ho, bind_ok], vr, er⟩

structure Stored (nodes : List ir.program.Node) (h : eval.heap.Heap)
    (id : eval.exact.StoredQuadratic) {d : ℚ} (a : Ir.Quadratic d) : Prop where
  constant : ValueRep nodes h id.constant.val (.num a.constant)
  coefficient : ValueRep nodes h id.coefficient.val (.num a.coefficient)
  basis : ValueRep nodes h id.radicand.val (.num d)
  nonneg : 0 ≤ d

theorem read_stored {id : eval.exact.StoredQuadratic} {d : ℚ} {a : Ir.Quadratic d}
    (slots : Stored nodes h id a) :
    ∃ x, eval.exact.read h id = ok x ∧ Quadratic.Rep x a := by
  obtain ⟨c,hc,vc,ec⟩ := number_read slots.constant
  obtain ⟨k,hk,vk,ek⟩ := number_read slots.coefficient
  obtain ⟨r,hr,vr,er⟩ := number_read slots.basis
  exact ⟨⟨c,k,r⟩, by simp only [eval.exact.read,hc,hk,hr,bind_ok],
    vr,slots.nonneg,er,vc,ec,vk,ek⟩

theorem read_pair_stored {id : eval.exact.StoredPair} {d e : ℚ} {a : Ir.Biquadratic d e}
    (base : Stored nodes h id.base a.constant)
    (coef : ValueRep nodes h id.coefficient.val (.num a.coefficient.constant))
    (mixed : ValueRep nodes h id.mixed.val (.num a.coefficient.coefficient))
    (basis : ValueRep nodes h id.radicand.val (.num e)) (nonneg : 0 ≤ e) :
    ∃ x, eval.exact.read_pair h id = ok x ∧ Biquadratic.Rep x a := by
  obtain ⟨b,hb,vb⟩ := read_stored base
  obtain ⟨c,hc,vc,ec⟩ := number_read coef
  obtain ⟨k,hk,vk,ek⟩ := number_read mixed
  obtain ⟨r,hr,vr,er⟩ := number_read basis
  refine ⟨⟨b,⟨c,k,b.radicand⟩,r⟩, ?_, vr,nonneg,er,vb,
    vb.basis,vb.nonneg,vb.basis_eq,vc,ec,vk,ek⟩
  simp only [eval.exact.read_pair,hb,hc,hk,hr,rational_clone_eq,bind_ok]

end Lemma.Link.ExactHeap
