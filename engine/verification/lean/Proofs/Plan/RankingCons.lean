module
public import Proofs.Plan.RankingKeyed

/-! `cons_op` of `engine/src/core/plan/ranking.rs`: the rank and layer of an operand, then those of the
operands around it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_cons_op_loop (ops : Slice (Usize × Usize)) (out : alloc.vec.Vec (Usize × Usize))
    (h0 : Usize × Usize) (i : Usize) (hi : i.val ≤ ops.val.length)
    (hcap0 : ops.val.length + 1 ≤ Usize.max) (ho : out.val = h0 :: ops.val.take i.val) :
    plan.ranking.cons_op_loop ops out i ⦃ r => r.val = h0 :: ops.val ⦄ := by
  unfold plan.ranking.cons_op_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × Usize) × Usize) => ops.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ops.val.length ∧ q.1.val = h0 :: ops.val.take q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, he⟩
    simp only at hj he ⊢
    unfold plan.ranking.cons_op_loop.body
    by_cases hlt : j.val < ops.val.length
    · have hlt' : j < Slice.len ops := (slice_len_lt ops j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ops.val[j.val]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hp]
      simp only [bind_ok]
      have hcap : o.val.length < Usize.max := by
        have : o.val.length = j.val + 1 := by rw [he]; simp; omega
        omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, he, hj1, List.take_add_one, hp]
      simp
    · have hlt' : ¬ j < Slice.len ops := fun h => hlt ((slice_len_lt ops j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [he, List.take_of_length_le (by omega)]
  · exact ⟨hi, ho⟩

/-- `cons_op` gives the rank and the layer of the operand, then the ranks and layers of the
operands around it. -/
theorem rk_cons_op {ra : ir.annotations.Annotations} {al : plan.AnnRef} {x : Ann}
    (hx : AnnRefRep ra al x) (ops : Slice (Usize × Usize))
    (hcap : ops.val.length + 1 ≤ Usize.max) :
    plan.ranking.cons_op ra al ops ⦃ r =>
      r.val.map (fun p => (p.1.val, p.2.val)) =
        (x.rank, x.layer) :: ops.val.map (fun p => (p.1.val, p.2.val)) ⦄ := by
  unfold plan.ranking.cons_op
  obtain ⟨i, hi, hiv⟩ := hx.rank
  obtain ⟨i1, hi1, hi1v⟩ := hx.layer
  rw [hi, hi1]
  simp only [bind_ok]
  have hnew : (alloc.vec.Vec.new (Usize × Usize)).val.length < Usize.max := by
    simp [alloc.vec.Vec.new]; scalar_tac
  step as ⟨out, hout⟩
  have h := rk_cons_op_loop ops out (i, i1) 0#usize (by simp) hcap (by simp [hout, alloc.vec.Vec.new])
  step with h as ⟨r, hr⟩
  simp [hr, hiv, hi1v]

end Lemma.Link
