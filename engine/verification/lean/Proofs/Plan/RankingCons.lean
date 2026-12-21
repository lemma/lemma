module
public import Proofs.Plan.RankingKeyed

/-! `copy_ops` of `engine/src/core/plan/ranking.rs`: the rank and layer of an operand, then those of the
operands around it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_cons_op (pair : Usize × Usize) (ops : Slice (Usize × Usize))
    (hcap : ops.val.length + 1 ≤ Usize.max) :
    plan.ranking.copy_ops (alloc.vec.Vec.new _) ops (some pair) ⦃ r =>
      r.val = pair :: ops.val ⦄ := by
  unfold plan.ranking.copy_ops
  have hnew : (alloc.vec.Vec.new (Usize × Usize)).val.length < Usize.max := by
    simp [alloc.vec.Vec.new]; scalar_tac
  step as ⟨out, hout⟩
  exact rk_copy_ops_loop ops out [pair] (by simp; omega) 0#usize (by simp)
    (by simp [hout, alloc.vec.Vec.new])

end Lemma.Link
