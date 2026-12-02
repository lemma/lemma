module
public import Proofs.Steps.ListsBStep
public import Proofs.Steps.ListsAPure

/-! Package S3 part B: the propositions of `Specification.Link.Steps` that are proven here:
`Pure.keep`, `Pure.sortThunks`, `StepRefines.filter` and `StepRefines.sort`; and, from the
hypothesis `LbPrimOut` (the step of a fold, `Pure.primOutBounded` with its growth; it is `F1.LbPrimOutBounded`),
`StepRefines.sumProduct` and the lists that `sum_out` and `product_out` make (`Pure.sumOut`,
`Pure.productOut`: `Pure.sumOut` and `Pure.productOut` for lists of at most `2^30` values of the type of
the fold, which the Link statements lack). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Pure.keep_proof : Pure.keep := pure_keep

theorem Pure.sortThunks_proof : Pure.sortThunks := pure_sortThunks

theorem StepRefines.filter_proof : StepRefines.filter := Lists.stepAt_filter

theorem StepRefines.sort_proof : StepRefines.sort := Lists.stepAt_sort

theorem lbSumOut_of_prim (h : Lists.LbPrimOut) : Pure.sumOut := by
  intro ctx heap c frame Φ ty T vs xs hP hn hΦ hT hvs hside
  obtain ⟨r, hr, hg, hrep⟩ := spec_imp_exists
    (Lists.lb_sum_out_spec h (Lists.lb_purePre hP) (Lists.lb_room36 hP) frame Φ ty T vs xs ((Lists.valuesRep_length hvs) ▸ hn)
      (Lists.lb_h45 hP) hside hΦ hT hvs)
  exact ⟨r.1, r.2, hr, hg.1, hg.2.1, hrep⟩

theorem lbProductOut_of_prim (h : Lists.LbPrimOut) : Pure.productOut := by
  intro ctx heap c frame Φ vs xs hP hn hΦ hvs hside
  obtain ⟨T, hside⟩ := hside
  obtain ⟨r, hr, hg, hrep⟩ := spec_imp_exists
    (Lists.lb_product_out_spec h (Lists.lb_purePre hP) (Lists.lb_room36 hP) frame Φ vs xs ((Lists.valuesRep_length hvs) ▸ hn)
      (Lists.lb_h45 hP) T hside hΦ hvs)
  exact ⟨r.1, r.2, hr, hg.1, hg.2.1, hrep⟩

theorem StepRefines.sumProduct_of_prim (h : Lists.LbPrimOut) : StepRefines.sumProduct :=
  Lists.stepAt_sumProduct h

end Lemma.Link

