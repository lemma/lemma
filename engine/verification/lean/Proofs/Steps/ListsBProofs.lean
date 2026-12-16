module
public import Proofs.Steps.ListsBStep
public import Proofs.Steps.ListsAPure

/-! The propositions of `Specification.Link.Steps` that are proven here:
`Pure.keep`, `Pure.sortThunks`, `StepRefines.filter`, `StepRefines.sort`,
`StepRefines.sumProduct`, and what `sum_out` and `product_out` make (`Pure.sumOut`,
`Pure.productOut`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Pure.keep_proof : Pure.keep := pure_keep

theorem Pure.sortThunks_proof : Pure.sortThunks := pure_sortThunks

theorem StepRefines.filter_proof : StepRefines.filter := Lists.stepAt_filter

theorem StepRefines.sort_proof : StepRefines.sort := Lists.stepAt_sort

theorem Pure.sumOut_proof : Pure.sumOut := by
  rintro ctx heap c frame Φ ty T vs xs hP - hΦ hT hvs hside
  obtain ⟨r, hr, hg, hrep⟩ := spec_imp_exists
    (Lists.lb_sum_out_spec (Lists.lb_purePre hP) (Lists.fold_room hP) frame Φ ty T vs xs
      hside (Lists.fold_dimensions hside) hΦ hT hvs)
  exact ⟨r.1, r.2, hr, hg.1, hg.2.1, hrep⟩

theorem Pure.productOut_proof : Pure.productOut := by
  rintro ctx heap c frame Φ vs xs hP - hΦ hvs hside
  obtain ⟨T, hside⟩ := hside
  obtain ⟨r, hr, hg, hrep⟩ := spec_imp_exists
    (Lists.lb_product_out_spec (Lists.lb_purePre hP) (Lists.fold_room hP) frame Φ vs xs
      T hside (Lists.fold_dimensions hside) hΦ hvs)
  exact ⟨r.1, r.2, hr, hg.1, hg.2.1, hrep⟩

theorem StepRefines.sumProduct_proof : StepRefines.sumProduct :=
  Lists.stepAt_sumProduct

end Lemma.Link

