module
public import Proofs.Plan.MeasuresDimDecide

/-! Package PM-C: `dim_wide` of `engine/src/core/plan/measures.rs`, as the packages of the measures use it
(proved in `Proofs/Plan/MeasuresDim*.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- `dim_wide` is `Program.dim`, as a well formed list of measures below `n` and exponents. -/
theorem dim_wide_spec (rp : ir.program.Program) (P : Program) (hrep : ProgramRep rp P)
    (hp : Platform64) (hn : P.measures.length < nameLimit) (hC : ∀ md ∈ P.measures, md.Counted)
    (m : Usize) :
    plan.measures.dim_wide rp m ⦃ w =>
      WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
        ∀ m', wval w.val m' = P.dim m.val m' ⦄ :=
  dim_wide_proof hrep hp hn hC m

end Lemma.Link.Meas
