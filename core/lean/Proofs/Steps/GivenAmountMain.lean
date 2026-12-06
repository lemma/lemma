module
public import Proofs.Steps.GivenAmountLoop

/-! Package F2-C2: `reads_amount` (Lean `ReadsSup.amount`), `Helper.readsAmountNamed` of
`GivenReadsSpecs.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem helper_readsAmountNamed_proof (hClassify : Helper.classify) (hPathRead : Helper.pathRead)
    (hClassifyGrow : GvClassifyGrow) (hPathReadGrow : GvPathReadGrow)
    (hSizePlaces : GvSizePlaces) (hSizeSmall : GvSizeSmall) (hSupplied : GvSuppliedOut)
    (hFD : GvFactorsDim) (hRaise : GvRaise) :
    Helper.readsAmountNamed := by
  intro ctx heap c L memo es s n fs Φ I l Tm M' nq fl hE hPd hsz _ hS hn hq hF hShape hNamed hcost room hcs
  let H : AmHyps := ⟨hClassify, hPathRead, hClassifyGrow, hPathReadGrow, hSizePlaces, hSupplied,
    hFD, hRaise, hSizeSmall⟩
  let A : AmIn := ⟨ctx, heap, c, L, memo, es, s, Φ, I, l, Tm, n, fs, nq, fl, M'⟩
  have hOk : AmOk A := ⟨hE, hPd, hsz, hS, hn, hq, hF, hShape, hNamed, hcost, room, hcs⟩
  have hst : AmState A heap (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new eval.outcome.Outcome) (0#usize).val [] [] := by
    refine ⟨by simp, HeapSpec.heapExtends_refl _, hE.2.1.2.2.1, hcs, ?_, .nil, .nil, ?_⟩
    · simp [AmIn.growth]
      exact Nat.le_refl _
    · simpa [AmIn.ks] using PathsReadW.nil
  obtain ⟨hS1, hC1⟩ := am_loop H A hOk A.fl.length (0#usize) (by simp) hst
  refine ⟨?_, ?_⟩
  · intro st heap' hrun
    have := hS1 (st, heap') hrun
    exact this (by simpa [AmIn.ks] using PathsReadW.nil)
  · intro Mm rs' o' hM hrs _
    cases hrs with
    | wrong hw => exact absurd hShape hw
    | amount hs hj h ho =>
      have := hC1 Mm _ _ _ _ hM (by simpa using hj) (by simpa using h) (by simpa using ho)
      simpa [AmReads] using this

end Lemma.Link
