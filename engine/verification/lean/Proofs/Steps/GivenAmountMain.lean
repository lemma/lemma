module
public import Proofs.Steps.GivenAmountLoop

/-! `reads_amount` (Lean `ReadsSup.amount`), `Helper.readsAmountNamed` of
`GivenReadsSpecs.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem AmOk.initial {A : AmIn} (okA : AmOk A) :
    AmState A A.heap0 (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new eval.outcome.Outcome) (0#usize).val [] [] := by
  refine ⟨by simp, HeapSpec.heapExtends_refl _, okA.hE.2.1.2.2.1, okA.hcs, ?_, .nil, .nil, ?_, ?_⟩
  · simp [AmIn.growth]
  · simpa [AmIn.ks] using PathsReadW.nil
  · simp

theorem helper_readsAmountNamed_proof (hPathRead : Helper.pathRead)
    (hPathReadGrow : GvPathReadGrow)
    (hSizePlaces : GvSizePlaces) (hSizeSmall : GvSizeSmall) (hSupplied : GvSuppliedOut)
    (hFD : Helper.factorsDimNarrow) (hRaise : GvRaise) :
    Helper.readsAmountNamed := by
  intro ctx heap c memo es known s n fs Φ I l Tm M' nq fl ns hE hPd hsz _ hS hn hq hF hShape hNamed
    hNamedV hK hns hsum room hlen hcs
  let H : AmHyps := ⟨hPathRead, hPathReadGrow, hSizePlaces, hSupplied, hFD, hRaise, hSizeSmall⟩
  let A : AmIn := ⟨ctx, heap, c, memo, es, known, s, Φ, I, l, Tm, n, fs, nq, fl, M', ns⟩
  have hRaw' : List.Forall₂ (AmKnown A) A.ks A.ns ∧ A.ns.sum ≤ pathsRoom := ⟨hns, hsum⟩
  have hOk : AmOk A := ⟨hE, hPd, hsz, hS, hn, hq, hF, hShape, hNamed, hNamedV, hK, hRaw', room, hlen,
    hcs⟩
  have hst := AmOk.initial hOk
  obtain ⟨hS1, hC1⟩ := am_loop H A hOk A.fl.length (0#usize) (by simp) hst
  refine ⟨?_, ?_⟩
  · intro st heap' hrun
    exact hS1 (st, heap') hrun (by simpa [AmIn.ks] using PathsReadW.nil)
  · intro Mm rs' o' hM hrs _
    cases hrs with
    | wrong hw => exact absurd hShape hw
    | amount hs hj h ho =>
      have := hC1 Mm _ _ _ _ hM (by simpa using hj) (by simpa using h) (by simpa using ho)
      simpa [AmReads] using this

end Lemma.Link
