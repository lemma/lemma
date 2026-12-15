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
    refine ⟨by simp, HeapSpec.heapExtends_refl _, hE.2.1.2.2.1, hcs, ?_, .nil, .nil, ?_,
      fun S _ => grow_refl _ _ _⟩
    · simp [AmIn.growth]
      exact Nat.le_refl _
    · simpa [AmIn.ks] using PathsReadW.nil
  obtain ⟨hS1, hC1⟩ := am_loop H A hOk A.fl.length (0#usize) (by simp) hst
  refine ⟨?_, ?_⟩
  · intro st heap' hrun
    obtain ⟨h1, h2, h3, h4, -, h5⟩ := hS1 (st, heap') hrun (by simpa [AmIn.ks] using PathsReadW.nil)
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro Mm rs' o' hM hrs _
    cases hrs with
    | wrong hw => exact absurd hShape hw
    | amount hs hj h ho =>
      have := hC1 Mm _ _ _ _ hM (by simpa using hj) (by simpa using h) (by simpa using ho)
      simpa [AmReads] using this

/-- **`reads_amount` adds no cell besides the objects of reading the paths of its factors
(`factorObjs`), the raises of `shape` and `withinExactLimit`, and the object of its outcome.** -/
theorem reads_amount_grow (H : AmHyps)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {n : math.rationals.Rational}
    {fs : Slice eval.request.ReqFactor} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} {M' : Meas}
    {nq : ℚ} {fl : List (Key × Nat × Nat × Int)}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hsz : SizeNodes ctx c)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hn : Rational.Valid n) (hq : Rational.toQ n = nq)
    (hF : List.Forall₂ (ReqFactorRep heap) fs.val fl)
    (hShape : Shape c I.definition l (.elem (.measure M')) (.amount nq fl))
    (hNamed : M'.Named)
    (hcost : (ReqVal.amount nq fl).cost + 64 ≤ 2 ^ 32)
    (room : heap.cells.val.length + (ReqVal.amount nq fl).cost + 8 < Usize.max)
    (hcs : CellsSmall heap) :
    ∀ st heap', eval.given.reads_amount ctx heap memo s n fs = .ok (st, heap') →
      ∀ S : List RoomLedger.SObj,
        (∀ x ∈ (fl.flatMap fun f => RoomCount.factorObjs c f.1) ++ raiseObjs c Φ (.shape Tm) ++
          (raiseObjs c Φ (.withinExactLimit .mul) ++ raiseObjs c Φ (.withinExactLimit .pow)),
          x ∈ S) →
        (match st with
         | .Done _ o => ∀ o', OutcomeRep ctx.program.exprs.nodes.val heap' o o' →
             ∀ x ∈ voObjs o', x ∈ S
         | .Need _ _ => True) →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  intro st heap' hrun S hS' hvo
  let A : AmIn := ⟨ctx, heap, c, L, memo, es, s, Φ, I, l, Tm, n, fs, nq, fl, M'⟩
  have hOk : AmOk A := ⟨hE, hPd, hsz, hS, hn, hq, hF, hShape, hNamed, hcost, room, hcs⟩
  have hst : AmState A heap (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new eval.outcome.Outcome) (0#usize).val [] [] := by
    refine ⟨by simp, HeapSpec.heapExtends_refl _, hE.2.1.2.2.1, hcs, ?_, .nil, .nil, ?_,
      fun S _ => grow_refl _ _ _⟩
    · simp [AmIn.growth]
      exact Nat.le_refl _
    · simpa [AmIn.ks] using PathsReadW.nil
  obtain ⟨hS1, -⟩ := am_loop H A hOk A.fl.length (0#usize) (by simp) hst
  obtain ⟨-, -, -, -, hg, -⟩ := hS1 (st, heap') hrun (by simpa [AmIn.ks] using PathsReadW.nil)
  exact hg S hS' hvo

end Lemma.Link
