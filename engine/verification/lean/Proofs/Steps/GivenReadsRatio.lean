module
public import Proofs.Steps.GivenReadsBase
public import Proofs.F1.PrimPure
public import Proofs.Encode.IntakeTop

/-! `reads_ratio` (a ratio is supplied as an amount of one of its units). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gvr_two_ids (a b : Usize) : eval.copies.two_ids a b ⦃ r => r.val = [a, b] ⦄ := by
  unfold eval.copies.two_ids alloc.vec.Vec.with_capacity
  step*

open Classical in
/-- The product of two numbers is a number or the violation of the exact limit. -/
theorem gvr_mul_nums (c : Ctx) (Φ : Frame) (a b : ℚ) :
    Ir.primOut c Φ .mul [.num a, .num b] =
      if Fits (a * b) then some (.val (.num (a * b)))
      else some (c.raise Φ (.withinExactLimit .mul)) := by
  unfold Ir.primOut Op.apply
  simp [view, exact, make, Cause.requirement]
  by_cases h : Fits (a * b) <;> simp [h]


/-- The factor and unit size are scalars with empty dimensions. -/
theorem ratio_dimension_room {a b : ℚ} : ∀ x ∈ [Value.num a, .num b], F1.DimensionRoom x := by
  have scalar : ∀ q : ℚ, F1.DimensionRoom (.num q) := by
    rintro q o ⟨p, hv, valid, rfl, -⟩
    have empty : o.dimension.val = [] := by
      apply (dimOf_eq_zero_iff valid.2.1).mp
      exact (congrArg Prod.snd (Option.some.inj hv)).symm
    rw [empty, List.length_nil, Nat.mul_zero]
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  simp [scalar]

/-- `reads_ratio`: the number times the size of the unit, by `mul`, as an amount of the ratio. -/
theorem gvr_ratio (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty} {r : math.rationals.Rational} {u : eval.request.RatioUnit} {q : ℚ}
    (hE : StepEnvCore ctx heap c L memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q)
    (hroom : heap.cells.val.length + 24 + 8 < Usize.max) (hcs : CellsSmall heap) :
    ∃ (o : eval.outcome.Outcome) (heap' : eval.heap.Heap) (o0 : Outcome),
      eval.given.reads_ratio ctx heap s r u =
        .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 11 ∧
      CellsSmall heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o o0 ∧
      ((Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size]).map (fun r => match r with
          | .val (.num q) => .val (.amt q .ratio) | other => other) = some o0) := by
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  unfold eval.given.reads_ratio
  rw [rational_clone_eq]
  simp only [bind_ok]
  obtain ⟨⟨number, heap1⟩, h1, hg1, hnum⟩ :=
    s1_spec_exists (Lists.value_num_spec heap r q hwf (by omega) hv hq)
  simp only at hg1 hnum
  rw [h1]
  simp only [bind_ok, uncurry]
  obtain ⟨r1, hr1, hv1, hq1⟩ := hRU u
  rw [hr1]
  simp only [bind_ok]
  obtain ⟨⟨size, heap2⟩, h2, hg2, hsz⟩ :=
    s1_spec_exists (Lists.value_num_spec heap1 r1 (ratioUnitIr u).size hg1.2.1 (by have := hg1.2.2.1; omega)
      hv1 hq1)
  simp only at hg2 hsz
  rw [h2]
  simp only [bind_ok, uncurry]
  obtain ⟨v, hvr, hvv⟩ := s1_spec_exists (gvr_two_ids number size)
  rw [hvr]
  simp only [bind_ok]
  have hext2 : HeapExtends heap heap2 := HeapSpec.heapExtends_trans hg1.1 hg2.1
  have hlen2 : heap2.cells.val.length ≤ heap.cells.val.length + 2 := by
    have := hg1.2.2.1; have := hg2.2.2.1; omega
  have hcs2 : CellsSmall heap2 := hg2.2.2.2 (hg1.2.2.2 hcs)
  have hvals : ValuesRep ctx.program.exprs.nodes.val heap2 (alloc.vec.Vec.deref v)
      [.num q, .num (ratioUnitIr u).size] := by
    unfold ValuesRep
    rw [deref_val, hvv]
    exact .cons (Lists.repMono hg2.1 hnum) (.cons hsz .nil)
  obtain ⟨o, heap3, hpr, hext3, hlen3, hcs3, hwf3, hrep3⟩ :=
    hPrim ctx heap2 c s.frame Φ ir.syntax.Op.Mul (alloc.vec.Vec.deref v) _
      ⟨hP, hWP, hg2.2.1, hδ, hcs2, hT⟩ (Lists.frameMono hext2 hS.1) hvals (by omega)
      ratio_dimension_room (by simp [Value.DimBounded]) (by
        intro v hv
        have hv' : Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size] = some (.val v) := hv
        rw [gvr_mul_nums] at hv'
        split at hv'
        · simp only [Option.some.injEq, Outcome.val.injEq] at hv'
          subst hv'
          simp [Value.DimBounded]
        · simp [Ctx.raise] at hv')
  rw [hpr]
  simp only [bind_ok, uncurry]
  have hext03 : HeapExtends heap heap3 := HeapSpec.heapExtends_trans hext2 hext3
  have hmul := gvr_mul_nums c Φ q (ratioUnitIr u).size
  have hop : Ir.primOut c Φ (opIr ir.syntax.Op.Mul) [.num q, .num (ratioUnitIr u).size] =
      Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size] := rfl
  rw [hop] at hrep3
  by_cases hf : Fits (q * (ratioUnitIr u).size)
  · rw [hmul] at hrep3
    simp only [hf, ↓reduceIte] at hrep3
    cases o with
    | none => simp [OptOutcomeRep] at hrep3
    | some o1 =>
      simp only [OptOutcomeRep] at hrep3
      cases hrep3 with
      | val hvv1 =>
        cases hvv1 with
        | @num i x r2 _ hc hxr hv2 hq2 =>
          dsimp only
          rw [gv_index_ok (by simpa using hc)]
          simp only [bind_ok]
          obtain ⟨r3, hr3e, hr3⟩ := s1_spec_exists (rational_spec heap3 hxr)
          subst hr3
          rw [hr3e]
          simp only [bind_ok]
          rw [HeapSpec.number_draft_eq]
          simp only [bind_ok]
          obtain ⟨⟨a, heap4⟩, h4, hg4, hamt⟩ := s1_spec_exists
            (Lists.amount_spec heap3 r3 eval.heap.MeasDraft.Ratio (q * (ratioUnitIr u).size) Meas.ratio
              hwf3 (by have := hlen3; omega) hv2 hq2 trivial)
          simp only at hg4 hamt
          rw [h4]
          simp only [bind_ok, uncurry]
          refine ⟨_, heap4, .val (.amt (q * (ratioUnitIr u).size) .ratio), rfl, (HeapSpec.heapExtends_trans hext03 hg4.1), ?_, hg4.2.2.2 hcs3,
            hg4.2.1, .val hamt, ?_⟩
          · have := hg4.2.2.1; omega
          · simp [hmul, hf]
  · rw [hmul] at hrep3
    simp only [hf, ↓reduceIte] at hrep3
    cases o with
    | none => simp [OptOutcomeRep] at hrep3
    | some o1 =>
      simp only [OptOutcomeRep] at hrep3
      cases o1 with
      | Val v1 =>
        unfold Ctx.raise at hrep3
        cases hrep3
      | Violation vv =>
        dsimp only
        refine ⟨_, heap3, _, rfl, hext03, by omega, hcs3, hwf3, hrep3, ?_⟩
        simp [hmul, hf, Ctx.raise]

end Lemma.Link
