module
public import Proofs.Reasons.SizeProgram
public import Specification.Link.ReasonsShared
public import Proofs.Plan.BoundSum

/-! `program_reports`: the reasons of the size of a program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem Cap.stage {base : Nat} {Qt Qd Qn : Reason → Prop} {new : List plan.reports.Report}
    {kr : plan.reports.Rejection} (h : Cap base (fun c => Qt c ∧ ¬ Qd c))
    (hn : ReasonsAre kr new Qn) (hs : ∀ c, Qn c → Qt c ∧ ¬ Qd c) :
    Cap (base + new.length) (fun c => Qt c ∧ ¬ (Qd c ∨ Qn c)) :=
  (h.after hn hs).mono (fun _ ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩)

/-- The occurrences of every definition, as the Rust holds them. -/
theorem sh_occs_at (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P)
    (occs : alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence))
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q) := by
  intro q hq
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hq' : q < P.definitions.length := by omega
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
  have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
  obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
  refine ⟨v2, hv2, ?_⟩
  unfold occsAt
  rw [hD]
  exact hr

theorem prog_counts_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hprog : ProgramRep rp P)
    (occs : alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence))
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    plan.bound.counts rp (alloc.vec.Vec.deref occs) ⦃ r =>
      r.1.val = min (((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum) planCap ∧
      r.2.val = min (((P.definitions.zipIdx).map fun p =>
        ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum) planCap ⦄ := by
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have h := counts_spec rp ra (alloc.vec.Vec.deref occs) (occsAt P A) (by
    simpa using sh_occs_at rp ra P A hprog occs hocc)
  refine spec_mono h (fun r ⟨h1, h2⟩ => ⟨?_, ?_⟩)
  · rw [h1, hpl]
    have := sum_zipIdx_occs P A (fun l => l.length)
    unfold tlCount
    rw [this]
  · rw [h2, hpl]
    have := sum_zipIdx_occs P A (fun l => (l.filter fun x => x.1.bodyOp?.isSome).length)
    unfold tlBodies
    rw [this]


/-- A report that is pushed when a condition holds, of one reason that holds exactly then. -/
theorem push_if (Q : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (p : Prop) [Decidable p] (reason : plan.reports.Reason) (c : Reason) (hrep : ReasonRep reason c)
    (hQ : ∀ c', Q c' ↔ (c' = c ∧ p)) (Qt : Reason → Prop)
    (hcap : Cap out.val.length Qt) (hsub : ∀ c', Q c' → Qt c') :
    (if p then plan.size_reasons.size_report out reason else ok out) ⦃ out1 =>
      ∃ new, out1.val = out.val ++ new ∧ ReasonsAre plan.reports.Rejection.Size new Q ⦄ := by
  by_cases h : p
  · simp only [h, ↓reduceIte]
    have hroom := hcap.lt (hsub c ((hQ c).mpr ⟨rfl, h⟩))
    step with size_report_spec out _ hroom as ⟨out1, hout1⟩
    refine ⟨_, hout1, ?_⟩
    exact (ReasonsAre.single plan.reports.Rejection.Size
      ({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
         reason := reason, secondary := false } : plan.reports.Report) c rfl rfl rfl hrep).congr
      (fun c' => ⟨fun h' => (hQ c').mpr ⟨h', h⟩, fun h' => ((hQ c').mp h').1⟩)
  · simp only [h, ↓reduceIte]
    apply (spec_ok _).mpr
    exact ⟨[], by simp, (ReasonsAre.nil _).congr (fun c' => ⟨False.elim, fun h' => h ((hQ c').mp h').2⟩)⟩


/-- The size reasons of a program that are no reasons of its definitions. -/
def QProgTot (P : Program) (A : Annotations) : Reason → Prop := fun c =>
  P.TooLargeFails A c ∧ (c.InExpression → ¬ P.TooManyOccurrences A) ∧
    (c.WalksExpression → Spot.RootFits P A .program)

theorem qprog_iff (P : Program) (A : Annotations) (c : Reason) :
    QProgTot P A c ↔
      ((c = .tooManyDefinitions ∧ largest < P.definitions.length) ∨
        (c = .tooManyMeasures ∧ largest < P.measures.length) ∨
        (c = .tooManyOccurrences ∧ P.TooLargeFails A .tooManyOccurrences) ∨
        (c = .tooManyBodyOccurrences ∧ P.TooLargeFails A .tooManyBodyOccurrences) ∨
        QDefs P A (¬ P.TooManyOccurrences A) P.definitions.length c ∨
        (c = .tooManyIndexPairs ∧ indexLimit < P.indexPairs A)) := qtot_iff P A c

theorem program_reports_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (hin : PlanInputs rp ra P A) (sh : plan.Shared)
    (hsh : SharedOccsFrames rp ra P A L sh) (Qt : Reason → Prop)
    (out : alloc.vec.Vec plan.reports.Report) (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QProgTot P A c → Qt c) :
    plan.size_reasons.program_reports rp ra sh out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new (QProgTot P A) ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hml : rp.measures.val.length = P.measures.length := hprog.2.1.length_eq
  have hL := LARGEST_val
  have hQd : ∀ c, (c = .tooManyDefinitions ∧ largest < P.definitions.length) → Qt c := fun c h =>
    hQt c ((qprog_iff P A c).mpr (Or.inl h))
  have hQm : ∀ c, (c = .tooManyMeasures ∧ largest < P.measures.length) → Qt c := fun c h =>
    hQt c ((qprog_iff P A c).mpr (Or.inr (Or.inl h)))
  have hQo : ∀ c, (c = .tooManyOccurrences ∧ P.TooLargeFails A .tooManyOccurrences) → Qt c :=
    fun c h => hQt c ((qprog_iff P A c).mpr (Or.inr (Or.inr (Or.inl h))))
  have hQb : ∀ c, (c = .tooManyBodyOccurrences ∧ P.TooLargeFails A .tooManyBodyOccurrences) → Qt c :=
    fun c h => hQt c ((qprog_iff P A c).mpr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hQi : ∀ c, (c = .tooManyIndexPairs ∧ indexLimit < P.indexPairs A) → Qt c :=
    fun c h => hQt c ((qprog_iff P A c).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  unfold plan.size_reasons.program_reports
  -- the definitions
  have hp1 : (alloc.vec.Vec.len rp.definitions > plan.bound.LARGEST) ↔
      largest < P.definitions.length := by
    have h1 : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
      rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hpl
    have : (alloc.vec.Vec.len rp.definitions > plan.bound.LARGEST) ↔
        (alloc.vec.Vec.len rp.definitions).val > plan.bound.LARGEST.val := Iff.rfl
    rw [this, h1, hL]
  step with push_if (fun c => c = .tooManyDefinitions ∧ largest < P.definitions.length) out
    (alloc.vec.Vec.len rp.definitions > plan.bound.LARGEST)
    plan.reports.Reason.TooManyDefinitions .tooManyDefinitions trivial
    (fun c' => by rw [hp1]) Qt hcap (fun c h => hQd c h) as ⟨out1, new1, hout1, hnew1⟩
  have hcap0 : Cap out.val.length (fun c => Qt c ∧ ¬ (fun _ => False) c) :=
    hcap.mono (fun _ h => h.1)
  have hcap1 := Cap.stage hcap0 hnew1 (fun c h => ⟨hQd c h, fun h => h⟩)
  -- the measures
  have hp2 : (alloc.vec.Vec.len rp.measures > plan.bound.LARGEST) ↔
      largest < P.measures.length := by
    have h1 : (alloc.vec.Vec.len rp.measures).val = P.measures.length := by
      rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hml
    have : (alloc.vec.Vec.len rp.measures > plan.bound.LARGEST) ↔
        (alloc.vec.Vec.len rp.measures).val > plan.bound.LARGEST.val := Iff.rfl
    rw [this, h1, hL]
  have hql1 : out1.val.length = out.val.length + new1.length := by rw [hout1]; simp
  have hdis12 : ∀ c, (c = Reason.tooManyMeasures ∧ largest < P.measures.length) →
      ((fun _ => False) c ∨ (c = Reason.tooManyDefinitions ∧ largest < P.definitions.length)) →
        False := by
    rintro c ⟨rfl, -⟩ (h | ⟨h, -⟩) <;> simp at h
  step with push_if (fun c => c = .tooManyMeasures ∧ largest < P.measures.length) out1
    (alloc.vec.Vec.len rp.measures > plan.bound.LARGEST)
    plan.reports.Reason.TooManyMeasures .tooManyMeasures trivial
    (fun c' => by rw [hp2]) (fun c => Qt c ∧ ¬ ((fun _ => False) c ∨
      (c = Reason.tooManyDefinitions ∧ largest < P.definitions.length)))
    (by rw [hql1]; exact hcap1) (fun c h => ⟨hQm c h, fun h' => hdis12 c h h'⟩)
    as ⟨out2, new2, hout2, hnew2⟩
  have hD2 : ∀ c, ((fun _ => False) c ∨ (c = Reason.tooManyDefinitions ∧ largest < P.definitions.length)) ∨
      (c = Reason.tooManyMeasures ∧ largest < P.measures.length) ↔
      (c = Reason.tooManyDefinitions ∧ largest < P.definitions.length) ∨
        (c = Reason.tooManyMeasures ∧ largest < P.measures.length) := by
    intro c; simp only [false_or]
  have hcap2 := Cap.stage hcap1 hnew2 (fun c h => ⟨hQm c h, fun h' => hdis12 c h h'⟩)
  have hql2 : out2.val.length = out.val.length + new1.length + new2.length := by
    rw [hout2, List.length_append, hql1]
  -- the counts
  step with prog_counts_spec rp ra P A hprog sh.occs hsh.occs as ⟨expressions, scopes, hex, hsc⟩
  simp only [lift, bind_ok]
  have hcast : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := cast_usize_u128
  have hlc : largest < planCap := by unfold largest planCap; omega
  have hpo : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyOccurrences := by
    have : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
        expressions.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hex, hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  have hpb : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyBodyOccurrences := by
    have : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
        scopes.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hsc, hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  -- the occurrences
  let D2 : Reason → Prop := fun c => ((fun _ => False) c ∨ (c = Reason.tooManyDefinitions ∧
    largest < P.definitions.length)) ∨ (c = Reason.tooManyMeasures ∧ largest < P.measures.length)
  have hdis3 : ∀ c, (c = Reason.tooManyOccurrences ∧ P.TooLargeFails A .tooManyOccurrences) →
      D2 c → False := by
    rintro c ⟨rfl, -⟩ ((h | ⟨h, -⟩) | ⟨h, -⟩) <;> simp at h
  step with push_if (fun c => c = .tooManyOccurrences ∧ P.TooLargeFails A .tooManyOccurrences) out2
    (expressions > UScalar.cast .U128 plan.bound.LARGEST)
    plan.reports.Reason.TooManyOccurrences .tooManyOccurrences trivial
    (fun c' => by rw [hpo]) (fun c => Qt c ∧ ¬ D2 c)
    (by rw [hql2]; exact hcap2) (fun c h => ⟨hQo c h, fun h' => hdis3 c h h'⟩)
    as ⟨out3, new3, hout3, hnew3⟩
  have hcap3 := Cap.stage hcap2 hnew3 (fun c h => ⟨hQo c h, fun h' => hdis3 c h h'⟩)
  have hql3 : out3.val.length = out.val.length + new1.length + new2.length + new3.length := by
    rw [hout3, List.length_append, hql2]
  let D3 : Reason → Prop := fun c => D2 c ∨ (c = Reason.tooManyOccurrences ∧
    P.TooLargeFails A .tooManyOccurrences)
  have hdis4 : ∀ c, (c = Reason.tooManyBodyOccurrences ∧ P.TooLargeFails A .tooManyBodyOccurrences) →
      D3 c → False := by
    rintro c ⟨rfl, -⟩ (((h | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) <;> simp at h
  step with push_if (fun c => c = .tooManyBodyOccurrences ∧ P.TooLargeFails A .tooManyBodyOccurrences)
    out3 (scopes > UScalar.cast .U128 plan.bound.LARGEST)
    plan.reports.Reason.TooManyBodyOccurrences .tooManyBodyOccurrences trivial
    (fun c' => by rw [hpb]) (fun c => Qt c ∧ ¬ D3 c)
    (by rw [hql3]; exact hcap3) (fun c h => ⟨hQb c h, fun h' => hdis4 c h h'⟩)
    as ⟨out4, new4, hout4, hnew4⟩
  have hcap4 := Cap.stage hcap3 hnew4 (fun c h => ⟨hQb c h, fun h' => hdis4 c h h'⟩)
  have hql4 : out4.val.length =
      out.val.length + new1.length + new2.length + new3.length + new4.length := by
    rw [hout4, List.length_append, hql3]
  -- whether the paths are listed
  have hfew : plan.size_reasons.few_occurrences expressions scopes ⦃ b =>
      b = true ↔ ¬ P.TooManyOccurrences A ⦄ := by
    unfold plan.size_reasons.few_occurrences
    simp only [lift, bind_ok]
    have hn1 : ¬ (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔ expressions ≤ UScalar.cast .U128 plan.bound.LARGEST := by
      simp
    by_cases h1 : expressions ≤ UScalar.cast .U128 plan.bound.LARGEST
    · simp only [h1, ↓reduceIte]
      apply (spec_ok _).mpr
      simp only [decide_eq_true_eq]
      have h1' : ¬ P.TooLargeFails A .tooManyOccurrences := fun h => by
        have := hpo.mpr h
        exact absurd h1 (not_le.mpr this)
      constructor
      · intro h2
        rintro (h | h)
        · exact h1' h
        · exact absurd h2 (not_le.mpr (hpb.mpr h))
      · intro h
        exact not_lt.mp (fun h' => h (Or.inr (hpb.mp h')))
    · simp only [h1, ↓reduceIte]
      apply (spec_ok _).mpr
      simp only [Bool.false_eq_true, false_iff, not_not]
      exact Or.inl (hpo.mp (not_le.mp h1))
  step with hfew as ⟨paths, hpaths⟩
  have hpq : (paths = true) = (¬ P.TooManyOccurrences A) := propext hpaths
  -- the definitions
  let D4 : Reason → Prop := fun c => D3 c ∨ (c = Reason.tooManyBodyOccurrences ∧
    P.TooLargeFails A .tooManyBodyOccurrences)
  have hsubdef : ∀ c, QDefs P A (paths = true) P.definitions.length c → Qt c ∧ ¬ D4 c := by
    intro c hc
    rw [hpq] at hc
    refine ⟨hQt c ((qprog_iff P A c).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))), ?_⟩
    obtain ⟨d, -, hd⟩ := hc
    rintro ((((h | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) <;>
      first | exact h | (rw [h] at hd; simp [QDef] at hd)
  step with program_loop_spec rp ra P A hin' paths (fun c => Qt c ∧ ¬ D4 c) out4
    (by rw [hql4]; exact hcap4) hsubdef as ⟨out5, new5, hout5, hnew5⟩
  have hcap5 := Cap.stage hcap4 hnew5 hsubdef
  have hql5 : out5.val.length =
      out.val.length + new1.length + new2.length + new3.length + new4.length + new5.length := by
    rw [hout5, List.length_append, hql4]
  -- the pairs of rows
  have hocc' := sh_occs_at rp ra P A hprog sh.occs hsh.occs
  step with index_pairs_spec rp ra hwa (alloc.vec.Vec.deref sh.occs) (occsAt P A)
    (by simpa using hocc') as ⟨i4, hi4⟩
  have hip := indexPairs_eq P A
  rw [← hpl] at hip
  have hlim := INDEX_LIMIT_val
  have hlc2 : indexLimit < planCap := by unfold indexLimit planCap; omega
  have hpi : (i4 > plan.bound.INDEX_LIMIT) ↔ indexLimit < P.indexPairs A := by
    have : (i4 > plan.bound.INDEX_LIMIT) ↔ i4.val > plan.bound.INDEX_LIMIT.val := Iff.rfl
    rw [this, hi4, hlim, hip]
    omega
  let D5 : Reason → Prop := fun c => D4 c ∨ QDefs P A (paths = true) P.definitions.length c
  have hdis6 : ∀ c, (c = Reason.tooManyIndexPairs ∧ indexLimit < P.indexPairs A) → D5 c → False := by
    rintro c ⟨rfl, -⟩ (((((h | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) | ⟨d, -, hd⟩)
    all_goals first | simp at h | simp [QDef] at hd
  have hQi' : ∀ c, (c = Reason.tooManyIndexPairs ∧ indexLimit < P.indexPairs A) → Qt c ∧ ¬ D5 c :=
    fun c h => ⟨hQi c h, fun h' => hdis6 c h h'⟩
  have hql5' : out5.val.length = out.val.length + (new1 ++ new2 ++ new3 ++ new4 ++ new5).length := by
    rw [hql5]; simp only [List.length_append]; omega
  step with push_if (fun c => c = .tooManyIndexPairs ∧ indexLimit < P.indexPairs A) out5
    (i4 > plan.bound.INDEX_LIMIT) plan.reports.Reason.TooManyIndexPairs .tooManyIndexPairs trivial
    (fun c' => by rw [hpi]) (fun c => Qt c ∧ ¬ D5 c)
    (by rw [hql5]; exact hcap5.mono (fun c ⟨h1, h2⟩ => ⟨h1, fun h => h2 (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h)⟩)) hQi' as ⟨out6, new6, hout6, hnew6⟩
  have hR2 : ReasonsAre plan.reports.Rejection.Size (new1 ++ new2) D2 :=
    (hnew1.append hnew2 (fun c h1 h2 => by
      have := h2.1; subst this; simp at h1)).congr (fun c => by simp [D2])
  have hR3 : ReasonsAre plan.reports.Rejection.Size (new1 ++ new2 ++ new3) D3 :=
    hR2.append hnew3 (fun c h h' => hdis3 c h' h)
  have hR4 : ReasonsAre plan.reports.Rejection.Size (new1 ++ new2 ++ new3 ++ new4) D4 :=
    hR3.append hnew4 (fun c h h' => hdis4 c h' h)
  have hR5 : ReasonsAre plan.reports.Rejection.Size (new1 ++ new2 ++ new3 ++ new4 ++ new5) D5 :=
    hR4.append hnew5 (fun c h h' => (hsubdef c h').2 h)
  have hR6 := hR5.append hnew6 (fun c h h' => hdis6 c h' h)
  refine ⟨new1 ++ new2 ++ new3 ++ new4 ++ new5 ++ new6, by
    rw [hout6, hout5, hout4, hout3, hout2, hout1]; simp [List.append_assoc], ?_⟩
  refine hR6.congr (fun c => ?_)
  rw [qprog_iff]
  simp only [D5, D4, D3, D2, hpq, or_assoc, false_or]

end Lemma.Link.RS
