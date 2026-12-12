module
public import Proofs.Reasons.SizeProgram
public import Proofs.Reasons.SizeProgramReports
public import Proofs.Plan.BoundSum

/-! `steps_reports`: the reasons of the steps of a program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem steps_report_spec (out : alloc.vec.Vec plan.reports.Report)
    (reason : plan.reports.Reason) (hroom : out.val.length < Usize.max) :
    plan.steps_reasons.steps_report out reason ⦃ out' => out'.val = out.val ++
      [({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Steps,
          reason := reason, secondary := false } : plan.reports.Report)] ⦄ := by
  unfold plan.steps_reasons.steps_report
  step with alloc.vec.Vec.push_spec out _ hroom as ⟨out', h⟩
  exact h

/-- A report that is pushed when a condition holds, of one reason that holds exactly then. -/
theorem push_if_steps (Q : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (p : Prop) [Decidable p] (reason : plan.reports.Reason) (c : Reason) (hrep : ReasonRep reason c)
    (hQ : ∀ c', Q c' ↔ (c' = c ∧ p)) (Qt : Reason → Prop)
    (hcap : Cap out.val.length Qt) (hsub : ∀ c', Q c' → Qt c') :
    (if p then plan.steps_reasons.steps_report out reason else ok out) ⦃ out1 =>
      ∃ new, out1.val = out.val ++ new ∧ ReasonsAre plan.reports.Rejection.Steps new Q ⦄ := by
  by_cases h : p
  · simp only [h, ↓reduceIte]
    have hroom := hcap.lt (hsub c ((hQ c).mpr ⟨rfl, h⟩))
    step with steps_report_spec out _ hroom as ⟨out1, hout1⟩
    refine ⟨_, hout1, ?_⟩
    exact (ReasonsAre.single plan.reports.Rejection.Steps
      ({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Steps,
         reason := reason, secondary := false } : plan.reports.Report) c rfl rfl rfl hrep).congr
      (fun c' => ⟨fun h' => (hQ c').mpr ⟨h', h⟩, fun h' => ((hQ c').mp h').1⟩)
  · simp only [h, ↓reduceIte]
    apply (spec_ok _).mpr
    exact ⟨[], by simp, (ReasonsAre.nil _).congr (fun c' => ⟨False.elim, fun h' => h ((hQ c').mp h').2⟩)⟩

/-- The reasons of the steps. -/
def QSteps (P : Program) (A : Annotations) (L : Limits) : Reason → Prop := fun c =>
  Spot.Fails P A L .steps .program c ∧ (c.InExpression → ¬ P.TooManyOccurrences A) ∧
    (c.WalksExpression → Spot.RootFits P A .program)

theorem qSteps_iff (P : Program) (A : Annotations) (L : Limits) (c : Reason) :
    QSteps P A L c ↔ ((c = .boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) ∨
      (c = .boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) ∨
      (c = .roomAboveLimit ∧ RankedProgram P A ∧ ¬ P.queryRoom A L.rows ≤ Room.roomCap) ∨
      (∃ d l D m dim, c = .unitSpanTooLarge d l ∧ P.definitions[d]? = some D ∧
        D.member l = some m ∧ Hnf.amountDim m.ty = some dim ∧
        ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim))) := by
  unfold QSteps
  simp only [Spot.Fails]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_, ?_⟩
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ <;>
        simp [Reason.InExpression]
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ <;>
        simp [Reason.WalksExpression]

theorem steps_reports_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (hin : PlanInputs rp ra P A)
    (rl : plan.reports.Limits) (hrl : LimitsRep rl L) (sh : plan.Shared)
    (hsh : SharedOccsFrames rp ra P A L sh) (Qt : Reason → Prop)
    (out : alloc.vec.Vec plan.reports.Report) (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QSteps P A L c → Qt c)
    (hroomOk : RankedProgram P A → P.queryRoom A L.rows ≤ Room.roomCap)
    (hhnfOk : P.HnfRoom A) :
    plan.steps_reasons.steps_reports rp rl sh plan.reports.Spot.Program out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ReasonsAre plan.reports.Rejection.Steps new (QSteps P A L) ⦄ := by
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hin' : PlanInputs rp ra P A := ⟨hprog, hwp, hann, hwa, hrep, harep⟩
  unfold plan.steps_reasons.steps_reports
  dsimp only
  obtain ⟨b, hb, hbv⟩ := Decide.programBound_proof rp ra P A (alloc.vec.Vec.deref sh.occs)
    (alloc.vec.Vec.deref sh.frames) L.rows hin' (by simpa using hsh.occs) (by simpa using hsh.frames)
  rw [hb]
  simp only [lift]
  have hcast : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := cast_usize_u128
  have hsteps : rl.steps.val = L.steps := hrl.1.1
  have hlt : L.steps < nameLimit := hrl.1.2
  have hcap1 : nameLimit < planCap := by unfold nameLimit planCap; omega
  have hL := LONGEST_val
  have hcap2 : longest < planCap := by unfold longest planCap; omega
  have hp1 : (b > UScalar.cast .U128 rl.steps) ↔ ¬ P.bound A L.rows ≤ L.steps := by
    have : (b > UScalar.cast .U128 rl.steps) ↔ b.val > (UScalar.cast .U128 rl.steps).val := Iff.rfl
    rw [this, hbv, hcast, hsteps]
    show min (P.bound A L.rows) planCap > L.steps ↔ _
    omega
  have hp2 : (b > UScalar.cast .U128 plan.bound.LONGEST) ↔ ¬ P.bound A L.rows ≤ longest := by
    have : (b > UScalar.cast .U128 plan.bound.LONGEST) ↔
        b.val > (UScalar.cast .U128 plan.bound.LONGEST).val := Iff.rfl
    rw [this, hbv, hcast, hL]
    show min (P.bound A L.rows) planCap > longest ↔ _
    omega
  have hQ1 : ∀ c, QSteps P A L c → Qt c := hQt
  have hs1 : ∀ c, (c = Reason.boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) → Qt c := fun c h =>
    hQt c ((qSteps_iff P A L c).mpr (Or.inl h))
  have hs2 : ∀ c, (c = Reason.boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) → Qt c := fun c h =>
    hQt c ((qSteps_iff P A L c).mpr (Or.inr (Or.inl h)))
  step with push_if_steps (fun c => c = .boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) out
    (b > UScalar.cast .U128 rl.steps) plan.reports.Reason.BoundAboveSteps .boundAboveSteps trivial
    (fun c' => by rw [hp1]) Qt hcap hs1 as ⟨out1, new1, hout1, hnew1⟩
  have hcap0 : Cap out.val.length (fun c => Qt c ∧ ¬ (fun _ => False) c) := hcap.mono (fun _ h => h.1)
  have hcapA := Cap.stage hcap0 hnew1 (fun c h => ⟨hs1 c h, fun h => h⟩)
  have hql1 : out1.val.length = out.val.length + new1.length := by rw [hout1]; simp
  have hdis : ∀ c, (c = Reason.boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) →
      ((fun _ => False) c ∨ (c = Reason.boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps)) → False := by
    rintro c ⟨rfl, -⟩ (h | ⟨h, -⟩) <;> simp at h
  step with push_if_steps (fun c => c = .boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) out1
    (b > UScalar.cast .U128 plan.bound.LONGEST) plan.reports.Reason.BoundAboveLongest
    .boundAboveLongest trivial (fun c' => by rw [hp2])
    (fun c => Qt c ∧ ¬ ((fun _ => False) c ∨ (c = Reason.boundAboveSteps ∧
      ¬ P.bound A L.rows ≤ L.steps)))
    (by rw [hql1]; exact hcapA) (fun c h => ⟨hs2 c h, fun h' => hdis c h h'⟩)
    as ⟨out2, new2, hout2, hnew2⟩
  refine ⟨new1 ++ new2, by rw [hout2, hout1]; simp, ?_⟩
  refine (hnew1.append hnew2 (fun c h h' => hdis c h' (Or.inr h))).congr (fun c => ?_)
  rw [qSteps_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨-, hr, h⟩ | ⟨d, l, D, m, dim, -, hD, hm, hdim, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hroomOk hr) h
    · exact absurd (hhnfOk d l D m dim hD hm hdim) h

end Lemma.Link.RS
