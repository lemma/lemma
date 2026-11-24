import Proofs.Approximations
import Proofs.Irrational
import Specification.Written

/-! What the approximate functions of the generated types are written for (`CORE.md` 8.3). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning Specification

variable {p : Program} {request : Request} {frames : List Frame}

/-! ### What is not decided -/

theorem zero_fits : Fits 0 :=
  ⟨Nat.two_pow_pos _, Nat.one_lt_two_pow (by decide)⟩

/-- Whether a result is not decided does not depend on its kind. -/
theorem undecided_kind (kind kind' : ℚ → Val) (x : Result math.approximate.Approximation) :
    approximated kind x = .veto (.computation .NotDecided) ↔
      approximated kind' x = .veto (.computation .NotDecided) := by
  unfold approximated
  split_ifs with h
  · generalize h.choose = r
    cases r <;> simp [approximation]
  · simp

/-- The result is not decided, and it is not rational. -/
def Undecided (f : ℝ) (o : Out) : Prop :=
  o = .veto (.computation .NotDecided) ∧ Irrational f

theorem evaluated_decided {kind : ℚ → Val} {f : ℝ} {o : Out} (h : Evaluated kind f o)
    (hf : ¬ ∃ m : ℤ, |f * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) :
    o ≠ .veto (.computation .NotDecided) := by
  rcases h with ⟨y, rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hn⟩
  · simp
  · simp
  · unfold Specification.Approximate.NearHalf Specification.Approximate.halfWidth at hn
    exact absurd hn hf

theorem approximated_decided {kind : ℚ → Val} {f : ℝ} {D D' : Prop} {o : Out}
    (h : Approximated kind f D o) (hD : D' → D) (hd : D')
    (hf : ¬ ∃ m : ℤ, |f * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) :
    o ≠ .veto (.computation .NotDecided) :=
  evaluated_decided (h.1 (hD hd)) hf

theorem approximated_some {o : Out} (h : o ≠ .veto (.computation .NotDecided)) :
    some o ≠ some (.veto (.computation .NotDecided)) :=
  fun h' => h (Option.some.inj h')

/-! ### The outcomes -/

theorem approximation_means {kind : Meaning.Amount} {op : Meaning.Operator} {x y : ℚ} {o : Out}
    (hz : ¬ (op = .power ∧ x = 0 ∧ y < 0))
    (hin : Meaning.InDomain op x y →
      Evaluated (amount (writtenAmount kind)) (Meaning.realOf op x y) o ∨
        Undecided (Meaning.realOf op x y) o)
    (hout : ¬ Meaning.InDomain op x y → o = .veto (.computation .OutsideDomain))
    (hp : precision op x y ↔ o ≠ .veto (.computation .NotDecided)) :
    WrittenOut p request frames o (Meaning.approximate precision kind op x y) := by
  have hlimit : ∀ q, Fits q ↔ Meaning.Fits q := fun _ => by
    unfold Specification.Fits Specification.Within Meaning.Fits
    rw [show exactBits = Meaning.bits from rfl]
  have hround : Specification.Approximate.Rounded (Meaning.realOf op x y) =
      Meaning.rounded (Meaning.realOf op x y) := rfl
  have hamount : ∀ q, WrittenValue p request frames (amount (writtenAmount kind) q)
      (Meaning.amount kind q) := fun q => by
    cases kind
    · exact .number
    · exact .ratio
  have hundecided : Undecided (Meaning.realOf op x y) o → Meaning.InDomain op x y →
      WrittenOut p request frames o (Meaning.approximate precision kind op x y) := by
    rintro ⟨rfl, hi⟩ hd
    unfold Meaning.approximate
    rw [ite_eq_right hz, ite_eq_left hd, dite_eq_right (fun ⟨q, hq⟩ => hi ⟨q, hq⟩),
      ite_eq_right (fun h => hp.mp h rfl)]
    exact .computation .notDecided
  by_cases hd : Meaning.InDomain op x y
  · rcases hin hd with h | h
    · rcases h with ⟨q, rfl, hfit, hq | ⟨hi, rfl⟩⟩ | ⟨rfl, ⟨q, hq, hfit⟩ | ⟨hi, hfit⟩⟩ | ⟨ho, hi, _⟩
      · unfold Meaning.approximate
        have hr : ∃ q : ℚ, (q : ℝ) = Meaning.realOf op x y := ⟨q, hq⟩
        have hc : hr.choose = q := Rat.cast_injective (hr.choose_spec.trans hq.symm)
        rw [ite_eq_right hz, ite_eq_left hd, dite_eq_left hr, hc]
        unfold Meaning.exact
        rw [ite_eq_left ((hlimit _).mp hfit)]
        exact .value (hamount _)
      · unfold Meaning.approximate
        rw [ite_eq_right hz, ite_eq_left hd, dite_eq_right (fun ⟨q, hq⟩ => hi ⟨q, hq⟩),
          ite_eq_left (hp.mpr (by simp)), ← hround]
        unfold Meaning.exact
        rw [ite_eq_left ((hlimit _).mp hfit)]
        exact .value (hamount _)
      · unfold Meaning.approximate
        have hr : ∃ q : ℚ, (q : ℝ) = Meaning.realOf op x y := ⟨q, hq⟩
        have hc : hr.choose = q := Rat.cast_injective (hr.choose_spec.trans hq.symm)
        rw [ite_eq_right hz, ite_eq_left hd, dite_eq_left hr, hc]
        unfold Meaning.exact
        rw [ite_eq_right (fun h => hfit ((hlimit _).mpr h))]
        exact .computation .beyondExact
      · unfold Meaning.approximate
        rw [ite_eq_right hz, ite_eq_left hd, dite_eq_right (fun ⟨q, hq⟩ => hi ⟨q, hq⟩),
          ite_eq_left (hp.mpr (by simp)), ← hround]
        unfold Meaning.exact
        rw [ite_eq_right (fun h => hfit ((hlimit _).mpr h))]
        exact .computation .beyondExact
      · exact hundecided ⟨ho, hi⟩ hd
    · exact hundecided h hd
  · rw [hout hd]
    unfold Meaning.approximate
    rw [ite_eq_right hz, ite_eq_right hd]
    exact .computation .outsideDomain

/-- A function of one operand. -/
theorem one_means {op : Meaning.Operator} {x : ℚ} {D : Prop} {o : Out} (hop : op ≠ .power)
    (hx : Fits x)
    (hp : precision op x 0 = (Fits x → Fits 0 → some o ≠ some (.veto (.computation .NotDecided))))
    (hD : D ↔ Meaning.InDomain op x 0)
    (h : Approximated .number (Meaning.realOf op x 0) D o ∨
      Undecided (Meaning.realOf op x 0) o ∧ Meaning.InDomain op x 0) :
    WrittenOut p request frames o (Meaning.approximate precision .number op x 0) := by
  refine approximation_means (fun hz => hop hz.1) (fun hd => ?_) (fun hd => ?_) ?_
  · rcases h with h | h
    · exact .inl (h.1 (hD.mpr hd))
    · exact .inr h.1
  · rcases h with h | h
    · exact h.2 fun h' => hd (hD.mp h')
    · exact absurd h.2 hd
  · rw [hp]
    exact ⟨fun h' ho => h' hx zero_fits (congrArg some ho), fun h' _ _ => approximated_some h'⟩

/-- A tangent is not decided next to a pole only where it is not rational. -/
theorem tan_undecided {x : ℚ} {o : Out} (ho : o = .veto (.computation .NotDecided))
    (hn : Specification.Approximate.NearPole x) : Undecided (Real.tan x) o := by
  refine ⟨ho, irrational_tan_rat x ?_⟩
  rintro rfl
  unfold Specification.Approximate.NearPole Specification.Approximate.poleWidth at hn
  norm_num at hn

theorem power_means {kind : Meaning.Amount} {x y : ℚ} (hx : Fits x) (hy : Fits y) :
    WrittenOut p request frames
      (approximated (amount (writtenAmount kind))
        (math.approximate.power (representation x) (representation y)))
      (Meaning.approximate precision kind .power x y) := by
  have h := power_approximates (amount (writtenAmount kind)) hx hy
  by_cases hz : x = 0 ∧ y < 0
  · rw [ite_eq_left hz] at h
    rw [h]
    unfold Meaning.approximate
    rw [ite_eq_left ⟨rfl, hz⟩]
    exact .computation .divisionByZero
  · rw [ite_eq_right hz] at h
    refine approximation_means (fun h' => hz h'.2) (fun hd => .inl (h.1 hd)) (fun hd => h.2 hd) ?_
    rw [ne_eq, undecided_kind _ .number]
    exact ⟨fun h' ho => h' hx hy (congrArg some ho), fun h' _ _ => approximated_some h'⟩

theorem one_operand {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws) :
    (∃ x, vs = [.number x] ∧ ws = [.number x]) ∨
      (∀ x, vs ≠ [.number x]) ∧ ∀ x, ws ≠ [.number x] := by
  by_cases hv : ∃ x, vs = [.number x]
  · obtain ⟨x, rfl⟩ := hv
    cases h with
    | cons ha hrest =>
      cases hrest
      cases ha
      exact .inl ⟨x, rfl, rfl⟩
  · refine .inr ⟨fun x hx => hv ⟨x, hx⟩, ?_⟩
    rintro x rfl
    cases h with
    | cons ha hrest =>
      cases hrest
      cases ha
      exact hv ⟨x, rfl⟩

theorem approximates_other {op : Operator} {vs : List Val} (hop : op ≠ .Power)
    (h : ∀ x, vs ≠ [.number x]) : approximates op vs = none := by
  unfold approximates
  split
  all_goals first | rfl | exact absurd rfl (h _) | exact absurd rfl hop

theorem approximate_other {op : Meaning.Operator} {ws : List Meaning.Value} (hop : op ≠ .power)
    (h : ∀ x, ws ≠ [.number x]) : Meaning.applyApproximate precision op ws = none := by
  unfold Meaning.applyApproximate
  split
  all_goals first | rfl | exact absurd rfl (h _) | exact absurd rfl hop

/-- 8.3: the approximate functions, on operands within the limit. -/
theorem approximates_means {op : Meaning.Operator} {vs : List Val} {ws : List Meaning.Value}
    (h : List.Forall₂ (WrittenValue p request frames) vs ws)
    (hfits : ∀ q, (.number q ∈ vs ∨ .ratio q ∈ vs) → Fits q) :
    match approximates (writtenOperator op) vs, Meaning.applyApproximate precision op ws with
    | some o, some o' => WrittenOut p request frames o o'
    | none, none => True
    | _, _ => False := by
  have one : ∀ {op : Meaning.Operator}, op ≠ .power → writtenOperator op ≠ .Power →
      (∀ {x : ℚ}, Fits x → match approximates (writtenOperator op) [.number x],
          Meaning.applyApproximate precision op [.number x] with
        | some o, some o' => WrittenOut p request frames o o'
        | none, none => True
        | _, _ => False) →
      match approximates (writtenOperator op) vs, Meaning.applyApproximate precision op ws with
      | some o, some o' => WrittenOut p request frames o o'
      | none, none => True
      | _, _ => False := by
    intro op hop hop' hone
    rcases one_operand h with ⟨x, rfl, rfl⟩ | ⟨hv, hw⟩
    · exact hone (hfits x (.inl (List.mem_singleton.mpr rfl)))
    · rw [approximates_other hop' hv, approximate_other hop hw]
      trivial
  have habs : ∀ {x : ℚ}, |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1 := fun {x} => abs_le
  cases op
  case sqrt =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (sqrt_approximates .number hx).1)
  case sin =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (sin_approximates .number hx))
  case cos =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (cos_approximates .number hx))
  case tan =>
    refine one nofun nofun fun {x} hx => ?_
    refine one_means nofun hx rfl Iff.rfl ((tan_approximates .number hx).imp id ?_)
    exact fun ⟨ho, hn⟩ => ⟨tan_undecided ho hn, trivial⟩
  case asin =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl habs (.inl (asin_approximates .number hx))
  case acos =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl habs (.inl (acos_approximates .number hx))
  case atan =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (atan_approximates .number hx))
  case log =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (log_approximates .number hx))
  case exp =>
    refine one nofun nofun fun {x} hx => ?_
    exact one_means nofun hx rfl Iff.rfl (.inl (exp_approximates .number hx))
  case power =>
    cases h with
    | nil => trivial
    | cons ha hrest =>
      cases hrest with
      | nil => cases ha <;> trivial
      | cons hb hrest =>
        cases hrest with
        | cons _ _ => cases ha <;> cases hb <;> trivial
        | nil =>
          cases ha <;> cases hb
          case number.number x y =>
            exact power_means (kind := .number) (hfits x (by simp)) (hfits y (by simp))
          case number.ratio x y =>
            exact power_means (kind := .number) (hfits x (by simp)) (hfits y (by simp))
          case ratio.number x y =>
            exact power_means (kind := .ratio) (hfits x (by simp)) (hfits y (by simp))
          case ratio.ratio x y =>
            exact power_means (kind := .ratio) (hfits x (by simp)) (hfits y (by simp))
          all_goals trivial
  all_goals trivial

theorem precision_faithful : PrecisionFaithful := by
  intro op x y hd hf hc
  cases op
  case sqrt =>
    exact fun hx _ => approximated_some (sqrt_approximates .number hx).2
  case sin =>
    exact fun hx _ => approximated_some
      (approximated_decided (sin_approximates .number hx) id trivial hf)
  case cos =>
    exact fun hx _ => approximated_some
      (approximated_decided (cos_approximates .number hx) id trivial hf)
  case tan =>
    intro hx _
    refine approximated_some ?_
    rcases tan_approximates .number hx with h | ⟨_, hn⟩
    · exact approximated_decided h id trivial hf
    · unfold Specification.Approximate.NearPole Specification.Approximate.poleWidth at hn
      have hc' := hc rfl
      norm_num at hn hc'
      linarith
  case asin =>
    exact fun hx _ => approximated_some
      (approximated_decided (asin_approximates .number hx) abs_le.mpr hd hf)
  case acos =>
    exact fun hx _ => approximated_some
      (approximated_decided (acos_approximates .number hx) abs_le.mpr hd hf)
  case atan =>
    exact fun hx _ => approximated_some
      (approximated_decided (atan_approximates .number hx) id trivial hf)
  case log =>
    exact fun hx _ => approximated_some
      (approximated_decided (log_approximates .number hx) id hd hf)
  case exp =>
    exact fun hx _ => approximated_some
      (approximated_decided (exp_approximates .number hx) id trivial hf)
  case power =>
    intro hx hy
    refine approximated_some ?_
    have h := power_approximates .number hx hy
    by_cases hz : x = 0 ∧ y < 0
    · rw [ite_eq_left hz] at h
      rw [h]
      simp
    · rw [ite_eq_right hz] at h
      exact approximated_decided h id hd hf
  all_goals
    intro _ _ h
    exact nomatch (show (none : Option Out) = some _ from h)

end Lemma.Proofs
