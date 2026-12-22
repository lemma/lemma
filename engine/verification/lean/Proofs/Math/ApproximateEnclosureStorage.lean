module
public import Proofs.Math.ApproximateSeriesStorage

/-! Composition of the series, reduction and rounding buffers.
The operand order is significant even for a commutative operation:
a refusal while computing the left operand must bypass the right. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir.Execution
open Lemma.math.naturals (Natural)
open Lemma.math.enclosures (Fraction)
namespace Lemma.Proofs.Approximate.Watch.enclosures

theorem inverse_call (x : U32) :
    Corresponds (inverse certified x) (fun slot s => math.enclosures.inverse slot s x) := by
  unfold inverse math.enclosures.inverse
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as unit
  limb_step Request.replay _ as below
  exact Corresponds.done _

theorem scaled_call (a b : Natural) (p : Usize) :
    Corresponds (scaled certified a b p) (fun slot s => math.enclosures.try_scaled slot s a b p) := by
  unfold scaled math.enclosures.try_scaled
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as unit
  limb_step Request.replay _ as units
  limb_step Request.replay _ as d
  exact Corresponds.done _

theorem shortened_call (a b : Natural) (p : Usize) :
    Corresponds (shortened certified a b p)
      (fun slot s => math.enclosures.try_shortened slot s a b p) := by
  unfold shortened math.enclosures.try_shortened
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun n => ?_
  split_ifs
  · limb_step Request.replay (.clone a) as above
    limb_step Request.replay (.clone b) as below
    exact Corresponds.done _
  · limb_step scaled_call a b p as above
    limb_step Request.replay _ as below
    exact Corresponds.done _

theorem arctangent_series_call (x : Fraction) (p : Usize) :
    Corresponds (arctangent_series certified x p)
      (fun slot s => math.enclosures.arctangent_series slot s x p) := by
  unfold arctangent_series math.enclosures.arctangent_series
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step powers_call x p as sums
  exact Request.replay _

theorem area_tangent_series_call (x : Fraction) (p : Usize) :
    Corresponds (area_tangent_series certified x p)
      (fun slot s => math.enclosures.area_tangent_series slot s x p) := by
  unfold area_tangent_series math.enclosures.area_tangent_series
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step powers_call x p as sums
  exact Request.replay _

theorem half_pi_call (p : Usize) :
    Corresponds (half_pi certified p) (fun slot s => math.enclosures.try_half_pi slot s p) := by
  unfold half_pi math.enclosures.try_half_pi
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step inverse_call _ as x
  limb_step arctangent_series_call x p as fifth
  limb_step inverse_call _ as y
  limb_step arctangent_series_call y p as rest
  limb_step Request.replay _ as eight
  limb_step Request.replay _ as multiple
  limb_step Request.replay (.double rest) as remainder
  exact Request.replay _

theorem arctangent_upper_call (a b : Natural) (p : Usize) :
    Corresponds (arctangent_upper certified a b p)
      (fun slot s => math.enclosures.arctangent_upper slot s a b p) := by
  unfold arctangent_upper math.enclosures.arctangent_upper
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.double a) as twiceA
  limb_step Request.replay _ as numerator
  limb_step Request.replay (.double b) as twiceB
  limb_step Request.replay _ as denominator
  limb_step shortened_call numerator denominator p as x
  limb_step inverse_call _ as half
  limb_step arctangent_series_call half p as first
  limb_step arctangent_series_call x p as rest
  exact Request.replay _

theorem arctangent_unit_call (a b : Natural) (p : Usize) :
    Corresponds (arctangent_unit certified a b p)
      (fun slot s => math.enclosures.arctangent_unit slot s a b p) := by
  unfold arctangent_unit math.enclosures.arctangent_unit
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay (.double a) as twice
  refine Corresponds.pureCall fun test => ?_
  split_ifs
  · limb_step shortened_call a b p as x
    exact arctangent_series_call x p
  · exact arctangent_upper_call a b p

theorem arctangent_call (a b : Natural) (p : Usize) :
    Corresponds (arctangent certified a b p)
      (fun slot s => math.enclosures.try_arctangent slot s a b p) := by
  unfold arctangent math.enclosures.try_arctangent
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun test => ?_
  split_ifs
  · exact arctangent_unit_call a b p
  · limb_step half_pi_call p as quarter
    limb_step arctangent_unit_call b a p as angle
    exact Request.replay _

theorem arccosine_call (a b : Natural) (p : Usize) :
    Corresponds (arccosine certified a b p)
      (fun slot s => math.enclosures.try_arccosine slot s a b p) := by
  unfold arccosine math.enclosures.try_arccosine
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as difference
  limb_step Request.replay _ as sum
  refine Corresponds.pureCall fun i => ?_
  limb_step scaled_call difference sum i as square
  limb_step sealed_call _ _ as root
  limb_step Request.replay _ as unit
  limb_step arctangent_unit_call root unit p as half
  exact Request.replay (.double half)

theorem angle_call (a : Natural) (c t : Bool) (p : Usize) :
    Corresponds (angle certified a c t p)
      (fun slot s => math.enclosures.angle slot s a c t p) := by
  unfold angle math.enclosures.angle
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as unit
  limb_step taylor_call ⟨a,unit⟩ p as sums
  limb_step Request.replay _ as sine
  limb_step Request.replay _ as cosine
  exact Corresponds.done _

theorem turns_call (a b : Natural) (p : Usize) :
    Corresponds (turns certified a b p)
      (fun slot s => math.enclosures.try_turns slot s a b p) := by
  unfold turns math.enclosures.try_turns
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as division
  refine Corresponds.pureCall fun n => ?_
  refine Corresponds.pureCall fun fine => ?_
  limb_step scaled_call a b fine as units
  limb_step half_pi_call fine as quarter
  limb_step Request.replay _ as turns
  limb_step Request.replay _ as rest
  refine Corresponds.pureCall fun c => ?_
  refine Corresponds.pureCall fun t => ?_
  exact angle_call rest c t p

end Lemma.Proofs.Approximate.Watch.enclosures
