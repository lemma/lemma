module
public import Proofs.Math.ApproximateEnclosureStorage

/-! Scale changes in the logarithm and exponential enclosures. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Ir.Execution
open Lemma.math.naturals (Natural)
open Lemma.math.enclosures (Fraction)
namespace Lemma.Proofs.Approximate.Watch.enclosures

theorem mantissa_of_call (b : Natural) (n : Usize) :
    Corresponds (mantissa_of certified b n)
      (fun slot s => math.enclosures.mantissa_of slot s b n) := by
  unfold mantissa_of math.enclosures.mantissa_of
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as factor
  limb_step Request.replay _ as product
  exact Corresponds.done _

theorem mantissa_call (a b : Natural) :
    Corresponds (mantissa certified a b)
      (fun slot s => math.enclosures.try_mantissa slot s a b) := by
  unfold mantissa math.enclosures.try_mantissa
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun m => ?_
  refine Corresponds.pureCall fun n => ?_
  refine Corresponds.pureCall fun bits => ?_
  limb_step mantissa_of_call b bits as first
  refine Corresponds.pureCall fun fits => ?_
  split_ifs
  · exact Corresponds.done _
  · refine Corresponds.pureCall fun j => ?_
    exact mantissa_of_call b j

theorem half_log_of_power_call (e p : Usize) :
    Corresponds (half_log_of_power certified e p)
      (fun slot s => math.enclosures.half_log_of_power slot s e p) := by
  unfold half_log_of_power math.enclosures.half_log_of_power
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  split_ifs
  · rw [Watch.zero,certified.pass .zero trivial]
    refine Corresponds.pureCall fun z => ?_
    exact Corresponds.done _
  · limb_step inverse_call _ as third
    limb_step area_tangent_series_call third p as series
    refine Corresponds.pureCall fun i => ?_
    limb_step Request.replay _ as factor
    exact Request.replay _

theorem logarithm_call (a b : Natural) (p : Usize) :
    Corresponds (logarithm certified a b p)
      (fun slot s => math.enclosures.try_logarithm slot s a b p) := by
  unfold logarithm math.enclosures.try_logarithm
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step mantissa_call a b as parts
  limb_step Request.replay _ as numerator
  limb_step Request.replay _ as denominator
  limb_step shortened_call numerator denominator p as x
  limb_step half_log_of_power_call parts.exponent p as power
  limb_step area_tangent_series_call x p as series
  limb_step Request.replay _ as sum
  exact Request.replay (.double sum)

theorem exponential_series_call (x : Fraction) (p : Usize) :
    Corresponds (exponential_series certified x p)
      (fun slot s => math.enclosures.exponential_series slot s x p) := by
  unfold exponential_series math.enclosures.exponential_series
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step taylor_call x p as sums
  limb_step Request.replay _ as first
  limb_step Request.replay _ as second
  exact Request.replay _

theorem square_at_call (a : Natural) (p : Usize) :
    Corresponds (square_at certified a p)
      (fun slot s => math.enclosures.square_at slot s a p) := by
  unfold square_at math.enclosures.square_at
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  limb_step Request.replay _ as square
  exact Request.replay _

theorem squared_call (a : Natural) (count p : Usize) :
    Corresponds (squared certified a count p)
      (fun slot s => math.enclosures.squared slot s a count p) := by
  unfold squared squared_loop math.enclosures.squared
  intro value raw
  refine Corresponds.iterate
    (body := fun x => squared_loop.body certified count p x.1 x.2)
    (run := fun x => fun slot s => math.enclosures.squared_loop slot s x.1 count p x.2)
    id ?_ (a,0#usize) value ?_
  · rintro ⟨b,i⟩ result body
    simp only [squared_loop.body] at body
    split at body
    · rename_i h
      obtain ⟨y,step,rest⟩ := (HeapSpec.bind_eq_ok ..).mp body
      obtain ⟨j,inc,finish⟩ := (HeapSpec.bind_eq_ok ..).mp rest
      cases ok_injective finish
      obtain ⟨es,writes,call⟩ := square_at_call b p y step
      refine ⟨es,writes,?_⟩
      intro z tail later
      apply LimbResult.next call later
      · intro M slot s t grant
        rw [math.enclosures.squared_loop,loop.eq_1]
        simp only [math.enclosures.squared_loop.body,h,grant,inc,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,bind_ok,↓reduceIte]
        rfl
      · intro M slot s t reason refused
        rw [math.enclosures.squared_loop,loop.eq_1]
        simp [math.enclosures.squared_loop.body,h,refused,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rename_i h
      cases ok_injective body
      apply Corresponds.finish
      intro M slot s
      rw [math.enclosures.squared_loop,loop.eq_1]
      simp [math.enclosures.squared_loop.body,h]
  · have eq : loop (fun x : Natural × Usize => squared_loop.body certified count p x.1 x.2)
        (a,0#usize) = ok value := by
      exact raw
    rw [eq,bind_ok]
    rfl

theorem exponential_call (x : Fraction) (size : Usize) :
    Corresponds (exponential certified x size)
      (fun slot s => math.enclosures.try_exponential slot s x size) := by
  unfold exponential math.enclosures.try_exponential
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine Corresponds.pureCall fun p => ?_
  refine Corresponds.pureCall fun i => ?_
  refine Corresponds.pureCall fun n => ?_
  limb_step Request.replay (.clone x.above) as above
  limb_step Request.replay _ as factor
  limb_step Request.replay _ as below
  limb_step exponential_series_call ⟨above,below⟩ p as series
  limb_step squared_call series n p as expanded
  refine Corresponds.pureCall fun j => ?_
  exact Request.replay _

end Lemma.Proofs.Approximate.Watch.enclosures
