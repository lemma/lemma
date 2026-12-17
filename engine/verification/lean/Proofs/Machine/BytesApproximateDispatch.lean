module
public import Proofs.Machine.BytesApproximateReplay
public import Proofs.Machine.BytesScalar

/-! The monitor and the generated arithmetic return the very same approximation
before the primitive converts it to a value or a fault. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.Proofs.Approximate
open Lemma.math.rationals (Rational)
open Lemma.math.approximate (Approximation)

namespace Lemma.Machine.GlobalBytes

def ApproximationPath (k : primitives.Kind) (actual observed : Result Approximation)
    (out : primitives.Applied) :=
  ∃ r, actual = ok r ∧ observed = ok r ∧ primitives.approximated k r = ok out

theorem approximationPath {k actual observed out} {post : Approximation → Prop}
    (total : observed ⦃ post ⦄) (same : Replays observed actual)
    (call : Std.bind actual (primitives.approximated k) = ok out) :
    ApproximationPath k actual observed out := by
  obtain ⟨r,run,-⟩ := spec_imp_exists total
  have original := same r run
  rw [original,bind_ok] at call
  exact ⟨r,original,run,call⟩

def ApproximatePower (k : primitives.Kind) (a b : Rational) (out : primitives.Applied) :=
  ApproximationPath k (math.approximate.power a b) (Watch.approximate.power physicalMonitor a b) out

theorem approximatePower {k a b out} (ha : Operand a) (hb : Operand b)
    (call : Std.bind (math.approximate.power a b) (primitives.approximated k) = ok out) :
    ApproximatePower k a b out :=
  approximationPath (power_spec_monitored physicalMonitor ha hb) Replays.approximate.power call

def FunctionPath (op : ir.syntax.Op) (a : Rational) (out : primitives.Applied) : Prop :=
  match op with
  | .Sqrt => ∃ r, math.quadratic.square_root a = ok r ∧
      Watch.quadratic.square_root physicalMonitor a = ok r ∧ RootResult (Rational.value a) r ∧
      primitives.square_root a = ok out ∧ ∀ p, r = .Radical p → ClonePath a
  | .Sin => ApproximationPath .Num (math.approximate.sin a)
      (Watch.approximate.sin physicalMonitor a) out
  | .Cos => ApproximationPath .Num (math.approximate.cos a)
      (Watch.approximate.cos physicalMonitor a) out
  | .Tan => ApproximationPath .Num (math.approximate.tan a)
      (Watch.approximate.tan physicalMonitor a) out
  | .Asin => ApproximationPath .Num (math.approximate.asin a)
      (Watch.approximate.asin physicalMonitor a) out
  | .Acos => ApproximationPath .Num (math.approximate.acos a)
      (Watch.approximate.acos physicalMonitor a) out
  | .Atan => ApproximationPath .Num (math.approximate.atan a)
      (Watch.approximate.atan physicalMonitor a) out
  | .Log => ApproximationPath .Num (math.approximate.log a)
      (Watch.approximate.log physicalMonitor a) out
  | .Exp => ApproximationPath .Num (math.approximate.exp a)
      (Watch.approximate.exp physicalMonitor a) out
  | _ => True

theorem functionPath {op a d out} (ha : Operand a)
    (call : primitives.number op a d = ok out) : FunctionPath op a out := by
  obtain ⟨one,make,-⟩ := rationals_one_ok
  simp only [primitives.number,make,bind_ok] at call
  cases op <;> try exact True.intro
  case Sqrt =>
    obtain ⟨r,run,result⟩ := spec_imp_exists (square_root_classification_monitored physicalMonitor ha)
    exact ⟨r,Replays.quadratic.square_root r run,run,result,call,fun _ _ => clonePath (rationalRoom ha)⟩
  case Sin =>
    exact approximationPath (sin_spec_monitored physicalMonitor ha)
      Replays.approximate.sin call
  case Cos =>
    exact approximationPath (cos_spec_monitored physicalMonitor ha)
      Replays.approximate.cos call
  case Tan =>
    exact approximationPath (tan_spec_monitored physicalMonitor ha)
      Replays.approximate.tan call
  case Asin =>
    exact approximationPath (asin_spec_monitored physicalMonitor ha)
      Replays.approximate.asin call
  case Acos =>
    exact approximationPath (acos_spec_monitored physicalMonitor ha)
      Replays.approximate.acos call
  case Atan =>
    exact approximationPath (atan_spec_monitored physicalMonitor ha)
      Replays.approximate.atan call
  case Log =>
    exact approximationPath (log_spec_monitored physicalMonitor ha)
      Replays.approximate.log call
  case Exp =>
    exact approximationPath (exp_spec_monitored physicalMonitor ha)
      Replays.approximate.exp call

end Lemma.Machine.GlobalBytes
