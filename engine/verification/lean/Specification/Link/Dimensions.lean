module
public import Specification.Link.Steps

/-! The dimensions that the rules of units compute (`engine/src/core/eval/context.rs`) as the dimensions of
the specification (package F1).

`Ctx::dimension_of_measure` and `Ctx::factors_dimension` give a dimension in `i128`: a sum of up to
2^32 factors, each an exponent of an `i64` to the dimension of a measure (exponents within 1,024),
is below 2^127. `Ctx::factors_dimension_narrow` is the dimension of an `i64` when its exponents are
of an `i64`, as the dimension of the unit of a typed place is. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The dimension that a list of measures and exponents in `i128` stands for: sorted by measure,
no exponent zero. -/
def DimWide (v : List (Usize × Int)) (d : Dimension) : Prop :=
  (v.map (·.1.val)).Pairwise (· < ·) ∧ (∀ p ∈ v, p.1.val < nameLimit ∧ p.2 ≠ 0) ∧
    ∀ m, d m = ((v.find? fun p => p.1.val == m).map fun p => p.2).getD 0

/-- `Ctx::dimension_of_measure` is `Program.dim`. -/
def Helper.dimOfMeasure : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (m : Usize),
    StepEnvCore ctx heap c L memo es →
    ∃ r, eval.context.Ctx.dimension_of_measure ctx m = .ok r ∧
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.dim m.val)

/-- `Ctx::factors_dimension` is `Program.factorsDim`, for fewer than 2^32 factors: the sum of the
exponents times the dimensions of the measures does not overflow `i128`. (A slice of more than 2^54
factors would overflow, which no request has.) -/
def Helper.factorsDim : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c L memo es → fs.val.length < nameLimit →
    List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl →
    ∃ r, eval.context.Ctx.factors_dimension ctx fs = .ok r ∧
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.factorsDim fl)

/-- `Ctx::factors_dimension_narrow` is `Program.factorsDim`, when its exponents are of an `i64`. -/
def Helper.factorsDimNarrow : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c L memo es → fs.val.length < nameLimit →
    List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl →
    (c.prog.factorsDim fl).Fits64 →
    ∃ r, eval.context.Ctx.factors_dimension_narrow ctx fs = .ok r ∧
      DimListRep r.val (c.prog.factorsDim fl)

end Lemma.Link
