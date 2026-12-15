module
public import Proofs.Machine.BytesStep
public import Proofs.Apply.Rule
public import Proofs.Steps.GivenAmountDefs

/-! Package M (the machine): the sizes of units that `sizes_of` (units.rs:54) pushes, at its two
calls, fit in bytes with no premise beyond the context of the call. The loop pushes a size only while
the values are as many as the exponents (`count`), so it pushes at most `count`; at both calls
`count` is the number of factors, below `nameLimit`:

- `unit_out` (steps.rs:205, the rule of a unit): the factors of an expression of the program
  (`Expr.Counted` of a representable context, `counted_expr`);
- `supplied_out` (given.rs:706, a supplied amount): the factors of a value of the request (its cost,
  the premise `hcost` of `AmOk`, `gs_amount_len`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.Lists

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- **The loop of `sizes_of`** as `sizes_of heap vs count` starts it: for a count below `nameLimit`
the sizes it pushes fit. When the values are as many as the exponents, at most the values are
pushed (`sizesOfLoop_fits`); otherwise the loop stops at once with no size. -/
theorem sizesOf_call_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize)
    (hc : count.val < nameLimit) :
    eval.units.sizes_of_loop heap vs (alloc.vec.Vec.new math.rationals.Rational)
      (decide (Slice.len vs = count)) 0#usize ⦃ r => VecFits r.1.val.length rationalBytes ⦄ := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  have hl1 := Slice.len_val vs
  by_cases h : Slice.len vs = count
  · have hxs : xs.length ≤ 2 ^ 52 := by
      have hv := congrArg UScalar.val h
      have hsl : vs.length = vs.val.length := rfl
      unfold nameLimit at hc
      omega
    refine sizesOfLoop_fits hvs count _ _ 0#usize (by simp) (by simp [alloc.vec.Vec.new]) ?_ ?_ hxs
    · intro _
      refine ⟨by have := congrArg UScalar.val h; simpa [Slice.len_val] using this, [], by simp,
        by simp [alloc.vec.Vec.new]⟩
    · intro hf
      exact absurd (by simpa using h) (by simpa using hf)
  · have hd : decide (Slice.len vs = count) = false := by simpa using h
    rw [hd]
    unfold eval.units.sizes_of_loop
    apply loop.spec_decr_nat
      (measure := fun (_ : alloc.vec.Vec math.rationals.Rational × Bool × Usize) => 0)
      (inv := fun q => q.1.val.length = 0 ∧ q.2.1 = false)
    · rintro ⟨w, o, j⟩ ⟨hw, ho⟩
      simp only at hw ho
      subst ho
      unfold eval.units.sizes_of_loop.body
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [hw]
      exact keyed_vec_fits (by omega) (by simp [rationalBytes, cellBytes])
    · exact ⟨by simp [alloc.vec.Vec.new], rfl⟩

/-- **`sizes_of` of `unit_out`** (the rule of a unit, steps.rs:205): the exponents are those of the
factors `fl` of a unit of the program, so the sizes fit at every call, on any heap. -/
theorem unitOut_sizes_fits {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {L : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    {fl : List (Expr × Nat × Nat × Int)} (henv : StepEnv ctx heap c L memo es)
    (hhas : c.prog.HasExpr (.unit fl)) {heap1 : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep ctx.program.exprs.nodes.val heap1 vs xs) {exps : Slice I64}
    (hexps : exps.val.map (·.val) = fl.map (·.2.2.2)) :
    eval.units.sizes_of_loop heap1 vs (alloc.vec.Vec.new math.rationals.Rational)
      (decide (Slice.len vs = Slice.len exps)) 0#usize
      ⦃ r => VecFits r.1.val.length rationalBytes ⦄ := by
  have hcnt := Lemma.Link.Apply.counted_expr henv.2.2.1 hhas
  have hfl : fl.length < nameLimit := by simpa [Expr.parts] using hcnt.1
  have hel : exps.val.length = fl.length := by simpa using congrArg List.length hexps
  refine sizesOf_call_fits hvs _ ?_
  rw [Slice.len_val]
  have hsl : exps.length = exps.val.length := rfl
  omega

/-- **`sizes_of` of `supplied_out`** (a supplied amount, given.rs:706): the exponents are those of
the factors of the amount that the request supplies (`AmOk`, the context of `reads_amount`), so the
sizes fit at every call, on any heap. -/
theorem suppliedOut_sizes_fits (A : AmIn) (hOk : AmOk A) {heap1 : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep A.nodes heap1 vs xs) {exps : Slice I64}
    (hexps : exps.val.map (·.val) = A.exps) :
    eval.units.sizes_of_loop heap1 vs (alloc.vec.Vec.new math.rationals.Rational)
      (decide (Slice.len vs = Slice.len exps)) 0#usize
      ⦃ r => VecFits r.1.val.length rationalBytes ⦄ := by
  have hfl : A.fl.length < nameLimit := gs_amount_len hOk.hcost
  have hel : exps.val.length = A.fl.length := by simpa using congrArg List.length hexps
  refine sizesOf_call_fits hvs _ ?_
  rw [Slice.len_val]
  have hsl : exps.length = exps.val.length := rfl
  omega

end Lemma.Machine
