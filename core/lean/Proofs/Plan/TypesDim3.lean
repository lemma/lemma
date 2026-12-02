module
public import Proofs.Plan.TypesDim2

/-! Package PT-T: the body of the loop of `dim_combine`, without the repeated code. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The merge of the next measures of two dimensions (the code that the body repeats). -/
def Tt_dstep (a b : Slice (Usize × I64)) (sign : I128) (out : alloc.vec.Vec (Usize × I64))
    (fits : Bool) (i j : Usize) :
    Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
      (alloc.vec.Vec (Usize × I64) × Bool)) := do
  let i2 := Slice.len b
  let from_a ←
    if j >= i2 then ok true
    else
      let i3 := Slice.len a
      if i < i3 then do
        let (i4, _) ← Slice.index_usize a i
        let (i5, _) ← Slice.index_usize b j
        ok (decide (i4 <= i5))
      else ok false
  let i3 := Slice.len a
  let from_b ←
    if i >= i3 then ok true
    else
      let i4 := Slice.len b
      if j < i4 then do
        let (i5, _) ← Slice.index_usize b j
        let (i6, _) ← Slice.index_usize a i
        ok (decide (i5 <= i6))
      else ok false
  let measure ←
    if from_a then do
      let (measure1, _) ← Slice.index_usize a i
      ok measure1
    else do
      let (measure1, _) ← Slice.index_usize b j
      ok measure1
  let (i4, sum) ←
    if from_a then do
      let (_, i5) ← Slice.index_usize a i
      let i6 ← lift (IScalar.cast .I128 i5)
      let sum1 ← 0#i128 + i6
      let i7 ← i + 1#usize
      ok (i7, sum1)
    else ok (i, 0#i128)
  let (j1, sum1) ←
    if from_b then do
      let (_, i5) ← Slice.index_usize b j
      let i6 ← lift (IScalar.cast .I128 i5)
      let i7 ← sign * i6
      let sum2 ← sum + i7
      let j2 ← j + 1#usize
      ok (j2, sum2)
    else ok (j, sum)
  if sum1 != 0#i128 then do
    let b1 ← plan.types.fits_i64 sum1
    if b1 then do
      let i5 ← lift (IScalar.cast .I64 sum1)
      let out1 ← alloc.vec.Vec.push out (measure, i5)
      ok (cont (out1, fits, i4, j1))
    else ok (cont (out, false, i4, j1))
  else ok (cont (out, fits, i4, j1))

def Tt_dbody (a b : Slice (Usize × I64)) (sign : I128) (out : alloc.vec.Vec (Usize × I64))
    (fits : Bool) (i j : Usize) :
    Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
      (alloc.vec.Vec (Usize × I64) × Bool)) :=
  if fits then
    if i < a.len ∨ j < b.len then Tt_dstep a b sign out fits i j else ok (done (out, fits))
  else ok (done (out, fits))

theorem Tt_dbody_eq (a b : Slice (Usize × I64)) (sign : I128) (out : alloc.vec.Vec (Usize × I64))
    (fits : Bool) (i j : Usize) :
    plan.types.dim_combine_loop.body a b sign out fits i j = Tt_dbody a b sign out fits i j := by
  unfold plan.types.dim_combine_loop.body Tt_dbody
  dsimp only
  by_cases hf : fits = true
  · rw [ite_eq_left hf, ite_eq_left hf]
    by_cases h1 : i < a.len
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]
      rfl
    · by_cases h2 : j < b.len
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto)]
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- The front of the step: the measure merged, the next positions and the exponent. -/
def Tt_dfront (a b : Slice (Usize × I64)) (sign : I128) (i j : Usize) :
    Result (Usize × Usize × Usize × I128) := do
  let i2 := Slice.len b
  let from_a ←
    if j >= i2 then ok true
    else
      let i3 := Slice.len a
      if i < i3 then do
        let (i4, _) ← Slice.index_usize a i
        let (i5, _) ← Slice.index_usize b j
        ok (decide (i4 <= i5))
      else ok false
  let i3 := Slice.len a
  let from_b ←
    if i >= i3 then ok true
    else
      let i4 := Slice.len b
      if j < i4 then do
        let (i5, _) ← Slice.index_usize b j
        let (i6, _) ← Slice.index_usize a i
        ok (decide (i5 <= i6))
      else ok false
  let measure ←
    if from_a then do
      let (measure1, _) ← Slice.index_usize a i
      ok measure1
    else do
      let (measure1, _) ← Slice.index_usize b j
      ok measure1
  let (i4, sum) ←
    if from_a then do
      let (_, i5) ← Slice.index_usize a i
      let i6 ← lift (IScalar.cast .I128 i5)
      let sum1 ← 0#i128 + i6
      let i7 ← i + 1#usize
      ok (i7, sum1)
    else ok (i, 0#i128)
  let (j1, sum1) ←
    if from_b then do
      let (_, i5) ← Slice.index_usize b j
      let i6 ← lift (IScalar.cast .I128 i5)
      let i7 ← sign * i6
      let sum2 ← sum + i7
      let j2 ← j + 1#usize
      ok (j2, sum2)
    else ok (j, sum)
  ok (measure, i4, j1, sum1)

/-- The step: the front, then the exponent is checked and pushed. -/
def Tt_dstep2 (a b : Slice (Usize × I64)) (sign : I128) (out : alloc.vec.Vec (Usize × I64))
    (fits : Bool) (i j : Usize) :
    Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
      (alloc.vec.Vec (Usize × I64) × Bool)) := do
  let (measure, i4, j1, sum1) ← Tt_dfront a b sign i j
  if sum1 != 0#i128 then do
    let b1 ← plan.types.fits_i64 sum1
    if b1 then do
      let i5 ← lift (IScalar.cast .I64 sum1)
      let out1 ← alloc.vec.Vec.push out (measure, i5)
      ok (cont (out1, fits, i4, j1))
    else ok (cont (out, false, i4, j1))
  else ok (cont (out, fits, i4, j1))

theorem Tt_dstep_eq (a b : Slice (Usize × I64)) (sign : I128) (out : alloc.vec.Vec (Usize × I64))
    (fits : Bool) (i j : Usize) : Tt_dstep a b sign out fits i j = Tt_dstep2 a b sign out fits i j := by
  unfold Tt_dstep Tt_dstep2 Tt_dfront
  simp only [Std.bind_assoc]
  congr 1; funext fa
  congr 1; funext fb
  congr 1; funext m
  congr 1; funext x
  obtain ⟨i4, sum⟩ := x
  simp [Std.bind_assoc]
  congr 1; funext y
  obtain ⟨j1, sum1⟩ := y
  simp

end Lemma.Link
