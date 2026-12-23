module
public import Proofs.ListRestorationRows
public import Proofs.Steps.GivenReadsRatio

/-! Successful recursive sums, both numbers and amounts. Arithmetic
premises use the checked operations, so no hypothesis about reassociation
across a failing intermediate step is needed. -/

@[expose] public section

namespace Lemma.Ir.RecursiveRows

variable {c : Ctx} {Φ : Frame} {d : Dimension}

theorem checked_add {a b t : ℚ}
    (ok : primOut c Φ .add [make (.num a) d, make (.num b) d] =
      some (.val (make (.num t) d))) : t = a + b := by
  unfold primOut Op.apply at ok
  by_cases fits : Fits (a + b)
  · simp [view_make_num, exact, fits] at ok
    have eq := congrArg view ok
    simpa [view_make_num] using eq.symm
  · simp [view_make_num, exact, fits, Ctx.raise] at ok

theorem checked_fold (xs : List ℚ) (acc t : ℚ)
    (ok : foldOut c Φ .add (make (.num acc) d) (xs.map fun x => make (.num x) d) =
      some (.val (make (.num t) d))) : t = acc + xs.sum := by
  induction xs generalizing acc with
  | nil =>
    simp [foldOut] at ok
    have eq := congrArg view ok
    simpa [view_make_num] using eq.symm
  | cons x xs ih =>
    rw [List.map_cons, foldOut] at ok
    have add : Op.apply c.δ .add [make (.num acc) d, make (.num x) d] =
        some (exact .num d (acc + x)) := by
      simp [Op.apply, view_make_num]
    rw [add, exact] at ok
    by_cases fits : Fits (acc + x)
    · simp only [fits, ↓reduceIte] at ok
      rw [ih (acc + x) ok, List.sum_cons, add_assoc]
    · simp [fits, Ctx.raise] at ok

/-- A row contributes its own value once, independently of whether that
value came from an amount in a bound unit or a product with a global.
The child sum is computed at the same dimension, including empty lists. -/
theorem checked_node {ty : Elem} {own subtotal result : ℚ} (xs : List ℚ)
    (zero : zeroOf ty = some (make (.num 0) d))
    (sum : sumOut c Φ ty (xs.map fun x => make (.num x) d) =
      some (.val (make (.num subtotal) d)))
    (add : primOut c Φ .add [make (.num own) d, make (.num subtotal) d] =
      some (.val (make (.num result) d))) :
    result = own + xs.sum := by
  rw [sumOut, zero, Option.bind_some] at sum
  rw [checked_add add, checked_fold xs 0 subtotal sum, zero_add]

/-- Every occurrence of a supplied amount in the tree contributes exactly
once at the shared factor. The unscaled subtotal obeys the corresponding
recurrence on the same ordered child lists. -/
theorem shared_factor (intake : c.Intake) (B : Bindings)
    (active : Instance → Prop) (parts : Instance → List Instance)
    (amount unscaled scaled : Instance → ℚ) (factor : ℚ)
    (rows : ∀ i, active i → ∀ j ∈ parts i, Supplied c B j i ∧ active j)
    (plain : ∀ i, active i → unscaled i = amount i + ((parts i).map unscaled).sum)
    (steps : ∀ i, active i → ∃ Φ own sub,
      primOut c Φ .mul [.num (amount i), .num factor] = some (.val (.num own)) ∧
      sumOut c Φ .number (((parts i).map scaled).map Value.num) = some (.val (.num sub)) ∧
      primOut c Φ .add [.num own, .num sub] = some (.val (.num (scaled i))))
    (root : Instance) : active root → scaled root = unscaled root * factor := by
  refine row_induction intake B (fun i => active i → scaled i = unscaled i * factor) ?_ root
  intro i ih hi
  obtain ⟨Φ, own, sub, mul, sum, add⟩ := steps i hi
  rw [Lemma.Link.gvr_mul_nums] at mul
  split at mul
  · obtain rfl : amount i * factor = own := by simpa using mul
    have node := checked_node (c := c) (Φ := Φ) (d := 0) (ty := .number)
      (own := amount i * factor) (subtotal := sub) (result := scaled i)
      ((parts i).map scaled) (by simp [zeroOf, make]) (by simpa [make] using sum)
      (by simpa [make] using add)
    have eq : (parts i).map scaled = (parts i).map (fun j => unscaled j * factor) :=
      List.map_congr_left fun j hj => ih j (rows i hi j hj).1 (rows i hi j hj).2
    rw [node, eq, List.sum_map_mul_right, plain i hi, add_mul]
  · simp [Ctx.raise] at mul

end Lemma.Ir.RecursiveRows
