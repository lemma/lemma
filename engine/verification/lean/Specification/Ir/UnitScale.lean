module
public import Specification.Ir.Rules

@[expose] public section
namespace Lemma.Ir

abbrev ScaleResult := Except (Op × Cause) Sc

open Classical in
/-- Multiplication or reciprocal during a symbolic unit product. -/
noncomputable def scaleOp (op : Op) (x y : Sc) : ScaleResult :=
  match x, y with
  | .num a, .num b =>
    if op = .div ∧ b = 0 then .error (op, .divisionByZero)
    else
      let q := if op = .div then a / b else a * b
      if Fits q then .ok (.num q) else .error (op, .beyondExact)
  | _, _ =>
    match reduction op x y with
    | none => .error (op, .precisionNotEnough)
    | some z => if z.within then .ok z.simplify else .error (op, .precisionNotEnough)

/-- Multiply the accumulator before squaring and omit the unused final square. -/
noncomputable def scalePow (acc factor : Sc) (n : Nat) : ScaleResult :=
  if n = 0 then .ok acc else do
    (if n % 2 = 0 then Except.ok acc else scaleOp .mul acc factor) >>= fun a =>
    if n / 2 = 0 then pure a else do
      let b ← scaleOp .mul factor factor
      scalePow a b (n / 2)
termination_by n
decreasing_by omega

noncomputable def scalePower (acc factor : Sc) (k : Int) : ScaleResult := do
  (if k < 0 then scaleOp .div (.num 1) factor else Except.ok factor) >>= fun b =>
  scalePow acc b k.natAbs

noncomputable def scaleProduct (acc : Sc) : List (Sc × Int) → ScaleResult
  | [] => .ok acc
  | (x, k) :: xs => do
    let a ← scalePower acc x k
    scaleProduct a xs

open Classical in
/-- A size read from a unit definition contributes its positive scalar. -/
noncomputable def scaleFactor : Value → Option Sc
  | .num q | .amt q (.dimension _) => if 0 < q then some (.num q) else none
  | .radical x _ => if x.within ∧ 0 < x.value then some (.radical x) else none
  | _ => none

noncomputable def scaleAmount (n : Option ℚ) (xs : List Sc) (ks : List Int) : ScaleResult := do
  let acc ← scaleProduct (.num 1) (xs.zip ks)
  match n with
  | none => pure acc
  | some q => scaleOp .mul (.num q) acc

/-- The factor list gives an amount even if its dimension reduces to zero. -/
noncomputable def scaleValue (x : Sc) (d : Dimension) : Value :=
  match x with
  | .num q => .amt q (.dimension d)
  | _ => make x d

/-- Only the completed product takes the destination dimension. An arithmetic
failure points to the original factors, including those read before a reciprocal. -/
noncomputable def symbolicAmount (c : Ctx) (Φ : Frame) (n : Option ℚ) (ks : List Int)
    (dim : Dimension) (vs : List Value) : Option Outcome :=
  if vs.length = ks.length then
    (vs.mapM scaleFactor).map fun xs =>
      match scaleAmount n xs ks with
      | .ok s => .val (scaleValue s dim)
      | .error e => c.raise Φ (e.2.requirement e.1 vs)
  else none

end Lemma.Ir
