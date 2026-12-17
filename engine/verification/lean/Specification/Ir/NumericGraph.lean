module
public import Specification.Ir.Typing

/-! Exact magnitudes in execution order. The enclosing value carries the kind and
dimension. No node refers to a place, a request or a display approximation. -/

@[expose] public section

namespace Lemma.Ir.NumericGraph

/-- Child indices refer to earlier nodes. An exponent in lowest terms also records
the parity needed to interpret a real power of a negative number. -/
inductive Node where
  | fraction (q : ℚ)
  | radical (x : Radical)
  | unary (op : Op) (child : Nat)
  | binary (op : Op) (left right : Nat)
  | power (base : Nat) (exponent : ℚ)

abbrev Graph := List Node

/-- An absent denotation excludes a malformed node or an argument outside its
domain. Only successful operations may enter the graph. -/
noncomputable def unary (op : Op) (x : ℝ) : Option ℝ :=
  match op with
  | .abs => some |x|
  | .sqrt => if x < 0 then none else some (Real.sqrt x)
  | .log => if 0 < x then some (Real.log x) else none
  | .exp => some (Real.exp x)
  | .sin => some (Real.sin x)
  | .cos => some (Real.cos x)
  | .tan => if Real.cos x = 0 then none else some (Real.tan x)
  | .asin => if |x| ≤ 1 then some (Real.arcsin x) else none
  | .acos => if |x| ≤ 1 then some (Real.arccos x) else none
  | .atan => some (Real.arctan x)
  | _ => none

noncomputable def binary (op : Op) (x y : ℝ) : Option ℝ :=
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x / y)
  | .pow => if 0 < x then some (x ^ y) else none
  | _ => none

open Classical in
noncomputable def Node.eval (vs : List ℝ) : Node → Option ℝ
  | .fraction q => if Fits q then some q else none
  | .radical x => if x.within then some x.value else none
  | .unary op i => vs[i]?.bind (NumericGraph.unary op)
  | .binary op i j => do NumericGraph.binary op (← vs[i]?) (← vs[j]?)
  | .power i q => do
    let x ← vs[i]?
    if ¬ Fits q ∨ (x < 0 ∧ Even q.den) ∨ (x = 0 ∧ q < 0) then none
    else some (if x < 0 then (-1 : ℝ) ^ q.num * |x| ^ (q : ℝ) else x ^ (q : ℝ))

/-- The semantics uses a prefix for each node, excluding cycles and forward reads. -/
structure Denotes (g : Graph) (vs : List ℝ) : Prop where
  length : vs.length = g.length
  atNode : ∀ (i : Nat) (n : Node), g[i]? = some n → n.eval (vs.take i) = vs[i]?

/-- A direct inverse returns the existing child handle. All other applications
keep the exact operation, including when a preview cannot be certified. -/
def inverse (g : Graph) (op : Op) (i : Nat) : Option Nat :=
  match op, g[i]? with
  | .exp, some (.unary .log child) | .log, some (.unary .exp child) => some child
  | _, _ => none

def applyUnary (g : Graph) (op : Op) (i : Nat) : Graph × Nat :=
  match inverse g op i with
  | some child => (g, child)
  | none => (g ++ [.unary op i], g.length)

/-- Inclusive rational bounds on a real magnitude. -/
structure Bounds where
  lower : ℚ
  upper : ℚ

def Bounds.enclose (a : Bounds) (x : ℝ) : Prop := a.lower ≤ x ∧ x ≤ a.upper

/-- Only disjoint intervals or a common singleton decide a comparison by bounds.
Unresolved comparisons may use another certificate or require more precision. -/
def Bounds.order (a b : Bounds) : Except Cause Ordering :=
  if a.upper < b.lower then .ok .lt
  else if b.upper < a.lower then .ok .gt
  else if a.lower = b.upper ∧ b.lower = a.upper then .ok .eq
  else .error .precisionNotEnough

/-- The caller requests a candidate multiple of the preview step. Both ends
must round to that same integer, including the tie rule at the lower end. -/
def Bounds.certifies (a : Bounds) (n : ℤ) : Prop :=
  (n : ℚ) - 1 / 2 ≤ a.lower * 10 ^ 28 ∧ a.upper * 10 ^ 28 < (n : ℚ) + 1 / 2

/-- Lift existing operands with their kind outside the magnitude graph. -/
def operandLeaf (p : Sc × Dimension) : Option (Kind × Node) :=
  let (s,d) := p
  match s with
  | .num q => some (.dim d,.fraction q)
  | .ratio q => some (.ratio,.fraction q)
  | .radical a => some (.dim d,.radical a)
  | _ => none

def leaf (v : Value) : Option (Kind × Node) := (view v).bind operandLeaf

def Node.children : Node → List Nat
  | .fraction _ | .radical _ => []
  | .unary _ i | .power i _ => [i]
  | .binary _ i j => [i,j]

end Lemma.Ir.NumericGraph
