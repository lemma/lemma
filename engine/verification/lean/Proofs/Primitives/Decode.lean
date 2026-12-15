module
public import Proofs.Math.Link
public import Specification.Ir.Primitives
public import Specification.Ir.Representable

/-! How the data of `engine/src/core/primitives.rs` decode to the values of
`Specification.Ir.Primitives`.

A dimension is a `Vec<(usize, i64)>`: `DimShape` says it is sorted by measure, strictly, with no
exponent 0, and `DimBound` that every exponent is within plus or minus 2^40 (the bound of
`Ty.WF`). `dimOf` is the finitely supported function it stands for. An `Operand` stands for the
value `make sc dimension`; it is `Operand.Valid` when its number is a valid rational and its
dimension is shaped and bounded. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-! ## Dimensions -/

/-- The dimension that a list of measures and exponents stands for. -/
noncomputable def dimOf : List (Usize × I64) → Ir.Dimension
  | [] => 0
  | p :: l => Finsupp.single p.1.val p.2.val + dimOf l

/-- Sorted by measure, strictly, and no exponent is 0. -/
def DimShape (l : List (Usize × I64)) : Prop :=
  l.Pairwise (fun p q => p.1.val < q.1.val) ∧ ∀ p ∈ l, p.2.val ≠ 0

/-- Every exponent is within plus or minus 2^40. -/
def DimBound (l : List (Usize × I64)) : Prop := ∀ p ∈ l, p.2.val.natAbs ≤ 2 ^ 40

theorem DimShape.nil : DimShape [] := ⟨List.Pairwise.nil, by simp⟩

theorem DimBound.nil : DimBound [] := by simp [DimBound]

theorem DimShape.tail {p : Usize × I64} {l : List (Usize × I64)} (h : DimShape (p :: l)) :
    DimShape l :=
  ⟨(List.pairwise_cons.mp h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem DimShape.head {p : Usize × I64} {l : List (Usize × I64)} (h : DimShape (p :: l)) :
    p.2.val ≠ 0 ∧ ∀ q ∈ l, p.1.val < q.1.val :=
  ⟨h.2 p (List.mem_cons_self), (List.pairwise_cons.mp h.1).1⟩

theorem DimShape.cons {p : Usize × I64} {l : List (Usize × I64)} (h : DimShape l)
    (hp : p.2.val ≠ 0) (hlt : ∀ q ∈ l, p.1.val < q.1.val) : DimShape (p :: l) :=
  ⟨List.pairwise_cons.mpr ⟨hlt, h.1⟩, by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h.2 q hq⟩

/-- A measure that is not in the list has exponent 0. -/
theorem dimOf_notMem (l : List (Usize × I64)) {k : ℕ} (h : ∀ p ∈ l, p.1.val ≠ k) :
    dimOf l k = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hq := h q List.mem_cons_self
    simp [dimOf, hq, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- A measure of the list has its exponent. -/
theorem dimOf_mem {l : List (Usize × I64)} (h : DimShape l) {p : Usize × I64} (hp : p ∈ l) :
    dimOf l p.1.val = p.2.val := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨_, hlt⟩ := h.head
    rcases List.mem_cons.mp hp with rfl | hp
    · have : dimOf l p.1.val = 0 :=
        dimOf_notMem l (fun r hr => (hlt r hr).ne')
      simp only [dimOf, Finsupp.add_apply, Finsupp.single_eq_same, this]
      simp
    · have hne : q.1.val ≠ p.1.val := (hlt p hp).ne
      simp only [dimOf, Finsupp.add_apply, Finsupp.single_apply, hne, ite_false, ih h.tail hp]
      simp

/-- A dimension that is shaped is zero only when the list is empty. -/
theorem dimOf_eq_zero_iff {l : List (Usize × I64)} (h : DimShape l) : dimOf l = 0 ↔ l = [] := by
  constructor
  · intro h0
    cases l with
    | nil => rfl
    | cons p l =>
      have := dimOf_mem h (List.mem_cons_self (a := p))
      rw [h0] at this
      exact absurd this.symm (h.head).1
  · rintro rfl; rfl

/-- The measures of a shaped list are among those of another with the same dimension. -/
theorem dimOf_sub {a b : List (Usize × I64)} (ha : DimShape a) (hb : DimShape b)
    (hab : dimOf a = dimOf b) {p : Usize × I64} (hp : p ∈ a) : p ∈ b := by
  have h1 := dimOf_mem ha hp
  by_contra hnot
  have hk : ∀ q ∈ b, q.1.val ≠ p.1.val := by
    intro q hq hq1
    have h2 := dimOf_mem hb hq
    rw [hq1, ← hab, h1] at h2
    apply hnot
    have hqp : q = p := by
      obtain ⟨q1, q2⟩ := q
      obtain ⟨p1, p2⟩ := p
      have e1 : q1 = p1 := UScalar.eq_of_val_eq hq1
      have e2 : q2 = p2 := IScalar.eq_of_val_eq h2.symm
      subst e1 e2
      rfl
    exact hqp ▸ hq
  have := dimOf_notMem b hk
  rw [← hab, h1] at this
  exact ha.2 p hp this

/-- A shaped list is the only one of its dimension. -/
theorem dimOf_inj {l l' : List (Usize × I64)} (h : DimShape l) (h' : DimShape l')
    (he : dimOf l = dimOf l') : l = l' := by
  have nd : ∀ {a : List (Usize × I64)}, DimShape a → a.Nodup := fun ha =>
    ha.1.imp (fun {x y} hlt hxy => by rw [hxy] at hlt; exact lt_irrefl _ hlt)
  have hperm : l.Perm l' :=
    (List.perm_ext_iff_of_nodup (nd h) (nd h')).mpr fun p =>
      ⟨dimOf_sub h h' he, dimOf_sub h' h he.symm⟩
  exact hperm.eq_of_pairwise (fun a b ha hb hab hba => absurd (hab.trans hba) (lt_irrefl _))
    h.1 h'.1

end Lemma.Proofs

namespace Lemma

open Lemma.Proofs


/-- The operator of the Rust is that of the specification. -/
def ir.syntax.Op.toIr : ir.syntax.Op → Ir.Op
  | .Add => .add | .Sub => .sub | .Mod => .mod | .Mul => .mul | .Div => .div | .Pow => .pow
  | .Abs => .abs | .Round => .round | .Floor => .floor | .Ceil => .ceil
  | .Sqrt => .sqrt | .Sin => .sin | .Cos => .cos | .Tan => .tan | .Asin => .asin
  | .Acos => .acos | .Atan => .atan | .Log => .log | .Exp => .exp
  | .Lt => .lt | .Le => .le | .Gt => .gt | .Ge => .ge | .Is => .is | .Not => .not
  | .ToNumber => .toNumber | .ToRatio => .toRatio | .TextLength => .textLength

/-- The scalar that a `Sc` stands for. -/
noncomputable def primitives.Sc.toIr : primitives.Sc → Ir.Sc
  | .Bool b => .bool b
  | .Num r => .num (Rational.toQ r)
  | .Ratio r => .ratio (Rational.toQ r)
  | .Text v => .text (v.val.map fun x => x.val)

/-- The scalar of the kind `k`. -/
def primitives.Kind.toSc : primitives.Kind → ℚ → Ir.Sc
  | .Num => .num
  | .Ratio => .ratio

/-- A number of a scalar is a valid rational, and a text has fewer than `nameLimit` characters. -/
def primitives.Sc.Valid : primitives.Sc → Prop
  | .Num r => Rational.Valid r
  | .Ratio r => Rational.Valid r
  | .Text v => v.val.length < Ir.nameLimit
  | _ => True

/-- Only a number has a dimension. -/
def primitives.Sc.IsNum : primitives.Sc → Prop
  | .Num _ => True
  | _ => False

/-- An operand that stands for a value: its scalar is valid, its dimension is shaped, and it is
empty for what is not a number. -/
def primitives.Operand.Ok (o : primitives.Operand) : Prop :=
  Sc.Valid o.sc ∧ DimShape o.dimension.val ∧ (¬ Sc.IsNum o.sc → o.dimension.val = [])

/-- An operand that is `Ok` and has a dimension within plus or minus 2^40. -/
def primitives.Operand.Valid (o : primitives.Operand) : Prop := Operand.Ok o ∧ DimBound o.dimension.val

/-- The value that an operand stands for. -/
noncomputable def primitives.Operand.toValue (o : primitives.Operand) : Ir.Value :=
  Ir.make o.sc.toIr (dimOf o.dimension.val)

/-- What a primitive reads of the value of an operand. -/
noncomputable def primitives.Operand.view (o : primitives.Operand) : Ir.Sc × Ir.Dimension :=
  (o.sc.toIr, dimOf o.dimension.val)

theorem primitives.Operand.view_toValue {o : primitives.Operand} (h : Operand.Ok o) :
    Ir.view o.toValue = some o.view := by
  obtain ⟨_, hs, hn⟩ := h
  obtain ⟨sc, dim⟩ := o
  simp only [toValue, view] at *
  cases sc with
  | Bool b =>
    have := hn (by simp [primitives.Sc.IsNum])
    simp [primitives.Sc.toIr, Ir.make, Ir.view, this, dimOf]
  | Num r =>
    simp only [Sc.toIr, Ir.make]
    split_ifs with hd
    · simp [Ir.view, hd]
    · simp [Ir.view]
  | Ratio r =>
    have := hn (by simp [Sc.IsNum])
    simp [Sc.toIr, Ir.make, Ir.view, this, dimOf]
  | Text v =>
    have := hn (by simp [primitives.Sc.IsNum])
    simp [primitives.Sc.toIr, Ir.make, Ir.view, this, dimOf]

/-- How a rounding rounds a quotient (`Ir.nearest`, `Int.floor`, `Int.ceil`). -/
def primitives.Rounding.toFn : primitives.Rounding → ℚ → ℤ
  | .Nearest => Ir.nearest
  | .Down => Int.floor
  | .Up => Int.ceil

/-- A value has every exponent of a dimension within plus or minus 2^40. -/
def Proofs.ValueBounded : Ir.Value → Prop
  | .amt _ (.dimension d) => ∀ k, (d k).natAbs ≤ 2 ^ 40
  | _ => True

/-- The bound of the value of an operand is that of its dimension. -/
theorem primitives.Operand.bound_of_value {o : primitives.Operand} (h : Operand.Ok o)
    (hb : ValueBounded o.toValue) : DimBound o.dimension.val := by
  obtain ⟨_, hs, hn⟩ := h
  obtain ⟨sc, dim⟩ := o
  simp only [toValue] at *
  cases sc with
  | Num r =>
    simp only [Sc.toIr, Ir.make] at hb
    split_ifs at hb with hd
    · have := (dimOf_eq_zero_iff hs).mp hd
      simp [this, DimBound]
    · intro p hp
      have := hb p.1.val
      rwa [dimOf_mem hs hp] at this
  | _ =>
    have := hn (by simp [Sc.IsNum])
    simp [this, DimBound]

/-- What a cause of a primitive of the Rust stands for. -/
def primitives.Cause.Rep : primitives.Cause → Ir.Cause → Prop
  | .BeyondExact, .beyondExact => True
  | .DivisionByZero, .divisionByZero => True
  | .StepNotPositive o, .stepNotPositive v => Operand.Valid o ∧ v = o.toValue
  | .OutsideDomain, .outsideDomain => True
  | .PrecisionNotEnough, .precisionNotEnough => True
  | _, _ => False

/-- What a result of the Rust stands for: a value (of an operand that is `Ok`), a cause, or
nothing. -/
def primitives.Applied.Rep : primitives.Applied → Option Ir.Res → Prop
  | .Done o, some (.ok v) => Operand.Ok o ∧ v = o.toValue
  | .Fault c, some (.error c') => Cause.Rep c c'
  | .Undefined, none => True
  | _, _ => False

end Lemma
