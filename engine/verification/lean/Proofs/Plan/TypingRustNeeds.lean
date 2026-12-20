module
public import Specification.Link.Plan
public import Generated.Funs

/-! What the proofs of `Typer.combine`, `Typer.list_base` and `Typer.check` need of the other
helpers of `plan::types` (`engine/src/core/plan/types.rs`) and of the numbers, as named propositions. They
are the hypotheses of the theorems of `TypingRust*.lean`: the clones and equalities of types
(`same_*`, `clone_*`), the sets of definitions (`inst_defs`, `union_sets`, `single`), the small
tests and projections of types, the literal of a number. `Decide.tySub`, `Decide.tyWf`,
`Decide.elemWf`, `Decide.opType` and `Decide.combDim` are in `Specification/Link/Plan.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- Two related options. -/
def OptRep {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

def NeedCloneMeas : Prop :=
  ∀ m M, MeasRep m M → ∃ m', plan.types.clone_meas m = .ok m' ∧ MeasRep m' M

def NeedCloneElem : Prop :=
  ∀ e E, ElemRep e E → ∃ e', plan.types.clone_elem e = .ok e' ∧ ElemRep e' E

def NeedCloneTy : Prop :=
  ∀ t T, TyRep t T → ∃ t', plan.types.clone_ty t = .ok t' ∧ TyRep t' T

def NeedCloneKeyParts : Prop :=
  ∀ (ps : Slice ir.syntax.KeyPart) qs, List.Forall₂ KeyPartRep ps.val qs →
    ∃ v, plan.types.clone_key_parts ps = .ok v ∧ List.Forall₂ KeyPartRep v.val qs

def NeedSameTy : Prop :=
  ∀ a b T U, TyRep a T → TyRep b U → Decides (ir.syntax.same_ty a b) (T = U)

def NeedSameElem : Prop :=
  ∀ a b E F, ElemRep a E → ElemRep b F → Decides (ir.syntax.same_elem a b) (E = F)

def NeedSameKeyParts : Prop :=
  ∀ (a b : Slice ir.syntax.KeyPart) ps qs, List.Forall₂ KeyPartRep a.val ps →
    List.Forall₂ KeyPartRep b.val qs → Decides (ir.syntax.same_key_parts a b) (ps = qs)

def NeedInstDefs : Prop :=
  ∀ e E, ElemRep e E → ∃ o, plan.types.inst_defs e = .ok o ∧
    match o with
    | none => E.instDefs = none
    | some v => ∃ s, E.instDefs = some s ∧ SetRep v s

def NeedUnionSets : Prop :=
  ∀ (a b : alloc.vec.Vec Usize) x y, SetRep a x → SetRep b y →
    ∃ u, plan.types.union_sets (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) = .ok u ∧
      SetRep u (x ∪ y)

def NeedSingle : Prop :=
  ∀ (d : Usize) n, d.val = n ∧ n < nodeLimit → ∃ v, plan.types.single d = .ok v ∧ SetRep v {n}

def NeedIsOrdered : Prop :=
  ∀ e E, ElemRep e E → ∃ b, plan.types.is_ordered e = .ok b ∧ (b = true ↔ E.Ordered)

def NeedIsArgument : Prop :=
  ∀ e E, ElemRep e E → ∃ b, plan.types.is_argument e = .ok b ∧ (b = true ↔ E.IsArgument)

def NeedKeyPartElem : Prop :=
  ∀ p P, KeyPartRep p P → ∃ e, plan.types.key_part_elem p = .ok e ∧ ElemRep e P.elem

def NeedRangeElem : Prop :=
  ∀ r R, RangeOfRep r R → ∃ e, plan.types.range_elem r = .ok e ∧ ElemRep e R.elem

def NeedCallee : Prop :=
  ∀ t T, TyRep t T → ∃ t', plan.types.callee t = .ok t' ∧ TyRep t' T.callee

def NeedKeyPartOf : Prop :=
  ∀ e E, ElemRep e E → ∃ o, plan.types.key_part_of e = .ok o ∧ OptRep KeyPartRep o E.keyPart?

def NeedLiteralOf : Prop :=
  ∀ q, Rational.Wf q → ∃ l, plan.types.literal_of q = .ok l ∧
    LitRep l (some (Rational.toQ q))

def NeedRatFits : Prop :=
  ∀ q, Rational.Wf q → ∃ b, math.rationals.fits q = .ok b ∧ (b = true ↔ Lemma.Ir.Fits (Rational.toQ q))

/-- All of them. -/
structure TypesNeeds : Prop where
  cloneMeas : NeedCloneMeas
  cloneElem : NeedCloneElem
  cloneTy : NeedCloneTy
  cloneKeyParts : NeedCloneKeyParts
  sameTy : NeedSameTy
  sameElem : NeedSameElem
  sameKeyParts : NeedSameKeyParts
  instDefs : NeedInstDefs
  unionSets : NeedUnionSets
  single : NeedSingle
  isOrdered : NeedIsOrdered
  isArgument : NeedIsArgument
  keyPartElem : NeedKeyPartElem
  rangeElem : NeedRangeElem
  callee : NeedCallee
  keyPartOf : NeedKeyPartOf
  literalOf : NeedLiteralOf
  tySub : Decide.tySub
  tyWf : Decide.tyWf
  elemWf : Decide.elemWf
  opType : Decide.opType
  combDim : Decide.combDim

end Lemma.Link
