module
public import Specification.Link.Plan

/-! The statements of the helpers of `engine/src/core/ir/syntax.rs` (`same_*`) and
`engine/src/core/plan/types.rs` that the typer (`plan/typing/forms.rs`) uses. Each is a `Prop`; the proofs
are in `Proofs/Plan/Types*.lean` as `<name>_proof`.

A set of definitions is a `Vec` that stands for a `Finset` (`SetRep`), a dimension one that stands
for a `Dimension` (`DimRep`/`DimListRep`). `ids`-level equalities on slices are `a.val = b.val`.

`TypesUnionSets` needs the cardinality of the union to be at most `Usize.max`: the Rust pushes onto
a `Vec`, which fails at `Usize.max` items, and `Usize.max` is `2^32 - 1` or `2^64 - 1`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

def TypesSameDimension : Prop :=
  ∀ (a b : Slice (Usize × I64)) (d e : Dimension), DimListRep a.val d → DimListRep b.val e →
    Decides (ir.syntax.same_dimension a b) (d = e)

def TypesSameKeyParts : Prop :=
  ∀ (a b : Slice ir.syntax.KeyPart) (ps qs : List KeyPart), List.Forall₂ KeyPartRep a.val ps →
    List.Forall₂ KeyPartRep b.val qs → Decides (ir.syntax.same_key_parts a b) (ps = qs)

def TypesSameElem : Prop :=
  ∀ (a b : ir.syntax.Elem) (E F : Elem), ElemRep a E → ElemRep b F →
    Decides (ir.syntax.same_elem a b) (E = F)

def TypesSameTy : Prop :=
  ∀ (a b : ir.syntax.Ty) (T U : Ty), TyRep a T → TyRep b U →
    Decides (ir.syntax.same_ty a b) (T = U)

/-- The clones return their argument. -/
def TypesCloneElem : Prop := ∀ e : ir.syntax.Elem, plan.types.clone_elem e = .ok e

def TypesCloneTy : Prop := ∀ t : ir.syntax.Ty, plan.types.clone_ty t = .ok t

def TypesCloneKeyParts : Prop :=
  ∀ ps : alloc.vec.Vec ir.syntax.KeyPart,
    plan.types.clone_key_parts (alloc.vec.Vec.deref ps) = .ok ps

def TypesSingle : Prop :=
  ∀ (d : Usize) (n : Nat), d.val = n ∧ n < nodeLimit → ∃ v, plan.types.single d = .ok v ∧ SetRep v {n}

def TypesContains : Prop :=
  ∀ (v : alloc.vec.Vec Usize) (S : Finset Nat) (x : Usize) (n : Nat), SetRep v S → NatRep x n →
    Decides (plan.types.contains (alloc.vec.Vec.deref v) x) (n ∈ S)

def TypesIsSubset : Prop :=
  ∀ (a b : alloc.vec.Vec Usize) (A B : Finset Nat), SetRep a A → SetRep b B →
    Decides (plan.types.is_subset (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)) (A ⊆ B)

def TypesUnionSets : Prop :=
  ∀ (a b : alloc.vec.Vec Usize) (A B : Finset Nat), SetRep a A → SetRep b B →
    (A ∪ B).card ≤ Usize.max →
    ∃ v, plan.types.union_sets (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) = .ok v ∧
      SetRep v (A ∪ B)

def TypesInstDefs : Prop :=
  ∀ (e : ir.syntax.Elem) (E : Elem), ElemRep e E →
    ∃ o, plan.types.inst_defs e = .ok o ∧
      match o with
      | some v => ∃ S, E.instDefs = some S ∧
          ∃ ids, plan.types.InstanceDefs.as_slice v = .ok (alloc.vec.Vec.deref ids) ∧ SetRep ids S
      | none => E.instDefs = none

def TypesCallee : Prop :=
  ∀ (t : ir.syntax.Ty) (T : Ty), TyRep t T →
    ∃ v, plan.types.callee t = .ok v ∧ TyRep v T.callee

def TypesKeyPartOf : Prop :=
  ∀ (e : ir.syntax.Elem) (E : Elem), ElemRep e E →
    ∃ o, plan.types.key_part_of e = .ok o ∧
      match o with
      | some k => ∃ K, E.keyPart? = some K ∧ KeyPartRep k K
      | none => E.keyPart? = none

def TypesKeyPartElem : Prop :=
  ∀ (k : ir.syntax.KeyPart) (K : KeyPart), KeyPartRep k K →
    ∃ e, plan.types.key_part_elem k = .ok e ∧ ElemRep e K.elem

def TypesRangeElem : Prop :=
  ∀ (r : ir.syntax.RangeOf) (R : RangeOf), RangeOfRep r R →
    ∃ e, plan.types.range_elem r = .ok e ∧ ElemRep e R.elem

def TypesIsArgument : Prop :=
  ∀ (e : ir.syntax.Elem) (E : Elem), ElemRep e E →
    Decides (plan.types.is_argument e) E.IsArgument

def TypesIsOrdered : Prop :=
  ∀ (e : ir.syntax.Elem) (E : Elem), ElemRep e E →
    Decides (plan.types.is_ordered e) E.Ordered

end Lemma.Link
