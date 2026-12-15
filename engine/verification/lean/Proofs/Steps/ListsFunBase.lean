module
public import Specification.Link.Steps

/-! Package S3: the representations of the static data are partial functions (an id stands for at
most one Lean value). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem natRep_fun {u : Usize} {l l' : Nat} (h : NatRep u l) (h' : NatRep u l') : l = l' :=
  h.1.symm.trans h'.1

theorem intRep_fun {z : I64} {l l' : Int} (h : IntRep z l) (h' : IntRep z l') : l = l' :=
  h.1.symm.trans h'.1

theorem natRep_inj {u v : Usize} {l : Nat} (h : NatRep u l) (h' : NatRep v l) : u = v :=
  UScalar.eq_of_val_eq (h.1.trans h'.1.symm)

theorem setRep_fun {v : alloc.vec.Vec Usize} {s s' : Finset Nat} (h : SetRep v s)
    (h' : SetRep v s') : s = s' := h.2.2.trans h'.2.2.symm

theorem dimRep_fun {v : alloc.vec.Vec (Usize × I64)} {d d' : Dimension} (h : DimRep v d)
    (h' : DimRep v d') : d = d' :=
  Finsupp.ext fun m => by rw [h.2.2 m, h'.2.2 m]

theorem measRep_fun {m : ir.syntax.Meas} {n n' : Meas} (h : MeasRep m n) (h' : MeasRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [MeasRep]
  exact dimRep_fun h h'

theorem rangeOfRep_fun {m : ir.syntax.RangeOf} {n n' : RangeOf} (h : RangeOfRep m n)
    (h' : RangeOfRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [RangeOfRep]
  exact measRep_fun h h'

theorem partRep_fun {m : ir.syntax.Part} {n n' : Part} (h : PartRep m n) (h' : PartRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [PartRep]
  exact measRep_fun h h'

theorem keyPartRep_fun {m : ir.syntax.KeyPart} {n n' : KeyPart} (h : KeyPartRep m n)
    (h' : KeyPartRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [KeyPartRep]
  all_goals exact partRep_fun h h'

theorem elemRep_fun {m : ir.syntax.Elem} {n n' : Elem} (h : ElemRep m n) (h' : ElemRep m n') :
    n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [ElemRep]
  · exact measRep_fun h h'
  · exact rangeOfRep_fun h h'
  · exact setRep_fun h h'
  · exact natRep_fun h h'

theorem keyPartsRep_fun {ps : List ir.syntax.KeyPart} {qs qs' : List KeyPart}
    (h : List.Forall₂ KeyPartRep ps qs) (h' : List.Forall₂ KeyPartRep ps qs') : qs = qs' := by
  induction h generalizing qs' with
  | nil => cases h'; rfl
  | cons hp _ ih =>
    cases h' with
    | cons hp' hr' => rw [keyPartRep_fun hp hp', ih hr']

theorem tyRep_fun {m : ir.syntax.Ty} {n n' : Ty} (h : TyRep m n) (h' : TyRep m n') : n = n' := by
  cases m <;> cases n <;> cases n' <;> simp_all [TyRep]
  · exact elemRep_fun h h'
  · exact elemRep_fun h h'
  · exact ⟨setRep_fun h.1 h'.1, keyPartsRep_fun h.2 h'.2⟩

end Lemma.Link.Lists
