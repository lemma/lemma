module
public import Proofs.Plan.PremisesBasic

/-! A node of the table stands for one expression (`ExprRep` is functional). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem PremDimRep_fun {v : alloc.vec.Vec (Usize × I64)} {d d' : Dimension} (h : DimRep v d)
    (h' : DimRep v d') : d = d' := by
  ext m
  rw [h.2.2 m, h'.2.2 m]

theorem PremMeasRep_fun {m : ir.syntax.Meas} {a b : Meas} (h : MeasRep m a) (h' : MeasRep m b) :
    a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [MeasRep]
  exact PremDimRep_fun h h'

theorem PremRangeOfRep_fun {m : ir.syntax.RangeOf} {a b : RangeOf} (h : RangeOfRep m a)
    (h' : RangeOfRep m b) : a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [RangeOfRep]
  exact PremMeasRep_fun h h'

theorem PremPartRep_fun {m : ir.syntax.Part} {a b : Part} (h : PartRep m a) (h' : PartRep m b) :
    a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [PartRep]
  exact PremMeasRep_fun h h'

theorem PremKeyPartRep_fun {m : ir.syntax.KeyPart} {a b : KeyPart} (h : KeyPartRep m a)
    (h' : KeyPartRep m b) : a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [KeyPartRep]
  · exact PremPartRep_fun h h'
  · exact PremPartRep_fun h h'

theorem PremElemRep_fun {m : ir.syntax.Elem} {a b : Elem} (h : ElemRep m a) (h' : ElemRep m b) :
    a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [ElemRep, NatRep, SetRep]
  · exact PremMeasRep_fun h h'
  · exact PremRangeOfRep_fun h h'

theorem PremF2_unique {α β : Type} {R : α → β → Prop} {l : List α} {a b : List β}
    (ha : List.Forall₂ R l a) (hb : List.Forall₂ R l b)
    (hu : ∀ x ∈ l, ∀ p q, R x p → R x q → p = q) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | cons hr _ ih =>
    cases hb with
    | cons hr' hb' =>
      rw [hu _ List.mem_cons_self _ _ hr hr', ih hb' (fun x hx => hu x (List.mem_cons_of_mem _ hx))]

theorem PremF2_unique' {α β : Type} {R : α → β → Prop} {l : List α} {a b : List β}
    (ha : List.Forall₂ R l a) (hb : List.Forall₂ R l b)
    (hu : ∀ x p q, R x p → R x q → p = q) : a = b :=
  PremF2_unique ha hb fun x _ => hu x

theorem PremTyRep_fun {m : ir.syntax.Ty} {a b : Ty} (h : TyRep m a) (h' : TyRep m b) : a = b := by
  cases m <;> cases a <;> cases b <;> simp_all [TyRep]
  · exact PremElemRep_fun h h'
  · exact PremElemRep_fun h h'
  · obtain ⟨⟨hs, hk⟩, ⟨hs', hk'⟩⟩ := And.intro h h'
    refine ⟨?_, PremF2_unique hk hk' fun _ _ _ _ => PremKeyPartRep_fun⟩
    rw [hs.2.2, hs'.2.2]

end Lemma.Link
