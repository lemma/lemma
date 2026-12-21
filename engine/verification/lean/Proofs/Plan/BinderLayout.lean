module
public import Specification.Link.BinderStorage
public import Proofs.Plan.TypesWf2

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link.BinderStorage

theorem dimension_length {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) :
    a.length = d.support.card := by
  have eq : d.support = (a.map (·.1.val)).toFinset := by
    ext m
    simp [Tt_dim_support h]
  rw [eq,List.toFinset_card_of_nodup h.1.nodup,List.length_map]

theorem ids_length {v : alloc.vec.Vec Usize} {ds : Finset Nat} (h : SetRep v ds) :
    v.val.length = ds.card := by
  rw [h.2.2,List.toFinset_card_of_nodup h.1.nodup,ids,List.length_map]

variable (s : BinderStorage)

theorem measure_eq {r m} (h : MeasRep r m) : s.measure r = s.measureEvents m := by
  cases r <;> cases m <;> simp only [MeasRep] at h
  · rfl
  · simp [measure,measureEvents,dimension_length h]

theorem part_eq {r p} (h : PartRep r p) : s.part r = s.partEvents p := by
  cases r <;> cases p <;> simp only [PartRep] at h <;> first | rfl | exact s.measure_eq h

theorem key_eq {r k} (h : KeyPartRep r k) : s.keyPart r = s.keyEvents k := by
  cases r <;> cases k <;> simp only [KeyPartRep] at h <;> exact s.part_eq h

theorem elem_eq {r e} (h : ElemRep r e) : s.element r = s.elemEvents e := by
  cases r <;> cases e <;> simp only [ElemRep] at h <;> try rfl
  · exact s.measure_eq h
  · rename_i a b
    cases a <;> cases b <;> simp only [RangeOfRep] at h <;> first | rfl | exact s.measure_eq h
  · simp [element,elemEvents,ids_length h]

theorem flat_eq {α β : Type} {R : α → β → Prop} {f : α → List Event} {g : β → List Event}
    {xs ys} (rep : List.Forall₂ R xs ys) (eq : ∀ {x y}, R x y → f x = g y) :
    xs.flatMap f = ys.flatMap g := by
  induction rep with
  | nil => rfl
  | cons h _ ih => rw [List.flatMap_cons,List.flatMap_cons,eq h,ih]

theorem type_eq {r t} (h : TyRep r t) : s.typeCopy r = s.tyEvents t := by
  cases r <;> cases t <;> simp only [TyRep] at h
  · exact s.elem_eq h
  · exact s.elem_eq h
  · simp only [typeCopy,tyEvents,ids_length h.1,h.2.length_eq,flat_eq h.2 (s.key_eq)]

theorem scope_eq {v ts} (h : List.Forall₂ TyRep v ts) (head : Option ir.syntax.Ty) :
    s.scope v head = s.inherited ts (head.toList.length + ts.length) := by
  simp only [scope,inherited,h.length_eq,flat_eq h (s.type_eq)]

end Lemma.Link.BinderStorage
