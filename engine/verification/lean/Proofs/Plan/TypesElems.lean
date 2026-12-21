module
public import Proofs.Plan.TypesUnion2
public import Proofs.Plan.KeyBuild

/-! The small functions on element types of `engine/src/core/plan/types.rs`: `inst_defs`,
`callee`, `key_part_of`, `key_part_elem`, `range_elem`, `is_argument`, `is_ordered`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem TypesInstDefs_proof : TypesInstDefs := by
  intro e E he
  cases e <;> cases E <;> simp only [ElemRep] at he
  case Inst.inst s S =>
    exact ⟨some (.Many s), rfl, S, rfl, s, rfl, he⟩
  case Row.row d n =>
    let v : alloc.vec.Vec Usize := .from [d] (by simp; scalar_tac)
    refine ⟨some (.Row (Array.make 1#usize [d] (by simp))), rfl, {n}, rfl, v, rfl, ?_⟩
    simp [SetRep, ids, v, he.1, he.2]
  all_goals exact ⟨none, by simp [plan.types.inst_defs], by simp [Elem.instDefs]⟩

/-- `plan::ranking::instance_set`: the definitions of the least type, when it is an instance or a
row type (`Ty.instDefs`). -/
theorem rk_instance_set (least : Option ir.syntax.Ty) (T : Option Ty)
    (hrep : (least = none ∧ T = none) ∨ ∃ t T', least = some t ∧ T = some T' ∧ TyRep t T') :
    plan.ranking.instance_set least ⦃ r =>
      match r with
      | some v => ∃ S, T.bind Ty.instDefs = some S ∧
          ∃ ids, plan.types.InstanceDefs.as_slice v = .ok (alloc.vec.Vec.deref ids) ∧ SetRep ids S
      | none => T.bind Ty.instDefs = none ⦄ := by
  unfold plan.ranking.instance_set
  rcases hrep with ⟨rfl, rfl⟩ | ⟨t, T', rfl, rfl, hT⟩
  · simp
  · cases t with
    | Elem e =>
      cases T' with
      | elem E =>
        obtain ⟨o, ho, hmatch⟩ := TypesInstDefs_proof e E hT
        simp only [ho, spec_ok]
        cases o with
        | none => simpa [Ty.instDefs] using hmatch
        | some v => simpa [Ty.instDefs] using hmatch
      | list E => exact hT.elim
      | keyed s ps => exact hT.elim
    | List e =>
      cases T' with
      | list E => simp [Ty.instDefs]
      | elem E => exact hT.elim
      | keyed s ps => exact hT.elim
    | Keyed s ps =>
      cases T' with
      | keyed S qs => simp [Ty.instDefs]
      | elem E => exact hT.elim
      | list E => exact hT.elim

theorem Tt_callee_elem (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E)
    (hne : ∀ d, e ≠ .Row d) : plan.types.callee (.Elem e) = .ok (.Elem e) ∧
      (Ty.elem E).callee = .elem E := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals first
    | exact absurd rfl (hne _)
    | exact ⟨by simp [plan.types.callee, TypesCloneTy_proof (.Elem _)], by simp [Ty.callee]⟩

theorem Tt_callee_list (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E)
    (hne : ∀ d, e ≠ .Row d) : plan.types.callee (.List e) = .ok (.List e) ∧
      (Ty.list E).callee = .list E := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals first
    | exact absurd rfl (hne _)
    | exact ⟨by simp [plan.types.callee, TypesCloneTy_proof (.List _)], by simp [Ty.callee]⟩

theorem TypesCallee_proof : TypesCallee := by
  intro t T ht
  cases t with
  | Elem e =>
    cases T with
    | elem E =>
      by_cases hr : ∃ d, e = .Row d
      · obtain ⟨d, rfl⟩ := hr
        cases E <;> simp only [TyRep, ElemRep] at ht
        case row n =>
          obtain ⟨v, hv, hsr⟩ := TypesSingle_proof d n ht
          refine ⟨.Elem (.Inst v), ?_, ?_⟩
          · simp [plan.types.callee, hv]
          · simpa [Ty.callee, TyRep, ElemRep] using hsr
      · push Not at hr
        obtain ⟨h1, h2⟩ := Tt_callee_elem e E ht hr
        exact ⟨_, h1, by rw [h2]; exact ht⟩
    | list _ => exact absurd ht id
    | keyed _ _ => exact absurd ht id
  | List e =>
    cases T with
    | list E =>
      by_cases hr : ∃ d, e = .Row d
      · obtain ⟨d, rfl⟩ := hr
        cases E <;> simp only [TyRep, ElemRep] at ht
        case row n =>
          obtain ⟨v, hv, hsr⟩ := TypesSingle_proof d n ht
          refine ⟨.List (.Inst v), ?_, ?_⟩
          · simp [plan.types.callee, hv]
          · simpa [Ty.callee, TyRep, ElemRep] using hsr
      · push Not at hr
        obtain ⟨h1, h2⟩ := Tt_callee_list e E ht hr
        exact ⟨_, h1, by rw [h2]; exact ht⟩
    | elem _ => exact absurd ht id
    | keyed _ _ => exact absurd ht id
  | Keyed s ps =>
    cases T with
    | keyed S P =>
      exact ⟨.Keyed s ps, by simp [plan.types.callee, TypesCloneTy_proof (.Keyed s ps)], by simpa [Ty.callee] using ht⟩
    | elem _ => exact absurd ht id
    | list _ => exact absurd ht id

theorem TypesIsOrdered_proof : TypesIsOrdered := by
  intro e E he
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals simp [Decides, plan.types.is_ordered, Elem.Ordered]

theorem TypesIsArgument_proof : TypesIsArgument := by
  intro e E he
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals simp [Decides, plan.types.is_argument, Elem.IsArgument]

theorem TypesRangeElem_proof : TypesRangeElem := by
  intro r R hr
  cases r <;> cases R <;> simp only [RangeOfRep] at hr
  · exact ⟨.Number, by simp [plan.types.range_elem], by simp [RangeOf.elem, ElemRep]⟩
  · rename_i m M
    exact ⟨.Measure m, by simp [plan.types.range_elem, Tt_clone_meas], by simpa [RangeOf.elem, ElemRep] using hr⟩

theorem Tt_part_elem (p : ir.syntax.Part) (P : Part) (hp : PartRep p P) :
    ∃ e, plan.types.part_elem p = .ok e ∧ ElemRep e P.elem := by
  cases p <;> cases P <;> simp only [PartRep] at hp
  · exact ⟨.Boolean, by simp [plan.types.part_elem], by simp [Part.elem, ElemRep]⟩
  · exact ⟨.Number, by simp [plan.types.part_elem], by simp [Part.elem, ElemRep]⟩
  · exact ⟨.Text, by simp [plan.types.part_elem], by simp [Part.elem, ElemRep]⟩
  · rename_i m M
    exact ⟨.Measure m, by simp [plan.types.part_elem, Tt_clone_meas], by simpa [Part.elem, ElemRep] using hp⟩

theorem TypesKeyPartElem_proof : TypesKeyPartElem := by
  intro k K hk
  cases k <;> cases K <;> simp only [KeyPartRep] at hk
  · rename_i p P
    obtain ⟨e, he, hr⟩ := Tt_part_elem p P hk
    exact ⟨e, by simp [plan.types.key_part_elem, he], by simpa [KeyPart.elem] using hr⟩
  · rename_i p P
    obtain ⟨e, he, hr⟩ := Tt_part_elem p P hk
    exact ⟨e, by simp [plan.types.key_part_elem, he], by simpa [KeyPart.elem] using hr⟩

theorem TypesKeyPartOf_proof : TypesKeyPartOf := by
  intro e E he
  have rep := KeyMaterial.part_rep he
  have eq := CopyTrace.direct_ok (KeyMaterial.build_part (s := BinderStorage.elements)
    (state := ()) (prior := []) (CopyTrace.direct_fresh _ _) trivial e)
  refine ⟨KeyMaterial.part e,by simp [plan.types.key_part_of,eq,uncurry,plan.types.copied],?_⟩
  cases h : KeyMaterial.part e with
  | none => rw [h] at rep; exact typ_optRep_none rep
  | some k => rw [h] at rep; exact typ_optRep_some rep

end Lemma.Link
