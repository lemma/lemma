module
public import Proofs.Plan.MeasuresShapeKey
public import Proofs.Plan.MeasuresBuiltin

/-! The parts of a key (`key_part_of`, `key_part_of_label`, `key_parts`) as `Elem.keyPart?` and
`Definition.keyParts` (package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem clone_meas_eq (m : ir.syntax.Meas) : plan.types.clone_meas m = ok m := by
  cases m with
  | Ratio => simp [plan.types.clone_meas]
  | Dimension d =>
    simp only [plan.types.clone_meas]
    have := alloc.slice.Slice.to_vec_spec (BuiltinClone (Usize × I64)) (alloc.vec.Vec.deref d)
      (fun x _ => meas_builtin_clone _ x)
    obtain ⟨r, hr, hs⟩ := spec_imp_exists this
    have hrd : r = d := by
      apply alloc.vec.Vec.ext
      have := congrArg Slice.val hs
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm
    rw [hr, hrd]
    simp only [Aeneas.Std.bind_ok]

theorem key_part_of_spec {e : ir.syntax.Elem} {E : Elem} (h : ElemRep e E) :
    plan.types.key_part_of e ⦃ o => match o with
      | none => E.keyPart? = none
      | some k => ∃ K, E.keyPart? = some K ∧ KeyPartRep k K ⦄ := by
  cases e <;> cases E <;> (simp only [ElemRep] at h)
  · simp [plan.types.key_part_of, plan.types.elem_part, Elem.keyPart?, Elem.part?, KeyPartRep, PartRep]
  · simp [plan.types.key_part_of, plan.types.elem_part, Elem.keyPart?, Elem.part?, KeyPartRep, PartRep]
  · simp [plan.types.key_part_of, plan.types.elem_part, Elem.keyPart?, Elem.part?, KeyPartRep, PartRep]
  · rename_i m M
    simp [plan.types.key_part_of, plan.types.elem_part, clone_meas_eq, Elem.keyPart?, Elem.part?,
      KeyPartRep, PartRep, h]
  · rename_i r R
    cases r <;> cases R <;> simp only [RangeOfRep] at h <;>
      simp [plan.types.key_part_of, plan.types.range_part, clone_meas_eq, Elem.keyPart?,
        RangeOf.part, KeyPartRep, PartRep, h]
  · simp [plan.types.key_part_of, plan.types.elem_part, Elem.keyPart?, Elem.part?, KeyPartRep, PartRep]
  · simp [plan.types.key_part_of, plan.types.elem_part, Elem.keyPart?, Elem.part?, KeyPartRep, PartRep]

theorem find_member_rep {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Definition}
    (hD : DefRep nodes d D) (label : Usize) :
    plan.measures.find_member d label ⦃ r => match r with
      | none => D.member label.val = none
      | some k => ∃ mr md, d.members.val[k.val]? = some mr ∧ D.member label.val = some md ∧
          MemberRep nodes mr md ⦄ := by
  refine spec_mono (find_member_spec d label) ?_
  intro r hr
  have hf := @meas_forall₂_find _ _ _ _ _ hD.1 (fun m => decide (m.label = label))
    (fun m => decide (m.label = label.val)) (fun a b hab => by
      have := hab.1
      simp only [decide_eq_decide]
      constructor
      · intro h; rw [← this.1, h]
      · intro h; exact UScalar.eq_of_val_eq (by rw [this.1]; exact h))
  have hfi : d.members.val.find? (fun m => decide (m.label = label)) =
      (d.members.val.findIdx? (fun m => decide (m.label = label))).bind (d.members.val[·]?) :=
    List.find?_eq_bind_findIdx?_getElem?
  cases r with
  | none =>
    rw [← hr] at hfi
    simp only [Option.map_none, Option.bind_none] at hfi
    rcases hf with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · simpa [Definition.member] using h2
    · rw [hfi] at h1; simp at h1
  | some k =>
    simp only [Option.map_some] at hr
    rw [← hr] at hfi
    simp only [Option.bind_some] at hfi
    rcases hf with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · rw [hfi] at h1
      have hlt := (List.findIdx?_eq_some_iff_getElem.mp hr.symm).1
      rw [List.getElem?_eq_getElem hlt] at h1
      simp at h1
    · rw [hfi] at h1
      exact ⟨a, b, h1, by simpa [Definition.member] using h2, hab⟩

/-- The part of a key that the member with a label is: one step of `Definition.keyParts`. -/
def keyAt (D : Definition) (l : Nat) : Option KeyPart :=
  (D.member l).bind fun m => match m.ty with | .elem e => e.keyPart? | _ => none

theorem keyParts_eq (D : Definition) : D.keyParts = D.key.mapM (keyAt D) := rfl

theorem key_part_of_label_spec {nodes : List ir.program.Node} {d : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes d D) (label : Usize) :
    plan.measures.key_part_of_label d label ⦃ o => match o with
      | none => keyAt D label.val = none
      | some k => ∃ K, keyAt D label.val = some K ∧ KeyPartRep k K ⦄ := by
  unfold plan.measures.key_part_of_label
  step with (find_member_rep hD label) as ⟨o, ho⟩
  cases o with
  | none => simp [spec_ok, keyAt, ho]
  | some k =>
    obtain ⟨mr, md, h1, h2, hM⟩ := ho
    have hlt : k.val < d.members.val.length := (List.getElem?_eq_some_iff.mp h1).1
    have hmr : d.members.val[k.val] = mr := by
      rw [List.getElem?_eq_getElem hlt] at h1; exact Option.some.inj h1
    dsimp only
    step as ⟨m1, hm1⟩
    have hm1' : m1 = mr := by rw [hm1, hmr]
    subst hm1'
    have hty := hM.2.1
    cases hT : m1.ty with
    | Elem e =>
      rw [hT] at hty
      cases hmd : md.ty with
      | elem E =>
        rw [hmd] at hty
        refine spec_mono (key_part_of_spec hty) ?_
        intro o ho
        cases o with
        | none => simpa [keyAt, h2, hmd] using ho
        | some K =>
          obtain ⟨K', hK', hR⟩ := ho
          exact ⟨K', by simpa [keyAt, h2, hmd] using hK', hR⟩
      | list E => rw [hmd] at hty; simp [TyRep] at hty
      | keyed s qs => rw [hmd] at hty; simp [TyRep] at hty
    | List e =>
      rw [hT] at hty
      cases hmd : md.ty with
      | elem E => rw [hmd] at hty; simp [TyRep] at hty
      | list E => simp [spec_ok, keyAt, h2, hmd]
      | keyed s qs => rw [hmd] at hty; simp [TyRep] at hty
    | Keyed v ps =>
      rw [hT] at hty
      cases hmd : md.ty with
      | elem E => rw [hmd] at hty; simp [TyRep] at hty
      | list E => rw [hmd] at hty; simp [TyRep] at hty
      | keyed s qs => simp [spec_ok, keyAt, h2, hmd]

theorem mapM_of_forall₂ {α β : Type} (g : α → Option β) {l : List α} {qs : List β}
    (h : List.Forall₂ (fun a b => g a = some b) l qs) : l.mapM g = some qs := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr, ih]

theorem mapM_none_of_mem {α β : Type} (g : α → Option β) (l : List α) (x : α) (hx : x ∈ l)
    (hg : g x = none) : l.mapM g = none := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases hga : g a with
    | none => simp [hga]
    | some b =>
      rcases List.mem_cons.mp hx with rfl | h
      · rw [hga] at hg; simp at hg
      · simp [hga, ih h]

theorem key_parts_spec {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Definition}
    (hD : DefRep nodes d D) :
    plan.measures.key_parts d ⦃ r => match r with
      | none => D.keyParts = none
      | some v => ∃ ps, D.keyParts = some ps ∧ List.Forall₂ KeyPartRep v.val ps ⦄ := by
  unfold plan.measures.key_parts plan.measures.key_parts_loop
  have hkey : List.Forall₂ NatRep d.key.val D.key := hD.2.1
  have hlen : d.key.val.length = D.key.length := hkey.length_eq
  have hmax : d.key.val.length ≤ Usize.max := d.key.property
  have hloop : loop (fun (q : alloc.vec.Vec ir.syntax.KeyPart × Bool × Usize) =>
      plan.measures.key_parts_loop.body d q.1 q.2.1 q.2.2)
      (alloc.vec.Vec.new ir.syntax.KeyPart, true, 0#usize) ⦃ r =>
      (r.2 = true → ∃ qs, List.Forall₂ (fun a b => keyAt D a = some b) D.key qs ∧
        List.Forall₂ KeyPartRep r.1.val qs) ∧ (r.2 = false → D.keyParts = none) ⦄ := by
    apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec ir.syntax.KeyPart × Bool × Usize) =>
        d.key.val.length - q.2.2.val)
      (inv := fun q => q.2.2.val ≤ d.key.val.length ∧
        ((q.2.1 = true ∧ ∃ qs, List.Forall₂ (fun a b => keyAt D a = some b) (D.key.take q.2.2.val) qs ∧
            List.Forall₂ KeyPartRep q.1.val qs) ∨
          (q.2.1 = false ∧ D.keyParts = none)))
    · rintro ⟨parts, ok1, i⟩ ⟨hi, hinv⟩
      simp only at hi hinv ⊢
      unfold plan.measures.key_parts_loop.body
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        rcases hinv with ⟨h, _⟩ | ⟨-, h⟩
        · simp at h
        · exact ⟨by simp, fun _ => h⟩
      | true =>
        simp only [ite_true]
        obtain ⟨qs, hqs, hpr⟩ : ∃ qs, List.Forall₂ (fun a b => keyAt D a = some b) (D.key.take i.val) qs ∧
            List.Forall₂ KeyPartRep parts.val qs := by
          rcases hinv with ⟨-, h⟩ | ⟨h, _⟩
          · exact h
          · simp at h
        by_cases hlt : i.val < d.key.val.length
        · have hlt' : i < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt
          simp only [hlt', ite_true]
          step as ⟨i2, hi2⟩
          have hiD : i.val < D.key.length := by omega
          obtain ⟨b, hb, hbR⟩ := meas_forall₂_getElem?' hkey i.val i2
            (by rw [List.getElem?_eq_getElem hlt, hi2])
          have hbi : D.key[i.val] = b := by
            rw [List.getElem?_eq_getElem hiD] at hb; exact Option.some.inj hb
          have hi2v : i2.val = b := hbR.1
          step with (key_part_of_label_spec hD i2) as ⟨o, ho⟩
          cases o with
          | none =>
            step as ⟨i3, hi3⟩
            refine ⟨by omega, Or.inr ?_, by omega⟩
            rw [keyParts_eq]
            exact mapM_none_of_mem _ _ b (by rw [← hbi]; exact List.getElem_mem hiD) (by rw [← hi2v]; exact ho)
          | some p =>
            obtain ⟨K, hK, hKR⟩ := ho
            have hplen : parts.val.length < Usize.max := by
              have := hpr.length_eq
              have := hqs.length_eq
              simp at this
              omega
            step as ⟨parts2, hp2⟩
            step as ⟨i3, hi3⟩
            refine ⟨by omega, Or.inl ⟨qs ++ [K], ?_, ?_⟩, by omega⟩
            · rw [hi3, List.take_succ_eq_append_getElem hiD, hbi]
              exact List.rel_append hqs (List.Forall₂.cons (by rw [hi2v] at hK; exact hK) .nil)
            · rw [hp2]
              exact List.rel_append hpr (List.Forall₂.cons hKR .nil)
        · have hlt' : ¬ i < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt
          simp only [hlt', ite_false, spec_ok]
          have hi' : i.val = d.key.val.length := by omega
          refine ⟨fun _ => ⟨qs, ?_, hpr⟩, fun h => by simp at h⟩
          rw [hi', hlen, List.take_length] at hqs
          exact hqs
    · refine ⟨by simp, Or.inl ⟨rfl, [], by simp, ?_⟩⟩
      simp [alloc.vec.Vec.new]
  refine spec_bind hloop ?_
  rintro ⟨parts, ok1⟩ ⟨h1, h2⟩
  cases ok1
  · simp [spec_ok]
    exact h2 rfl
  · simp [spec_ok]
    obtain ⟨qs, hq, hp⟩ := h1 (by rfl)
    exact ⟨qs, by rw [keyParts_eq]; exact mapM_of_forall₂ _ hq, hp⟩

end Lemma.Link.Meas
