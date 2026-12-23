module
public import Proofs.Plan.MeasuresShapeParts
public import Proofs.Plan.ScopeLookup

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- A key of which every label is a member has its parts when its parts are found. -/
theorem keyParts_members {D : Definition} {ps : List KeyPart} (h : D.keyParts = some ps) :
    ∀ k ∈ D.key, (D.member k).isSome = true := by
  intro k hk
  by_contra hn
  have hnone : D.member k = none := by simpa using hn
  have : D.keyParts = none := by
    unfold Definition.keyParts
    exact mapM_none_of_mem _ _ k hk (by simp [hnone])
  rw [this] at h
  simp at h

theorem KeyShape.valid_iff {D : Definition} {out : Bool}
    (nodup : D.key.Nodup) (shape : KeyShape D.keyParts true out) :
    out = true ↔ Program.KeyOk D := by
  unfold KeyShape at shape
  rw [shape]
  constructor
  · rintro ⟨-, parts⟩
    obtain ⟨ps, eq⟩ := Option.isSome_iff_exists.mp parts
    exact ⟨nodup, keyParts_members eq, fun _ => ⟨ps, eq⟩⟩
  · intro h
    refine ⟨rfl, ?_⟩
    by_cases empty : D.key = []
    · simp [keyParts_eq, empty]
    · exact Option.isSome_iff_exists.mpr (h.2.2 empty)

theorem key_range_spec {rp : ir.program.Program} {members : eval.table.KeyTable}
    (ht : KeyTableRep members (onTwo (memberAt rp))) (d : Usize)
    {nodes : List ir.program.Node} {dr : ir.program.Definition} {D : Definition}
    (hd : rp.definitions.val[d.val]? = some dr) (hD : DefRep nodes dr D) (label : Usize) :
    plan.measures.key_range members d dr label ⦃ r => match r with
      | none => keyAt D label.val = none
      | some b => ∃ p, keyAt D label.val = some p ∧ (b = true ↔ p.IsRange) ⦄ := by
  unfold plan.measures.key_range
  rw [declaration_lookup_eq ht d label hd]
  step with (find_member_rep hD label) as ⟨o, ho⟩
  cases o with
  | none => simp [spec_ok, keyAt, ho]
  | some k =>
    obtain ⟨mr, md, h1, h2, hM⟩ := ho
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h1
    dsimp only
    step as ⟨m, hm⟩
    rw [hm, eq]
    have ty := hM.2.1
    cases t : mr.ty <;> cases u : md.ty <;> rw [t, u] at ty <;>
      simp only [TyRep] at ty <;> simp [spec_ok, keyAt, h2, u]
    rename_i e E
    cases e <;> cases E <;> simp only [ElemRep] at ty <;>
      simp [spec_ok, Elem.keyPart?, Elem.part?, KeyPart.IsRange]

theorem key_shape_spec {rp : ir.program.Program} {members : eval.table.KeyTable}
    (ht : KeyTableRep members (onTwo (memberAt rp))) (d : Usize)
    {nodes : List ir.program.Node} {dr : ir.program.Definition} {D : Definition}
    (hd : rp.definitions.val[d.val]? = some dr) (hD : DefRep nodes dr D) :
    plan.measures.key_shape members d dr ⦃ o => KeyShape D.keyParts true o ⦄ := by
  have hkey : List.Forall₂ NatRep dr.key.val D.key := hD.2.1
  have hlen : dr.key.val.length = D.key.length := hkey.length_eq
  have hmax : dr.key.val.length ≤ Usize.max := dr.key.property
  unfold plan.measures.key_shape plan.measures.key_shape_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => dr.key.val.length - q.2.val)
    (inv := fun q => ∀ o, KeyShape ((D.key.drop q.2.val).mapM (keyAt D)) q.1 o →
      KeyShape D.keyParts true o)
  · rintro ⟨valid, i⟩ rest
    dsimp only at rest ⊢
    unfold plan.measures.key_shape_loop.body
    dsimp only
    split_ifs with validTrue hi
    · have lt : i.val < dr.key.val.length := by simpa [UScalar.lt_equiv] using hi
      step as ⟨l, hl⟩
      obtain ⟨x, hx, hr⟩ := Tt_F2_get' hkey i.val l (by rw [List.getElem?_eq_getElem lt, hl])
      have hiD : i.val < D.key.length := by omega
      have eq : D.key[i.val] = l.val := by
        rw [List.getElem?_eq_getElem hiD] at hx
        exact (Option.some.inj hx).trans hr.1.symm
      rw [List.drop_eq_getElem_cons hiD, eq] at rest
      step with (key_range_spec ht d hd hD l) as ⟨o, ho⟩
      have same : o.isSome = (keyAt D l.val).isSome := by
        cases o with
        | none => simp [show keyAt D l.val = none from ho]
        | some b =>
          obtain ⟨p,hp,-⟩ := ho
          simp [hp]
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      intro out h
      rw [hj] at h
      apply rest
      rw [validTrue]
      cases he : keyAt D l.val <;> cases tail : (D.key.drop (i.val + 1)).mapM (keyAt D) <;>
        simp [KeyShape, he, same, tail] at h ⊢ <;> exact h
    · have done : dr.key.val.length ≤ i.val := by simpa [UScalar.lt_equiv] using hi
      simp only [spec_ok]
      apply rest
      simp [KeyShape, List.drop_eq_nil_of_le (show D.key.length ≤ i.val by omega)]
    · simp only [spec_ok]
      apply rest
      simp [KeyShape, validTrue]
  · intro o h
    simpa [keyParts_eq] using h

end Lemma.Link.Meas
