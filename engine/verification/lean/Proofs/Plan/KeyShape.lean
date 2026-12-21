module
public import Proofs.Plan.MeasuresShapeParts
public import Proofs.Plan.ScopeLookup

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- A missing or unsuitable part takes precedence over a range out of position. -/
def KeyShape (parts : Option (List KeyPart)) (valid : Bool) (out : Option Bool) : Prop :=
  match out with
  | none => parts = none
  | some ok => ∃ ps, parts = some ps ∧
      (ok = true ↔ valid = true ∧ ∀ p ∈ ps.dropLast, ¬p.IsRange)

theorem key_shape_cons {D : Definition} {label : Nat} {labels : List Nat}
    {p : KeyPart} {valid next : Bool} {out : Option Bool}
    (part : keyAt D label = some p)
    (keep : next = true ↔ valid = true ∧ (labels ≠ [] → ¬p.IsRange))
    (rest : KeyShape (labels.mapM (keyAt D)) next out) :
    KeyShape ((label :: labels).mapM (keyAt D)) valid out := by
  cases out with
  | none =>
    change labels.mapM (keyAt D) = none at rest
    simp [KeyShape, part, rest]
  | some ok =>
    obtain ⟨ps, hps, good⟩ := rest
    refine ⟨p :: ps, by simp [part, hps], ?_⟩
    rw [good, keep]
    cases labels with
    | nil =>
      simp at hps
      subst ps
      simp
    | cons l ls =>
      cases ps with
      | nil =>
        cases h : keyAt D l <;> cases hs : ls.mapM (keyAt D) <;> simp [h, hs] at hps
      | cons q qs =>
        rw [List.dropLast_cons_of_ne_nil (show q :: qs ≠ [] by simp)]
        simp [and_assoc]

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

theorem KeyShape.valid_iff {D : Definition} {out : Option Bool}
    (nodup : D.key.Nodup) (shape : KeyShape D.keyParts true out) :
    out = some true ↔ Program.KeyOk D := by
  constructor
  · intro h
    subst out
    obtain ⟨parts, eq, ok⟩ := shape
    exact ⟨nodup, keyParts_members eq, fun _ => ⟨parts, eq, (ok.mp rfl).2⟩⟩
  · intro h
    obtain ⟨ps, eq, valid⟩ : ∃ ps, D.keyParts = some ps ∧ ∀ p ∈ ps.dropLast, ¬p.IsRange := by
      by_cases empty : D.key = []
      · exact ⟨[], by simp [keyParts_eq, empty], by simp⟩
      · exact h.2.2 empty
    cases out with
    | none => simp [KeyShape, eq] at shape
    | some b =>
      obtain ⟨qs, hqs, good⟩ := shape
      have same := Option.some.inj (hqs.symm.trans eq)
      subst qs
      exact congrArg some (good.mpr ⟨rfl, valid⟩)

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
    by_cases hi : i.val < dr.key.val.length
    · have lt : i < alloc.vec.Vec.len dr.key := by simpa [UScalar.lt_equiv] using hi
      simp only [lt, ite_true]
      step as ⟨l, hl⟩
      obtain ⟨x, hx, hr⟩ := Tt_F2_get' hkey i.val l (by rw [List.getElem?_eq_getElem hi, hl])
      have hiD : i.val < D.key.length := by omega
      have eq : D.key[i.val] = l.val := by
        rw [List.getElem?_eq_getElem hiD] at hx
        exact (Option.some.inj hx).trans hr.1.symm
      rw [List.drop_eq_getElem_cons hiD, eq] at rest
      step with (key_range_spec ht d hd hD l) as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        change keyAt D l.val = none at ho
        apply rest
        simp [KeyShape, ho]
      | some range =>
        obtain ⟨part, hp, hrange⟩ := ho
        have nonempty : D.key.drop (i.val + 1) ≠ [] ↔ i.val + 1 < dr.key.val.length := by
          simp [hlen]
        cases range <;> simp only [ite_true, Bool.false_eq_true, ite_false, bind_ok]
        · step as ⟨j, hj⟩
          refine ⟨?_, by omega⟩
          intro o h
          apply rest
          rw [hj] at h
          exact key_shape_cons hp (by simp [← hrange]) h
        · step as ⟨j, hj⟩
          split <;> rename_i test <;> step as ⟨k, hk⟩ <;> refine ⟨?_, by omega⟩ <;>
            intro o h <;> apply rest <;> rw [hk] at h <;>
            refine key_shape_cons hp ?_ h <;> simp [← hrange, nonempty] <;>
            simp [UScalar.lt_equiv, hj] at test <;> omega
    · have lt : ¬ i < alloc.vec.Vec.len dr.key := by simpa [UScalar.lt_equiv] using hi
      simp only [lt, ite_false, spec_ok]
      apply rest
      simp [KeyShape, List.drop_eq_nil_of_le (show D.key.length ≤ i.val by omega)]
  · intro o h
    simpa [keyParts_eq] using h

end Lemma.Link.Meas
