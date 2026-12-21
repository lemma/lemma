module
public import Proofs.Plan.MeasuresShapeKey
public import Proofs.Plan.MeasuresBuiltin
public import Proofs.Plan.TypesClone

/-! Member lookup and the declaration of a composite key. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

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

end Lemma.Link.Meas
