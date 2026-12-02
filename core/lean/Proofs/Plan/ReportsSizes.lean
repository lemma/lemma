module
public import Specification.Link.Plan

/-! The trees of evidence at the spots of a representable program are fewer than `2^32` nodes. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem le_sum_of_mem' {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

theorem spotNodes_ge {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) :
    (D.members.map fun m => (A.member dl m.label).size).sum +
      (D.tables.map fun t => (t.rows.map fun r => (A.size dl t.measure r.name).size).sum).sum ≤
      Annotations.spotNodes P A := by
  unfold Annotations.spotNodes
  have hz : (D, dl) ∈ P.definitions.zipIdx :=
    List.mem_of_getElem? (by simp [hD] : P.definitions.zipIdx[dl]? = some (D, dl))
  exact le_sum_of_mem' P.definitions.zipIdx (fun p =>
    (p.1.members.map fun m => (A.member p.2 m.label).size).sum +
      (p.1.tables.map fun t => (t.rows.map fun r => (A.size p.2 t.measure r.name).size).sum).sum) hz

theorem member_tree_lt {P : Program} {A : Annotations} (hA : Annotations.Representable P A)
    {dl : Nat} {D : Definition} (hD : P.definitions[dl]? = some D) {m : MemberDecl}
    (hm : m ∈ D.members) : (A.member dl m.label).size < nameLimit := by
  have h1 := spotNodes_ge (A := A) hD
  have h2 := le_sum_of_mem' D.members (fun m => (A.member dl m.label).size) hm
  have := hA.2
  omega

theorem size_tree_lt {P : Program} {A : Annotations} (hA : Annotations.Representable P A)
    {dl : Nat} {D : Definition} (hD : P.definitions[dl]? = some D) {t : Table}
    (ht : t ∈ D.tables) {r : UnitRow} (hr : r ∈ t.rows) :
    (A.size dl t.measure r.name).size < nameLimit := by
  have h1 := spotNodes_ge (A := A) hD
  have h2 := le_sum_of_mem' t.rows (fun r => (A.size dl t.measure r.name).size) hr
  have h3 := le_sum_of_mem' D.tables
    (fun t => (t.rows.map fun r => (A.size dl t.measure r.name).size).sum) ht
  have := hA.2
  omega

end Lemma.Link
