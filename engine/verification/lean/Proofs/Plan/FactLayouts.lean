module
public import Proofs.Plan.ApplicationCount
public import Specification.Ir.FactStorage
public import Proofs.Plan.WalkEvents

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

theorem application_arguments {P : Program} {A : Annotations} (fit : P.Fits)
    {x} (found : x ∈ P.applications A) : x.2.2.1.length ≤ P.largest := by
  rw [applications_eq] at found
  obtain ⟨⟨D,i⟩,atD,app⟩ := List.mem_flatMap.mp found
  have indexed : P.definitions[i]? = some D := List.mem_zipIdx_iff_getElem?.mp atD
  obtain ⟨⟨e,b,a⟩,present,eq⟩ := List.mem_filterMap.mp app
  have size := ((Program.largest_spec fit.2.2.1).2.2 e
    (occs_hasExpr P A i D indexed _ present)).1
  cases e <;> simp only [reduceCtorEq] at eq
  cases eq
  simpa [Expr.parts] using size

theorem argument_layout {P : Program} {A : Annotations} (fit : P.Fits)
    {x} (found : x ∈ P.applications A) {word : Nat} (small : word ≤ 8) :
    x.2.2.1.length * word < 2 ^ (Usize.numBits - 1) := by
  have count := application_arguments fit found
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  exact layout_of_room (by omega) (by omega)

theorem flags_layout {P : Program} (fit : P.Fits)
    {D : Definition} (found : D ∈ P.definitions) :
    D.members.length * 1 < 2 ^ (Usize.numBits - 1) := by
  have bound : D.members.length ≤ P.memberCount :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨D,found,rfl⟩)
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  exact layout_of_room (by omega) (by decide)

theorem table_layout {α : Type} {items : List α} {length : α → Nat} {header stride : Nat}
    (outer : items.length * header < 2 ^ (Usize.numBits - 1))
    (inner : ∀ x ∈ items, length x * stride < 2 ^ (Usize.numBits - 1)) :
    Addressable Usize.numBits (tableEvents items length header stride) := by
  have fresh : ∀ n w, n * w < 2 ^ (Usize.numBits - 1) →
      Addressable Usize.numBits (freshEvents n w) := by
    intro n w bound
    unfold freshEvents
    split <;> simp [Addressable,bound]
  refine Addressable.append (fresh _ _ outer) ⟨?_,?_⟩
  · intro n h
    obtain ⟨x,mem,step⟩ := List.mem_flatMap.mp h
    exact (fresh _ _ (inner x mem)).1 n step
  · intro n h
    obtain ⟨x,mem,step⟩ := List.mem_flatMap.mp h
    exact (fresh _ _ (inner x mem)).2 n step

theorem facts_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) {header word : Nat} (hs : header ≤ 24) (ws : word ≤ 8) :
    Addressable Usize.numBits (factEvents P A header word) := by
  have bound := apps_total_le P A
  have trees := ann.2.1
  have room := nodeLimit_room.1
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  refine Addressable.append (table_layout (layout_of_room (by omega) (by omega))
    (fun x mem => argument_layout fit mem ws)) ?_
  exact table_layout (layout_of_room (by omega) (by omega)) (fun D mem => flags_layout fit mem)

end Lemma.Link.PlanRoom
