module
public import Proofs.Reasons.TypingShapeMain
public import Proofs.Reasons.TypingMeasureSpot

/-! The spot of a definition: `definition_reasons` (`DefinitionPiece`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem definition_tyQ (P : Program) (A : Annotations) (dl : Nat) (D : Definition)
    (hD : P.definitions[dl]? = some D) (c : Reason) :
    TyQ P A (.definition dl) c ↔ P.ShapeFails D c := by
  constructor
  · rintro ⟨⟨D', hD', hf⟩, -⟩
    rw [hD] at hD'; cases hD'
    exact hf
  · intro h
    refine ⟨⟨D, hD, h⟩, ?_⟩; intro hh
    cases c <;> simp_all [Program.ShapeFails, Reason.WalksExpression]

theorem definition_tyF (P : Program) (A : Annotations) (dl : Nat) (c : Reason) :
    ¬ TyF P A (.definition dl) c := by
  simp [TyF, Spot.Secondary]

theorem definitionPiece_proof : DefinitionPiece := by
  intro dd P A rep hP hA members ht d dl hd out hout
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  have hprog : ProgramRep dd.program P := rep.1
  by_cases hlt : d < alloc.vec.Vec.len dd.program.definitions
  · have hdl' : d.val < dd.program.definitions.val.length := (vec_len_lt _ d).mp hlt
    have hget : dd.program.definitions.val[d.val]? = some dd.program.definitions.val[d.val] :=
      List.getElem?_eq_getElem hdl'
    obtain ⟨D, hD', hdr⟩ := Lemma.Ir.forall₂_getElem? hprog.1 hget
    have hD : P.definitions[dl]? = some D := by rw [← hd.1]; exact hD'
    have hnl : D.tables.length < nameLimit :=
      (hP.2.2.1.2.2.2.1 D (List.mem_of_getElem? hD)).2.2.1
    have len : D.tables.length ≤ P.tableCount :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Definition => x.tables.length)
        (List.mem_of_getElem? hD))
    have bounds := hP.items
    have space := lt_nodeLimit hnl (by omega)
    obtain ⟨o, ho, new, hv, hare, hlen⟩ :=
      (definition_reasons_spec dd.program P hprog ht d D _ hdl' rfl hdr (TyF P A (.definition dl))
        (definition_tyF P A dl) hnl out (by unfold tyRoomIn at hout; omega))
    refine ⟨o, new, ho, hv, hare.congr (fun c => ?_) , ?_⟩
    · exact (definition_tyQ P A dl D hD c).symm
    · unfold tyRoomNew; omega
  · unfold plan.typing_reasons.definition_reasons
    simp only [uncurry, SC.delivered_value, hlt, ↓reduceIte]
    refine ⟨out, [], rfl, by simp, (TyAre.nil _ _).congr (fun c => ?_), by simp⟩
    constructor
    · intro h; exact h.elim
    · rintro ⟨⟨D', hD', -⟩, -⟩
      have h1 : ¬ d.val < dd.program.definitions.val.length := fun h => hlt ((vec_len_lt _ d).mpr h)
      have h2 : dd.program.definitions.val.length = P.definitions.length := hprog.1.length_eq
      have := (List.getElem?_eq_some_iff.mp hD').1
      have h3 := hd.1
      omega

end Lemma.Link
