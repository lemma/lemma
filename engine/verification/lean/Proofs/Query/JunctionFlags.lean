module

public import Proofs.Query.RustLists1Join
public import Proofs.Query.RuleTry

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldMono (repRep_mono)
open Lemma.Link.WorldEnsure (from_halt)

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-! ## What the Rust joins -/

theorem jrust_iff {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place} {n : Nat}
    (hl : sc.length ≤ n) (o : Outcome) :
    JRust w b R sc n o ↔
      JHit b (sc.map fun ρ => (R ρ).rep) (junctionReads b (sc.map fun ρ => (R ρ).rep)) o ∨
      ((junctionReads b (sc.map fun ρ => (R ρ).rep) = n ∧
          ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true) ∧
        (((∀ ρ ∈ sc.take n, otherValue b (R ρ).rep = true) ∧ o = .val (.bool (!b))) ∨
          VSet w sc n o)) := by
  have hH : JHit b (sc.map fun ρ => (R ρ).rep) (junctionReads b (sc.map fun ρ => (R ρ).rep)) o ↔
      (o = .val (.bool b) ∧ ∃ k ρ, k < junctionReads b (sc.map fun ρ => (R ρ).rep) ∧
        sc[k]? = some ρ ∧ (R ρ).rep.mayBool b = true) := by
    unfold JHit
    constructor
    · rintro ⟨ho, k, a, hk, ha, hb⟩
      rw [List.getElem?_map] at ha
      obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨ho, k, ρ, hk, hρ, hb⟩
    · rintro ⟨ho, k, ρ, hk, hρ, hb⟩
      exact ⟨ho, k, _, hk, by rw [List.getElem?_map, hρ]; rfl, hb⟩
  have hE : (junctionReads b (sc.map fun ρ => (R ρ).rep) = n ∧
        ∀ ρ ∈ sc.take n, (R ρ).rep.mayNot b = true) ↔
      (sc.length = n ∧ ∀ ρ ∈ sc, (R ρ).rep.mayNot b = true) := by
    constructor
    · rintro ⟨hm, hall⟩
      have h1 := junctionReads_le (b := b) (sc.map fun ρ => (R ρ).rep)
      rw [List.length_map] at h1
      rw [List.take_of_length_le hl] at hall
      exact ⟨by omega, hall⟩
    · rintro ⟨hs, hall⟩
      refine ⟨?_, by rw [List.take_of_length_le hl]; exact hall⟩
      rw [junctionReads_all _ (fun r hr => by
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
        exact hall ρ hρ), List.length_map, hs]
  rw [hH]
  unfold JRust
  constructor
  · rintro (h | ⟨hs, hall, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hE.mpr ⟨hs, hall⟩, ?_⟩
      rw [List.take_of_length_le hl]
      rcases h with ⟨ho, hv⟩ | ⟨ρ, hρ, hm, hnv⟩
      · exact Or.inl ⟨hv, ho⟩
      · exact Or.inr ⟨ρ, by rw [List.take_of_length_le hl]; exact hρ, hm, hnv⟩
  · rintro (h | ⟨hEm, h⟩)
    · exact Or.inl h
    · obtain ⟨hs, hall⟩ := hE.mp hEm
      refine Or.inr ⟨hs, hall, ?_⟩
      rw [List.take_of_length_le hl] at h
      rcases h with ⟨hv, ho⟩ | ⟨ρ, hρ, hm, hnv⟩
      · exact Or.inl ⟨ho, hv⟩
      · exact Or.inr ⟨ρ, by rw [List.take_of_length_le hl] at hρ; exact hρ, hm, hnv⟩

theorem JunctionFlags.outputs {w : Late.World} {b : Bool} {R : Place → ARec} {sc : List Place}
    {n m : Nat} {hit every values violation present : Bool}
    (h : JunctionFlags w b R sc n m m hit every values violation present)
    (hl : sc.length ≤ n) (hm : junctionReads b (sc.map fun ρ => (R ρ).rep) = m)
    (o : Outcome) :
    JRust w b R sc n o ↔ (hit = true ∧ o = .val (.bool b)) ∨
      ((every && values) = true ∧ o = .val (.bool (!b))) ∨
      ((every && violation) = true ∧ VSet w sc m o) := by
  rw [jrust_iff hl, hm]
  have hits : JHit b (sc.map fun ρ => (R ρ).rep) m o ↔ hit = true ∧ o = .val (.bool b) := by
    rw [h.reached, ← jHit_any]
    constructor
    · exact fun ho => ⟨⟨o, ho⟩, ho.1⟩
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨he,hx.2⟩
  rw [hits, Bool.and_eq_true, Bool.and_eq_true, h.through, h.other, h.causes.1]
  by_cases e : m = n
  · subst n
    constructor
    · rintro (hit' | ⟨⟨-, hgo⟩, hval | hv⟩)
      · exact Or.inl hit'
      · exact Or.inr (Or.inl ⟨⟨⟨rfl, hgo⟩, hval.1⟩, hval.2⟩)
      · exact Or.inr (Or.inr ⟨⟨⟨rfl, hgo⟩, ⟨o, hv⟩⟩, hv⟩)
    · tauto
  · simp [e]

end Lemma.Link.QueryLists
