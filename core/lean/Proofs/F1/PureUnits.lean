module
public import Proofs.F1.UnitOut
public import Specification.Link.Dimensions

/-! Package F1: `Pure.unitOut`, `Pure.sizeOut` and `Pure.sizePlaces` (for units that the table has). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

theorem Pure.unitOut_proof : Pure.unitOut := by
  intro ctx heap c frame Φ exps dim vs xs es d henv hfr hexps hdim hvs names hnames
  obtain ⟨hp, hW, hwf, hδ, hroom, hsm, hT⟩ := henv
  unfold HeapRoom at hroom
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (unit_out_spec hp hT hW hwf hsm (by omega) hfr hexps hdim hvs hnames)
  exact ⟨r, heap', hr, hg.1, hg.2.1, hrep⟩

theorem Pure.sizeOut_proof : Pure.sizeOut := by
  intro ctx heap c frame m u Φ ml ul o o' henv hfr hm hu ho
  obtain ⟨hp, hW, hwf, hδ, hroom, hsm, hT⟩ := henv
  unfold HeapRoom at hroom
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (size_out_spec hp hT hW hwf hsm (by omega) hfr hm hu ho)
  exact ⟨r, heap', hr, hg.1, hg.2.1, hrep⟩

theorem Pure.sizePlacesNodes_proof : Pure.sizePlacesNodes := by
  intro ctx heap c names os os' henv hlen hos nl hn hex
  obtain ⟨hp, hW, hwf, hδ, hroom, hsm, hT⟩ := henv
  unfold HeapRoom at hroom
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (size_places_loop_spec hwf hT names os nl os' hn hos hex (by
      have : (2:Nat) ^ 44 < 2 ^ 45 := by norm_num
      omega))
  have hz : (nl.zip os').length ≤ names.val.length := by
    have := hn.length_eq; simp [List.length_zip]; omega
  simp only at hg hrep
  refine ⟨r, heap', ?_, hg.1, hg.2.1, by have := hg.2.2.1; omega, hrep⟩
  unfold eval.units.size_places
  exact hr

end Lemma.Link
