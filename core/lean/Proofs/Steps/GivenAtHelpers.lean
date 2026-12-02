module
public import Proofs.Steps.GivenAt

/-! Package S2: `Helper.instanceAt` and `Helper.instanceAtNeed` from `gv_instance_at_need`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem helper_instanceAtNeed_proof (hSegs : GvPathSegments)
    (hApp : GvApplication) : Helper.instanceAtNeed := by
  intro ctx heap c L memo es q k hE hq hroom M' i rs hM hia
  obtain ⟨r, hr, hpost⟩ := gv_spec_ok (gv_instance_at_need hSegs hApp hE hq hroom hM hia)
  obtain ⟨s, heap'⟩ := r
  refine ⟨s, heap', hr, hpost.1, hpost.2.2.1, ?_⟩
  have hnodes := hpost.2.2.2
  cases s with
  | Found j rs' =>
    obtain ⟨I, rs'', hI', hrs, hat⟩ := hnodes
    intro I' rs''' hI'' hrs'
    have e1 := Lists.instanceFun hI' I' hI''
    have e2 := Lists.placesFun hrs hrs'
    subst e1; subst e2
    exact hat
  | Need p =>
    obtain ⟨hex, hall⟩ := hnodes
    exact ⟨hex, fun πp hπ => (hall πp hπ).1⟩

theorem helper_instanceAt_proof (hSegs : GvPathSegments)
    (hApp : GvApplication) : Helper.instanceAt := by
  intro ctx heap c L memo es q k hE hq hroom i rs hia
  obtain ⟨r, hr, hpost⟩ := gv_spec_ok
    (gv_instance_at_need hSegs hApp hE hq hroom (fun _ _ h => h) hia)
  obtain ⟨s, heap'⟩ := r
  have hnodes := hpost.2.2.2
  cases s with
  | Found j rs' =>
    obtain ⟨I, rs'', hI', hrs, hat⟩ := hnodes
    obtain ⟨e1, e2⟩ := InstanceAt.fun hat hia
    subst e1; subst e2
    exact ⟨j, rs', heap', hr, hpost.1, hpost.2.2.1, hI', hrs⟩
  | Need p =>
    obtain ⟨⟨πp, hπ⟩, hall⟩ := hnodes
    obtain ⟨hn, rs1, hrs1, hmem⟩ := hall πp hπ
    exact absurd hn.1 (hrs1.in_memo _ hmem)

end Lemma.Link
