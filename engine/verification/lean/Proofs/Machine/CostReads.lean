module
public import Proofs.Machine.Order
public import Proofs.Defined

/-! The places that the rule of an entry reads are places of the answer, so the
distinct ones are at most as many as the entries. (The list `reads` itself may repeat a place: the
rule of `unique` and of `index` reads the key places of an instance again for every element that is
that instance.) -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Classical

/-- Every place that an entry reads has an entry before it. -/
theorem reads_have_entries {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {i : Nat} {e : Entry}
    (hi : E[i]? = some e) : ∀ r ∈ e.reads, ∃ e' ∈ E.take i, e'.place = r := by
  intro r hr
  obtain ⟨x, hx⟩ := (hE.2 i e hi).defd r hr
  obtain ⟨e', he', hp, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hx
  exact ⟨e', he', hp⟩

end Lemma.Machine
