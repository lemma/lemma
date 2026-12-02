module
public import Proofs.Machine.Order
public import Proofs.Defined

/-! Package M1 (cost): the places that the rule of an entry reads are places of the answer, so the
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
  obtain ⟨e', he', hp, -⟩ := ofEntries_exists hx
  exact ⟨e', he', hp⟩

/-- The distinct places that an entry reads are at most as many as the entries of the answer. -/
theorem reads_dedup_le {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {e : Entry} (he : e ∈ E) :
    e.reads.dedup.length ≤ E.length := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hsub : e.reads.dedup ⊆ E.map (·.place) := by
    intro r hr
    obtain ⟨e', he', hp⟩ := reads_have_entries hE hi r (List.mem_dedup.mp hr)
    exact List.mem_map.mpr ⟨e', List.mem_of_mem_take he', hp⟩
  have := ((List.nodup_dedup e.reads).subperm hsub).length_le
  simpa using this

end Lemma.Machine
