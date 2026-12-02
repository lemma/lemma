module
public import Proofs.BoundNodes

/-! The length bound of the answer (`Program.bound`), the instances of the cover: which instances a
definition has in an answer. The cover theorem is in `Proofs/BoundCoverMain.lean`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- The instances of the definition `d` that occur in the frames of the entries of an answer: the
instance of the frame of the place of an entry, when it is an instance of `d`. These are the `I d`
of `entries_le_bound`. -/
noncomputable def answerInstances (es : List Entry) (d : Nat) : Finset Instance :=
  ((es.map fun e => e.place.frame.instance).filter fun i => i.definition = d).toFinset

theorem mem_answerInstances {es : List Entry} {d : Nat} {i : Instance} :
    i ∈ answerInstances es d ↔ i.definition = d ∧ ∃ e ∈ es, e.place.frame.instance = i := by
  unfold answerInstances
  simp only [List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, h⟩
    exact ⟨h, e, he, rfl⟩
  · rintro ⟨h, e, he, rfl⟩
    exact ⟨⟨e, he, rfl⟩, h⟩

end BoundProof

end Lemma.Ir
