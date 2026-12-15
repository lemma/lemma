module
public import Proofs.BoundInstances
public import Proofs.BoundCover

/-! The instances of the answer (`Program.bound`): `card_instances_le` for the set `answerInstances`
of the instances in the frames of the entries. What it needs of the answer is that every instance in
the frame of an entry is one that the answer makes (`Made`), and that every entry is a place of the
nodes or of the sizes. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem card_answerInstances_le {c : Ctx} {A : Annotations} {N : Nat} {es : List Entry}
    (hsc : Scoped c.prog A) (hwt : WellTyped c.prog A) (hint : c.Intake N)
    (hR : ∀ e ∈ es, Made c es e.place.frame.instance)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A N (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es))
    (d : Nat)
    (hn : ∀ (p : Nat) (D : Definition), c.prog.definitions[p]? = some D → ∀ ro ∈ D.rootsOf A p,
      ∀ ν ∈ rootNodes (Memo.ofEntries es) (answerInstances es p) (c.prog.framesOf A N p) ro,
        isApplyOf d (projN ν) = true → ν.2.2.2.2.card ≤ ν.2.1) :
    (answerInstances es d).card ≤ c.prog.framesOf A N d := by
  refine card_instances_le hsc hwt hint ?_ hX d hn
  intro d' j hj
  obtain ⟨hd, e, he, rfl⟩ := mem_answerInstances.mp hj
  exact ⟨hd, hR e he⟩

end BoundProof

end Lemma.Ir
