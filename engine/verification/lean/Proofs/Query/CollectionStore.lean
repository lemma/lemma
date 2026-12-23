module
public import Proofs.Query.RustLists2Small

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

/-- Turn the correspondence for a single store into a postcondition for
a collection loop, preserving the host state at the first refusal. -/
theorem KeyStore.append {M T : Type} {slots : plan.typing.Slot M T}
    {active : M → Prop} {denied : M → eval.storage.Stop → Prop} {bound : Nat}
    (write : KeyStore slots active denied bound) (room : bound ≤ Usize.max)
    (t : M) (v : alloc.vec.Vec T) (j : T) (live : active t) (lt : v.val.length < bound) :
    slots.store t v j ⦃ z =>
      (z.1 = .Ok () ∧ z.2.2.val = v.val ++ [j] ∧ active z.2.1) ∨
      ∃ reason, z.1 = .Err reason ∧ denied z.2.1 reason ⦄ := by
  obtain ⟨out,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v j (by omega))
  obtain ⟨s,⟨call,next⟩ | ⟨reason,rest,call,stop⟩⟩ := write t live lt push
  · rw [call,spec_ok]
    exact .inl ⟨rfl,contents,next⟩
  · rw [call,spec_ok]
    exact .inr ⟨reason,rfl,stop⟩

end Lemma.Link.QueryLists
