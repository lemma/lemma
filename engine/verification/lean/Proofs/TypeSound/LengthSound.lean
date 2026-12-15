module
public import Proofs.TypeSound.Main5

/-! The length holds for every well-typed frame, reachable or not (theorem 1). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Length soundness: the soundness of the entries of an answer needs no reachability, only the
well-typed frame. -/
theorem lengthSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    LengthSoundness c A L es := by
  intro hS hA e he d Γ a ns hocc hF T ht
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  exact hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a ns T hF hocc ht

end Lemma.Ir
