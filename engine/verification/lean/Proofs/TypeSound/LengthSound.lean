module
public import Proofs.TypeSound.Main5

/-! Soundness holds for every well-typed frame, reachable or not (theorem 1). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Frame soundness: the soundness of the entries of an answer needs no reachability, only the
well-typed frame. -/
theorem frameSoundness (c : Ctx) (A : Annotations) (es : List Entry) :
    FrameSoundness c A es := by
  intro hS hA e he d Γ a hocc hF T ht
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS.structural hA es.length
    rwa [List.take_length] at this
  exact hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a T hF hocc ht

end Lemma.Ir
