module

public import Proofs.PrimitiveSound
public import Proofs.PrimitiveDefined

/-! Soundness of every primitive result: what `Op.apply` accepts is flat and typed, and
no primitive returns a range. -/

@[expose] public section

namespace Lemma.Ir

theorem primitiveSoundAll (δ : Precision) : PrimitiveSoundAll δ :=
  ⟨primitiveFlat_flat δ, primitiveTyped δ, fun op vs _ _ h => (primitiveScalar δ op vs _ h).elim⟩

end Lemma.Ir
