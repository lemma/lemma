module
public import Proofs.QuerySimBasic

/-! The target worlds of the simulation of one world in another that may yet
supply only keys of members with no fallback (`SimNoFallback`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The requests of the target world may yet supply only keys of members with no fallback. -/
def SimNoFallback (w₂ : World) (O₂ : Key → Prop) : Prop :=
  ¬ w₂.Rows ∧ ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k

end Lemma.Ir
