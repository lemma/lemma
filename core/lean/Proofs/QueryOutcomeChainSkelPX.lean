module

public import Proofs.QueryOutcomeChainSkel
public import Proofs.QueryOutcomeChainF2SelfCex

/-! Part OE of goal 5, run 25: the chain of run 24a's counterexample to (F2) (`PX`,
`QueryOutcomeChainF2SelfCex`) is told apart by skeleton slots, so it satisfies `ChainSkel`'s
condition and `ChainSibling`'s, where it fails (F2). -/

@[expose] public section

namespace Lemma.Ir

namespace OutcomeChain

namespace F2SelfCex

/-- The places of the chain `chainX` of `PX` have distinct skeleton slots (their expressions differ),
so the chain satisfies the condition of `ChainSkel`, and so that of `ChainSibling`. -/
theorem chainX_sslot (x₁ x₂ : Thunk) :
    ∀ ρ ∈ [(⟨ΨX x₁ x₂, .binder 0⟩ : Place), ⟨(K x₁ 1).frame 2, .name 3⟩],
    ∀ σ ∈ [(⟨ΨX x₁ x₂, .binder 0⟩ : Place), ⟨(K x₁ 1).frame 2, .name 3⟩],
      sslot ρ = sslot σ → ρ = σ := by
  intro ρ hρ σ hσ he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ hσ
  rcases hρ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp_all [sslot]

end F2SelfCex

end OutcomeChain

end Lemma.Ir
