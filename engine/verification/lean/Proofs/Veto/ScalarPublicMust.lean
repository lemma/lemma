module
public import Proofs.Query.ConditionDecision

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir

/-- Exactness of the public mandatory answer at a single place. The
ordered Rust path identifiers and the decoded public membership test
denote the same globally necessary keys, including the universal case. -/
structure ExactMust (c : Ctx) (π : Place) : Prop where
  required : RequiredKey c c.ann π = SemanticMust c c.ann π
  rust : ∀ h out, MustGood c π h out ↔ KeyAnswer (SemanticMust c c.ann π) h out
  call : ∀ {F : Functions} {W : Works} {es : List Entry} {reply : MustKeys},
    Answering F W → c.δ = F.precision → c.Representable →
    F.total c c.ann = .returned es → F.must c c.ann π = .returned reply →
    ∀ k, reply.test k = true ↔ SemanticMust c c.ann π k

theorem ExactMust.of_root {c : Ctx} {π : Place} (setup : Setup c c.ann)
    (root : c.RootPlace π) (exactKeys : ∀ k, RequiredKey c c.ann π k ↔ SemanticMust c c.ann π k) :
    ExactMust c π := by
  have required := funext fun k => propext (exactKeys k)
  refine ⟨required,?_,?_⟩
  · intro h out
    rw [MustGood,required]
  · intro F W es reply a precision fits total must k
    obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c c.ann precision fits setup).2.2.1
    have entry := (contract.sound es total).2.1 π (.root root)
    exact (a.must_test precision fits setup total entry must k).trans (exactKeys k)

end Lemma.Link.QueryContract
