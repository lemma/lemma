module
public import Proofs.Query.ConditionDecision

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir

/-- Exactness of the public mandatory answer at a single place. The
ordered Rust path identifiers and the decoded public membership test
denote the same globally necessary keys, including the universal case. -/
structure ExactRequired (c : Ctx) (π : Place) : Prop where
  required : Required c c.ann π = SemanticRequired c c.ann π
  rust : ∀ h out, RequiredGood c π h out ↔ KeyAnswer (SemanticRequired c c.ann π) h out
  call : ∀ {F : Functions} {W : Works} {es : List Entry} {reply : RequiredKeys},
    Answering F W → c.δ = F.precision → c.Representable →
    F.total c c.ann = .returned es → F.required c c.ann π = .returned reply →
    ∀ k, reply.test k = true ↔ SemanticRequired c c.ann π k

theorem ExactRequired.of_root {c : Ctx} {π : Place} (setup : Setup c c.ann)
    (root : c.RootPlace π) (exactKeys : ∀ k, Required c c.ann π k ↔ SemanticRequired c c.ann π k) :
    ExactRequired c π := by
  have required := funext fun k => propext (exactKeys k)
  refine ⟨required,?_,?_⟩
  · intro h out
    rw [RequiredGood,required]
  · intro F W es reply a precision fits total req k
    obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c c.ann precision fits setup).2.2.1
    have entry := (contract.sound es total).2.1 π (.root root)
    exact (a.required_test precision fits setup total entry req k).trans (exactKeys k)

end Lemma.Link.QueryContract
