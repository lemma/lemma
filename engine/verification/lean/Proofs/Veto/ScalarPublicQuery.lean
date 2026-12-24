module
public import Proofs.Veto.LabelExactPartial
public import Proofs.Query.Contract
public import Specification.Ir.Answering

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.ScalarRoutes

/-- At this root the pending graph denotes exactly the keys that can
    affect a value. The known graph still denotes the supplied reads. -/
structure ExactQuery (c : Ctx) (π : Place) : Prop where
  needed : GuardedDemand c c.ann π Set.univ = SemanticNeeded c c.ann π
  rust : ∀ out, QueryGood c π out ↔
    (∀ k, SemanticNeeded c c.ann π k ↔ (decodeGraph out.1).Spells k) ∧
    (∀ k, Known c c.ann π k ↔ (decodeGraph out.2).Spells k) ∧
    GraphWf out.1 ∧ GraphWf out.2 ∧
    (out.1.ends.val = [] ↔ ∀ k, ¬ (decodeGraph out.1).Spells k)
  call : ∀ {F : Functions} {W : Works} {es : List Entry} {reply : KeyGraph × KeyGraph},
    Answering F W → c.δ = F.precision → c.Representable →
    F.total c c.ann = .returned es → F.query c c.ann π = .returned reply →
    ∀ k, (reply.1.Spells k ↔ SemanticNeeded c c.ann π k) ∧
      (reply.2.Spells k ↔ Known c c.ann π k)

theorem ExactQuery.of_root {c : Ctx} {π : Place} (setup : Setup c c.ann)
    (root : c.RootPlace π)
    (exactKeys : ∀ k, GuardedDemand c c.ann π Set.univ k ↔ SemanticNeeded c c.ann π k) :
    ExactQuery c π := by
  have needed := funext fun k => propext (exactKeys k)
  refine ⟨needed,?_,?_⟩
  · intro out
    rw [QueryGood,needed]
  · intro F W es reply a precision fits total query k
    obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c c.ann precision fits setup).2.2.1
    have entry := (contract.sound es total).2.1 π (.root root)
    obtain ⟨paths,known⟩ := (a.2.2.2.2.2 c c.ann es π precision fits setup total entry).2.1.sound reply query
    exact ⟨(paths k).symm.trans (exactKeys k),(known k).symm⟩

variable {c : Ctx} {D : Definition} {m : MemberDecl} {l owner : Nat} {x : Expr}
  {ranges : Bool → Set Value} {routes : Bool → Paths}

theorem scalar_public_query (setup : Setup c.empty c.ann)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d)) :
    ExactQuery c.empty ⟨c.rootInstance.frame owner,x⟩ :=
  ExactQuery.of_root setup target fun _ =>
    GuardedDemand.scalar_exact setup root target regions (Set.mem_univ _)

/-- The partial-request result only needs a compatible successful route
    for each remaining candidate, including under fallback overrides. -/
theorem scalar_partial_public_query {r : Set Key} (setup : Setup c c.ann)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (supported : Covered c D x routes r) :
    ExactQuery c ⟨c.rootInstance.frame owner,x⟩ :=
  ExactQuery.of_root setup target fun _ =>
    (GuardedDemand.partial_exact setup root target regions residual supported (Set.mem_univ _)).1

end Lemma.Link.QueryContract
