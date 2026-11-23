import LemmaVerified.Basic
import LemmaVerified.Rules

/-! The number of places of the frames that an evaluation makes (`CORE.md` 6.6). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs Rules

/-- The scope of a frame. -/
def scopeAt (p : Program) (frame : Frame) : Option Scope := p.scopes.val[frame.scope.val]?

/-- How the frames of an evaluation are made: each in one way, and once. -/
structure FrameTree (p : Program) (frames : List Frame) : Prop where
  /-- A frame has a scope of the program. -/
  scope : ∀ frame ∈ frames, scopeAt p frame ≠ none
  /-- The first frame is the only one of the root binding terms. -/
  root : ∀ (i : Nat) frame, frames[i]? = some frame → scopeAt p frame = some .Root → i = 0
  /-- An instance frame is of the root instance, or of an application at a place. -/
  instance' : ∀ (i : Nat) frame d, frames[i]? = some frame →
    scopeAt p frame = some (.Definition d) →
    (frame.origin = .Root ∧ i = 2 ∧ p.root = d) ∨
    ∃ place node application caller, frame.origin = .Application place ∧
      p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
      application.definition = d ∧ frames[place.frame.val]? = some caller ∧
      caller.scope = node.scope
  /-- An application at a place makes one instance. -/
  once : ∀ (i j : Nat) frame frame' d d' place, frames[i]? = some frame →
    frames[j]? = some frame' → scopeAt p frame = some (.Definition d) →
    scopeAt p frame' = some (.Definition d') → frame.origin = .Application place →
    frame'.origin = .Application place → i = j
  /-- The frame for the providers of an instance is made before the instance frame. -/
  provider : ∀ (i : Nat) frame d, frames[i]? = some frame →
    scopeAt p frame = some (.Provider d) →
    ∃ frame', frames[i + 1]? = some frame' ∧ scopeAt p frame' = some (.Definition d)
  /-- The frame for the predicates of a parameter is of its place in an instance frame. -/
  predicate : ∀ (i : Nat) frame d x, frames[i]? = some frame →
    scopeAt p frame = some (.Predicate d x) →
    ∃ place frame' definition parameter, frame.origin = .Predicate place ∧
      frames[place.frame.val]? = some frame' ∧ scopeAt p frame' = some (.Definition d) ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term
  /-- The place of a parameter makes one such frame. -/
  predicateOnce : ∀ (i j : Nat) frame frame' place, frames[i]? = some frame →
    frames[j]? = some frame' → frame.origin = .Predicate place →
    frame'.origin = .Predicate place → i = j

/-- The frames of an evaluation have no more places than the bound. -/
theorem places_bound {p : Program} (hs : Sized p) (hp : ∀ site, failing p site = none)
    {frames : List Frame} (h : FrameTree p frames) {n : Nat} (hn : IsBound p n) :
    (frames.map fun frame => sizeOf p frame.scope.val).sum ≤ n := by
  sorry

end Lemma.Proofs
