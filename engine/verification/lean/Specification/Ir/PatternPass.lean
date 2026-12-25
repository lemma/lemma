module
public import Specification.Ir.PatternWitness

@[expose] public section

namespace Lemma.Ir.PatternWitness

/-- Per-place results from the source graph and accepting analysis.
Only the last two fields depend on the condition being restricted. -/
structure Facts where
  sources : Place → List Key
  can : Place → Bool
  blocked : Place → Bool → Place → Bool
  aligned : Place → Place → Bool

def Facts.Correct (facts : Facts) (c : Ctx) (A : Annotations)
    (es : List Entry) (guards : List Place) : Prop :=
  ∀ π, HasEntry es π →
    (∀ k, SourceDemand c A π k ↔ ∃ p ∈ facts.sources π, Key.Matches p k) ∧
    (facts.can π = true ↔ CanValue (c.accepting A).ctx A π) ∧
    ∀ g ∈ guards,
      (∀ b, facts.blocked g b π = true ↔ SplitRequired (c.accepting A).ctx A g (.decision b) π []) ∧
      (facts.aligned g π = true ↔ ConditionAt c.prog g π)

def Facts.support (facts : Facts) (es : List Entry) : List Key :=
  es.flatMap fun e => facts.sources e.place

/-- Treat zero as a wildcard only in the pattern. Actual row and
application positions must be positive. -/
def matchesKey : Key → Key → Bool
  | [], [] => true
  | .position 0 :: ps, .position j :: ks => decide (1 ≤ j) && matchesKey ps ks
  | .position 0 :: _, _ => false
  | p :: ps, k :: ks => p == k && matchesKey ps ks
  | _, _ => false

def Facts.has (facts : Facts) (π : Place) (k : Key) : Bool :=
  (facts.sources π).any fun p => matchesKey p k

def Facts.hits (facts : Facts) (p : Key) (π : Place) : Bool :=
  (facts.sources π).any fun q => (overlap p q).isSome

def Facts.viable (facts : Facts) (π : Place) (has : Place → Bool) : Bool :=
  has π && facts.can π &&
    match π.expr with
    | .choose d [(test,body)] _ =>
      has ⟨π.frame,test⟩ ||
      (has ⟨π.frame,body⟩ && facts.can ⟨π.frame,body⟩) ||
      (has ⟨π.frame,d⟩ && facts.can ⟨π.frame,d⟩)
    | _ => true

variable [DecidableEq Place]

/-- One exclusion step reads only the previous set of marked places. -/
def Facts.step (facts : Facts) (P : Program) (g : Place) (b : Bool)
    (has : Place → Bool) (marks : List Place) (π : Place) : Bool :=
  !has π || facts.blocked g b π ||
    match π.expr with
    | .prim _ args => args.all fun p => decide ((⟨π.frame,p⟩ : Place) ∈ marks)
    | .name l =>
      match P.definitions[π.frame.instance.definition]?.bind (·.member l) with
      | none => false
      | some m => decide ((⟨π.frame.instance.frame l,m.expr⟩ : Place) ∈ marks)
    | .choose d [(test,body)] _ =>
      let guard : Place := ⟨π.frame,test⟩
      !has guard &&
      ((facts.aligned g guard && !b) || decide ((⟨π.frame,body⟩ : Place) ∈ marks)) &&
      ((facts.aligned g guard && b) || decide ((⟨π.frame,d⟩ : Place) ∈ marks))
    | _ => false

def Facts.advance (facts : Facts) (P : Program) (places : List Place)
    (g : Place) (b : Bool) (has : Place → Bool) (marks : List Place) : List Place :=
  places.filter fun π => decide (π ∈ marks) || facts.step P g b has marks π

def Facts.rounds (facts : Facts) (P : Program) (places : List Place)
    (g : Place) (b : Bool) (has : Place → Bool) : Nat → List Place
  | 0 => []
  | n + 1 => facts.advance P places g b has (facts.rounds P places g b has n)

def Facts.point (facts : Facts) (P : Program) (places : List Place)
    (π g : Place) (b : Bool) (k : Key) : Bool :=
  facts.viable π (fun ρ => facts.has ρ k) && decide (π ∉ facts.rounds P places g b (fun ρ => facts.has ρ k) places.length)

/-- Evaluate a whole path without enumerating positions for wildcard rows. -/
def Facts.retain (facts : Facts) (P : Program) (places guards : List Place)
    (π : Place) (p : Key) : Bool :=
  facts.viable π (facts.hits p) && (π :: guards).all fun g =>
    decide (π ∉ facts.rounds P places g false (facts.hits p) places.length) ||
    decide (π ∉ facts.rounds P places g true (facts.hits p) places.length)

end Lemma.Ir.PatternWitness
