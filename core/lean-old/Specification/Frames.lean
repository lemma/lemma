import Specification.Core

/-! How the frames of an evaluation are made (`CORE.md` 7.1): each in one way, and once. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request

/-- The scope of a frame. -/
def scopeAt (p : Program) (frame : Frame) : Option Scope := p.scopes.val[frame.scope.val]?

/-- The owners of the parts of an accepted request (7.2): its values have the shapes of their parameters,
or are invalid. -/
structure OwnersOk (p : Program) (rows : Nat) (request : Request) (owners : List evaluation.intake.Owner) :
    Prop where
  length : owners.length = request.parts.val.length
  root : owners[0]? = some ⟨none, none⟩
  instance' : owners[1]? = some ⟨some p.root, none⟩
  fits : ∀ (n : Nat) part owner, request.parts.val[n]? = some part → owners[n]? = some owner →
    PartFits p owner part
  shaped : ∀ (n : Nat) part owner d definition (x : Nat) parameter g,
    request.parts.val[n]? = some part → owners[n]? = some owner → owner.definition = some d →
    p.definitions.val[d.val]? = some definition → definition.parameters.val[x]? = some parameter →
    part.values.val[x]? = some (some g) → (∃ n, g = .Invalid n) ∨ Shape p g parameter.declared
  ref : ∀ (r : Ref) (c : Usize) owner, refOf request r = some c → owners[r.part]? = some owner →
    r.part < c.val ∧ 2 ≤ c.val ∧ ∃ other, owners[c.val]? = some other ∧ OwnerFits p owner r other
  once : ∀ r r' c, refOf request r = some c → refOf request r' = some c → r = r'
  rows : ((owners.drop 2).filter (·.application = none)).length + elementsIn request ≤ rows

/-- How the frames of an instance are made, where they are among the frames. -/
def IsMade (p : Program) (request : Request) (frames : List Frame) (i : Nat) (d : Usize)
    (origin : Origin) (part : Option Usize) : Prop :=
  match origin with
  | .Root => p.root = d ∧ part = some 1#usize
  | .Application place => ∃ node application caller, p.terms.val[place.term.val]? = some node ∧
      node.term = .Apply application ∧ application.definition = d ∧
      frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧ caller.scope = node.scope ∧
      ∀ m, part = some m → ∃ n, caller.part = some n ∧
        childOf request n.val application.name.val = some m
  | .Row place j => ∃ caller d' definition x parameter n m,
      frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧
      scopeAt p caller = some (.Definition d') ∧ p.definitions.val[d'.val]? = some definition ∧
      definition.parameters.val[x]? = some parameter ∧ place.term = parameter.given ∧
      rowDefinition parameter.declared = some d ∧ caller.part = some n ∧ part = some m ∧
      (rowsIn request n.val x)[j.val]? = some m
  | _ => False

/-- How a frame is made, by its scope. -/
def Made (p : Program) (request : Request) (frames : List Frame) (i : Nat) (frame : Frame) :
    Prop :=
  match scopeAt p frame with
  | none => False
  | some .Root => frame.origin = .Root ∧ frame.part = some 0#usize
  | some (.Definition d) => IsMade p request frames i d frame.origin frame.part
  | some (.Provider d) => IsMade p request frames i d frame.origin frame.part ∧
      ∃ (j : Nat) (frame' : Frame), frames[j]? = some frame' ∧
        scopeAt p frame' = some (.Definition d) ∧ frame'.origin = frame.origin
  | some (.Predicate d x) => ∃ place caller definition parameter,
      frame.origin = .Predicate place ∧ frames[place.frame.val]? = some caller ∧
      place.frame.val < i ∧ scopeAt p caller = some (.Definition d) ∧
      p.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term ∧
      frame.part = caller.part
  | some (.Body e _) => ∃ place j caller node each list,
      frame.origin = .Element place j ∧ place.term = e ∧
      frames[place.frame.val]? = some caller ∧ place.frame.val < i ∧
      p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ caller.scope = node.scope ∧
      p.terms.val[each.list.val]? = some list ∧ j.val < lengthOf list.ty

/-- How the frames of an evaluation are made: each in one way, and once. -/
structure FrameTree (p : Program) (request : Request) (frames : List Frame) : Prop where
  made : ∀ (i : Nat) frame, frames[i]? = some frame → Made p request frames i frame
  once : ∀ (i j : Nat) frame frame', frames[i]? = some frame → frames[j]? = some frame' →
    frame.scope = frame'.scope → frame.origin = frame'.origin → i = j
  own : ∀ (i : Nat) frame d, frames[i]? = some frame → scopeAt p frame = some (.Definition d) →
    ∃ definition, p.definitions.val[d.val]? = some definition ∧ frame.scope = definition.scope

/-- The place that a frame is made for. -/
def originPlace : Origin → Option Place
  | .Root => none
  | .Application pl => some pl
  | .Predicate pl => some pl
  | .Row pl _ => some pl
  | .Element pl _ => some pl

/-- A frame is one of the root, of an instance, of predicates or of an element. -/
inductive Formed (p : Program) (frames : List Frame) : Usize → Prop
  | root : Formed p frames 0#usize
  | providers {k i d origin outer part} : IsInstance p frames i d origin outer part →
      i.val = k.val + 1 → Formed p frames k
  | instance' {i d origin outer part} : IsInstance p frames i d origin outer part →
      Formed p frames i
  | predicate {k place scope v} : IsPredicate frames k place scope v → Formed p frames k
  | element {k place j scope e} : IsElement frames k place j scope e → Formed p frames k

end Lemma.Specification
