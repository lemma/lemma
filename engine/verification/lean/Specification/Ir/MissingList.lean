module
public import Specification.Ir.Answers
public import Specification.Ir.Hnf

/-! The list that the list check names.

A list is missing when a request can supply it and it has no fallback (`ListsNeverMissing`). The
list check names one missing list: the first in the order of its search
(`Program.firstMissingList`). The search goes through the root with nothing bound, then through the
definitions that have a site, by index; at each of them through the steps below a site
(`Program.siteSteps`: the applications in the order of the search of the plan, then the `given`
lists of rows in the order of the members), each with the labels it binds; and at each step
through the members of the definition it leads to, in their order. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A list without a fallback that a request can supply: the type is a list, the expression is a
`given` with no fallback, and a request can supply the type. -/
def MemberDecl.MissingList (m : MemberDecl) : Prop :=
  (∃ e, m.ty = .list e) ∧ (∃ l, m.expr = .given l none) ∧ m.ty.Suppliable

/-- The label `l` is of a missing list of the definition `d` that is free. -/
def MissingAt (P : Program) (d : Nat) (free : Nat → Prop) (l : Nat) : Prop :=
  ∃ D, P.definitions[d]? = some D ∧ ∃ m ∈ D.members, m.MissingList ∧ m.label = l ∧ free l

/-- A request can supply the member `l` of an instance of the definition `d`: of the root, or of an
instance one step below a site, where the step does not bind the member. -/
def Program.InputMember (P : Program) (A : Annotations) (d l : Nat) : Prop :=
  d = P.root ∨ ∃ parent, Hnf.SiteDef P A parent ∧
    ((∃ n o args, P.application A parent n = some (o, .apply d n args) ∧
      l ∉ args.map Prod.fst) ∨
    ∃ D r m, P.definitions[parent]? = some D ∧ D.member r = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) ∧
      l ∉ (P.rowArguments parent r).map Prod.fst)

/-! ## The order of the search -/

/-- A name is kept the first time it is seen. -/
def keepFirst (seen : List Nat) (n : Nat) : List Nat :=
  if n ∈ seen then seen else seen ++ [n]

/-- The names of the applications of a definition, each once, in the order of the search of the
plan (`Program.applicationsAt`): the roots of the definition in their order, and in a root the
expressions outside the bodies of list operators in their order. -/
noncomputable def Program.applicationNames (P : Program) (A : Annotations) (d : Nat) : List Nat :=
  match P.definitions[d]? with
  | none => []
  | some D => ((D.rootsOf A d).flatMap fun r => r.2.1.outside.filterMap fun x =>
      match x with
      | .apply _ n _ => some n
      | _ => none).foldl keepFirst []

/-- The definition of the rows of a list of rows. -/
noncomputable def Ty.rowsOf (T : Ty) : Option Nat :=
  if h : ∃ f, T = .list (.inst {f}) ∨ T = .list (.row f) then some h.choose else none

/-- The step to the rows of the member at the place `i` of a definition, with the definition of the
rows: for the first member with its label, when it is a `given` list of rows. -/
noncomputable def Definition.rowStep (D : Definition) (i : Nat) : Option (Segment × Nat) :=
  (D.members[i]?).bind fun m =>
    if D.members.findIdx? (fun y => decide (y.label = m.label)) = some i ∧ m.expr.IsGiven then
      m.ty.rowsOf.map fun f => (Segment.label m.label, f)
    else none

/-- The steps below a site of a definition and the definitions they lead to: its applications in
the order of the search, then its `given` lists of rows in the order of its members. -/
noncomputable def Program.siteSteps (P : Program) (A : Annotations) (d : Nat) :
    List (Segment × Nat) :=
  ((P.applicationNames A d).filterMap fun n =>
    match P.application A d n with
    | some (_, .apply f _ _) => some (Segment.application n, f)
    | _ => none) ++
  match P.definitions[d]? with
  | none => []
  | some D => (List.range D.members.length).filterMap D.rowStep

/-- The labels that a step below a site of `parent` binds at the instance it leads to. -/
noncomputable def Program.boundBy (P : Program) (A : Annotations) (parent : Nat) :
    Segment → List Nat
  | .application n =>
    match P.application A parent n with
    | some (_, .apply _ _ args) => args.map Prod.fst
    | _ => []
  | .label r => (P.rowArguments parent r).map Prod.fst
  | .position _ => []

/-- The places of the search one step below a definition, each a definition with the labels bound
there: none when the definition has no site. -/
noncomputable def Program.sitesBelow (P : Program) (A : Annotations) (parent : Nat) :
    List (Nat × List Nat) :=
  if Hnf.SiteDef P A parent then
    (P.siteSteps A parent).map fun s => (s.2, P.boundBy A parent s.1)
  else []

/-- The places of the search in its order: the root with nothing bound, then the places one step
below each definition, by the index of the definition. -/
noncomputable def Program.listSites (P : Program) (A : Annotations) : List (Nat × List Nat) :=
  (P.root, []) :: (List.range P.definitions.length).flatMap (P.sitesBelow A)

/-- The label of the first member, in the order of the members, that is a missing list and is not
bound. -/
noncomputable def Definition.firstMissing (D : Definition) (bound : List Nat) : Option Nat :=
  (D.members.find? fun m => decide (m.MissingList ∧ m.label ∉ bound)).map (·.label)

/-- The missing list of a place of the search, if it has one: the definition and the label. -/
noncomputable def Program.missingAtSite (P : Program) (s : Nat × List Nat) : Option (Nat × Nat) :=
  (P.definitions[s.1]?).bind fun D => (D.firstMissing s.2).map fun l => (s.1, l)

/-- The missing list that the list check names: that of the first place of the search that has
one. -/
noncomputable def Program.firstMissingList (P : Program) (A : Annotations) : Option (Nat × Nat) :=
  (P.listSites A).findSome? P.missingAtSite

end Lemma.Ir
