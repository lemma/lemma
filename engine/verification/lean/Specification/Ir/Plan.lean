module
public import Specification.Ir.Roots

/-! What the plan makes of a program and its annotations: the application with a name in a
definition, the instances that a request can reach, and the evidence of the ranking and the sites.
Which keys a request may give is static: the plan computes the sites from the program, and the
ranks of members and units are the ranking of the plan, so no evidence about them comes with a
request. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The application with the name `n` in the definition `d` is `e`, in the expression of the member
`l` (none for the size of a unit): the application with that name that no list operator's body holds. -/
def Program.ApplicationAt (P : Program) (A : Annotations) (d n : Nat) (l : Option Nat) (e : Expr) :
    Prop :=
  ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = l ∧
    ∃ o ∈ Expr.occ r.2.2 r.2.1, o.2.1 = false ∧ o.1 = e ∧ ∃ f args, e = .apply f n args

/-- The parts of an expression outside the bodies of list operators: the list operand of a list
operator with a body, the parts of any other expression. -/
def Expr.outsideParts (e : Expr) : List Expr :=
  match e.bodyOp? with
  | some (l, _) => [l]
  | none => e.parts

/-- The expressions of an expression outside the bodies of list operators: the expression before
its parts, the parts in their order (`Expr.outsideParts`). The fuel is the size of the expression. -/
def Expr.outsideFuel : Nat → Expr → List Expr
  | 0, _ => []
  | fuel + 1, e => e :: e.outsideParts.flatMap (Expr.outsideFuel fuel)

/-- The expressions of an expression outside the bodies of list operators, in their order. -/
noncomputable def Expr.outside (e : Expr) : List Expr :=
  Expr.outsideFuel (SizeOf.sizeOf e + 1) e

/-- The applications with the name `n` in the definition `d`, each with the member whose expression
it is in (none for the size of a unit), in the order of the search of the plan: the roots of the
definition in their order (`Definition.rootsOf`: the expressions of the members, then the sizes of
the units of the tables), and in a root the expressions outside the bodies of list operators in
their order (`Expr.outside`: an expression before its parts, the parts in their order). The search
reads the expressions only, not their evidence: for evidence of the shape of the expressions these
are the applications of `Program.ApplicationAt`. -/
noncomputable def Program.applicationsAt (P : Program) (A : Annotations) (d n : Nat) :
    List (Option Nat × Expr) :=
  match P.definitions[d]? with
  | none => []
  | some D => (D.rootsOf A d).flatMap fun r => r.2.1.outside.filterMap fun x =>
      match x with
      | .apply f n' args => if n' = n then some (r.1, .apply f n' args) else none
      | _ => none

/-- The application with a name in a definition, if there is one: the first one in the order of
the search (`Program.applicationsAt`), which is the one the Rust takes (`Ctx::application`, the
first that the search of `application_table` meets). A planned program has at most one (`Scoped`:
the names of the applications of a definition are distinct), so this is that one. -/
noncomputable def Program.application (P : Program) (A : Annotations) (d n : Nat) :
    Option (Option Nat × Expr) :=
  (P.applicationsAt A d n).head?

/-- The instances that a request can reach: the root, an application at a site, and a row of a list
that a member of an instance at a site holds. -/
inductive Site (P : Program) (ev : Evidence) : Key → Nat → Prop where
  | root : Site P ev [] P.root
  | app {p : Key} {d n f : Nat} {args : List (Nat × Expr)} (h : Site P ev p d)
      (ha : ∃ l, ev.application d n = some (l, .apply f n args)) :
      Site P ev (p ++ [.application n]) f
  | row {p : Key} {d l f j : Nat} {D : Definition} {m : MemberDecl} (h : Site P ev p d)
      (hD : P.definitions[d]? = some D) (hm : D.member l = some m) (hg : m.expr.IsGiven)
      (ht : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) (hj : 1 ≤ j) :
      Site P ev (p ++ [.label l, .position j]) f

/-- The evidence of a plan but for the sites: the ranks of the annotations and the applications of
the program. -/
noncomputable def Evidence.beforeSites (P : Program) (A : Annotations) : Evidence where
  member d l := (A.member d l).rank
  unit := A.unitRank
  site _ := none
  application := P.application A
  rowArguments := P.rowArguments

/-- The evidence of a plan: the rank of the `given` of a member is that of its annotation,
the rank of a unit is that of the annotations, the application of a name in a definition is that of
the program, and the definition of the instance at a path is that of the site of the path, if the
path is a site (`Site` depends on the evidence only through its applications, and a path has at most
one site: `Site.unique`). -/
noncomputable def Evidence.ofPlan (P : Program) (A : Annotations) : Evidence where
  member d l := (A.member d l).rank
  unit := A.unitRank
  site k := if h : ∃ d, Site P (Evidence.beforeSites P A) k d then some (Classical.choose h) else none
  application := P.application A
  rowArguments := P.rowArguments

/-- The evidence of the plan of a context: it follows from the program and the annotations. -/
noncomputable def Ctx.evidence (c : Ctx) : Evidence := Evidence.ofPlan c.prog c.ann

end Lemma.Ir
