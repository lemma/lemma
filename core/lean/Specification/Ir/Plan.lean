module
public import Specification.Ir.Lengths

/-! What the plan makes of a program and its annotations: the application with a name in a
definition, the instances that a request can reach, and the evidence of the ranking and the sites
(`CORE.md` 7.2: "Instance sites. Which keys a request may give is static: the plan computes the
sites from the program, and the ranks of members and units are the ranking of the plan, so no
evidence about them comes with a request."). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The application with the name `n` in the definition `d` is `e`, in the expression of the member
`l` (none for the size of a unit): the application with that name that no list operator's body and no
constraint of a `given` holds (7.2). -/
def Program.ApplicationAt (P : Program) (A : Annotations) (d n : Nat) (l : Option Nat) (e : Expr) :
    Prop :=
  ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = l ∧
    ∃ o ∈ Expr.occ 0 r.2.2 r.2.1, o.2.2.1 = false ∧ o.1 = e ∧ ∃ f args, e = .apply f n args

/-- The application with a name in a definition, if there is one. A planned program has at most one
(`Scoped`: the names of the applications of a definition are distinct), so this is that one. -/
noncomputable def Program.application (P : Program) (A : Annotations) (d n : Nat) :
    Option (Option Nat × Expr) :=
  if h : ∃ x : Option Nat × Expr, P.ApplicationAt A d n x.1 x.2 then some (Classical.choose h)
  else none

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

/-- The evidence of a plan (6.2, 7.2): the rank of the `given` of a member is that of its annotation,
the rank of a unit is that of the annotations, the application of a name in a definition is that of
the program, and the definition of the instance at a path is that of the site of the path, if the
path is a site (`Site` depends on the evidence only through its applications, and a path has at most
one site: `Site.unique`). -/
noncomputable def Evidence.ofPlan (P : Program) (A : Annotations) : Evidence where
  member d l := (A.member d l).rank
  unit := A.unitRank
  site k := if h : ∃ d, Site P (Evidence.beforeSites P A) k d then some (Classical.choose h) else none
  application := P.application A

/-- The evidence of the plan of a context: it follows from the program and the annotations. -/
noncomputable def Ctx.evidence (c : Ctx) : Evidence := Evidence.ofPlan c.prog c.ann

end Lemma.Ir
