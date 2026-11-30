module
public import Specification.Ir.Static

/-! What `plan` reports of a program that is rejected (`CORE.md` 6.6): for the program as a whole,
every measure, every definition and every expression of a definition (the expression of a member,
the size of a unit), the first kind of premise that does not hold there. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- Why a program is rejected: a kind of premise (6.6). -/
inductive Rejection where
  | scope
  | ranking
  | typing
  | lengths
  | size
  | steps
deriving DecidableEq

/-- The kinds in the order of 6.6. -/
def Rejection.order : List Rejection := [.scope, .ranking, .typing, .lengths, .size, .steps]

/-- Where a premise is checked: the program as a whole, a measure, a definition, the expression of
a member of a definition, or the size of a unit of a table of a definition. -/
inductive Spot where
  | program
  | measure (m : Nat)
  | definition (d : Nat)
  | member (d label : Nat)
  | size (d measure unit : Nat)
deriving DecidableEq

/-- The names of an expression resolve, and the applications in it are of definitions of the program,
and closed in the body of a list operator (6.1, 6.2). -/
def Program.ScopeOk (P : Program) (d : Nat) (e : Expr) (a : Ann) : Prop :=
  Ann.Fits a e ∧ P.Resolves ⟨d, []⟩ e ∧ ∀ o ∈ Expr.occ 0 a e, ∀ f n args, o.1 = .apply f n args →
    f < P.definitions.length ∧ (o.2.2.1 = true → P.Closed f args)

/-- The premises of one kind hold at a spot, for a program, its evidence and its limits (6.6). A spot
that is not in the program has none to fail. -/
def Spot.Holds (P : Program) (A : Annotations) (L : Limits) : Rejection → Spot → Prop
  | .scope, .definition d => ∀ D, P.definitions[d]? = some D → (D.names A d).Nodup
  | .typing, .definition d => ∀ D, P.definitions[d]? = some D → P.ShapeOk D
  | .typing, .measure i => P.MeasureOk i
  | .typing, .program => P.root < P.definitions.length
  | .scope, .program => P.Acyclic A
  | .size, .program => ¬ TooLarge P A
  | .steps, .program => P.bound A L.rows ≤ L.steps ∧ P.bound A L.rows ≤ longest
  | .scope, .member d l =>
    ∀ D m, P.definitions[d]? = some D → D.member l = some m → P.ScopeOk d m.expr (A.member d l)
  | .ranking, .member d l =>
    ∀ D m, P.definitions[d]? = some D → D.member l = some m →
      Ranked P A ⟨d, []⟩ [] m.expr (A.member d l)
  | .typing, .member d l =>
    ∀ D m, P.definitions[d]? = some D → D.member l = some m → P.MemberOk A d m
  | .lengths, .member d l =>
    ∀ D m, P.definitions[d]? = some D → D.member l = some m →
      Long P A L.rows d (P.framesOf A L.rows d) false [] m.expr (A.member d l) ∧
        P.TotalOk A L.rows d m
  | .scope, .size d m u =>
    ∀ D t r, P.definitions[d]? = some D → t ∈ D.tables → t.measure = m → r ∈ t.rows → r.name = u →
      P.ScopeOk d r.size (A.size d m u)
  | .ranking, .size d m u =>
    ∀ D t r, P.definitions[d]? = some D → t ∈ D.tables → t.measure = m → r ∈ t.rows → r.name = u →
      Ranked P A ⟨d, []⟩ [] r.size (A.size d m u) ∧ (A.size d m u).rank < A.unitRank d m u
  | .typing, .size d m u =>
    ∀ D t r, P.definitions[d]? = some D → t ∈ D.tables → t.measure = m → r ∈ t.rows → r.name = u →
      P.SizeOk A d t r
  | .lengths, .size d m u =>
    ∀ D t r, P.definitions[d]? = some D → t ∈ D.tables → t.measure = m → r ∈ t.rows → r.name = u →
      Long P A L.rows d (P.framesOf A L.rows d) false [] r.size (A.size d m u)
  | _, _ => True

/-- The first kind of premise that does not hold at a spot, in the order of 6.6. -/
noncomputable def Spot.first (P : Program) (A : Annotations) (L : Limits) (s : Spot) :
    Option Rejection :=
  Rejection.order.find? fun k => decide (¬ Spot.Holds P A L k s)

/-- A rejection: a spot and the first kind of premise that does not hold there. -/
abbrev Report := Spot × Rejection

/-- The reports of a program that is not planned: every spot with the first kind of premise that
fails there (6.6). -/
def Reports (P : Program) (A : Annotations) (L : Limits) : Set Report :=
  {r | r.1.first P A L = some r.2}

/-- Planning and its reports agree: a program is planned exactly when no spot has a report. -/
def ReportsComplete : Prop :=
  ∀ P A L, Planned P A L ↔ Reports P A L = ∅

end Lemma.Ir
