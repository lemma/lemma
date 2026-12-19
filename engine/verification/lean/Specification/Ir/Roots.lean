module
public import Specification.Ir.Evidence

/-! The root expressions of a definition with their evidence, the occurrences in them and the
applications of a program. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A type of a list or a keyed table. -/
def Ty.IsSeq : Ty → Prop
  | .list _ => True
  | .keyed .. => True
  | _ => False

/-- What a request can supply: a type with no instance type, or a list of instances of one
definition. -/
def Ty.Suppliable : Ty → Prop
  | .elem e => e.NoInstance
  | .list e => e.NoInstance ∨ (∃ d, e = .inst {d}) ∨ ∃ d, e = .row d
  | .keyed .. => False

/-! ## The roots of a definition

The expressions that a definition has: the expression of each member, and the size of each unit of
each table. The evidence of each is a tree of its own. -/

/-- A root expression of a definition with its evidence, and the member it is the expression of
(none for the size of a unit). -/
def Definition.rootsOf (A : Annotations) (d : Nat) (D : Definition) :
    List (Option Nat × Expr × Ann) :=
  D.members.map (fun m => (some m.label, m.expr, A.member d m.label)) ++
    D.tables.flatMap fun t => t.rows.map fun r => (none, r.size, A.size d t.measure r.name)

/-- A root expression of a definition with its evidence. -/
def Definition.roots (A : Annotations) (d : Nat) (D : Definition) : List (Expr × Ann) :=
  (D.rootsOf A d).map fun r => r.2

/-- Every occurrence in a definition. -/
noncomputable def Definition.occs (A : Annotations) (d : Nat) (D : Definition) :
    List (Expr × Bool × Ann) :=
  (D.roots A d).flatMap fun r => Expr.occ r.2 r.1

/-- The names of the applications in a definition, one for each occurrence. -/
noncomputable def Definition.names (A : Annotations) (d : Nat) (D : Definition) : List Nat :=
  (D.occs A d).filterMap fun o =>
    match o.1 with
    | .apply _ n _ => some n
    | _ => none

/-- An application that binds every member with a `given` of its definition. -/
def Program.Closed (P : Program) (f : Nat) (args : List (Nat × Expr)) : Prop :=
  ∀ D, P.definitions[f]? = some D → ∀ m ∈ D.members, m.expr.IsGiven → m.label ∈ args.map Prod.fst

/-- The applications in the expressions of a program: the definition they occur in, the definition
applied, the arguments, whether the occurrence is in the body of a list operator, and its evidence. -/
noncomputable def Program.applications (P : Program) (A : Annotations) :
    List (Nat × Nat × List (Nat × Expr) × Bool × Ann) :=
  (P.definitions.zipIdx).flatMap fun p =>
    (p.1.occs A p.2).filterMap fun o =>
      match o.1 with
      | .apply f _ args => some (p.2, f, args, o.2.1, o.2.2)
      | _ => none

end Lemma.Ir
