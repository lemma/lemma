module
public import Specification.Ir.Ranking
public import Specification.Ir.Lengths

/-! The static semantics of a program (`CORE.md` 5.1, 6.1 to 6.6): scope, well-formedness,
acceptance, the limits, the bound and the plan. It evaluates no expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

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

/-- Every occurrence in a definition with the number of frames `F` of its scope. -/
noncomputable def Definition.occs (A : Annotations) (d : Nat) (D : Definition) (F : Nat) :
    List (Expr × Nat × Bool × Ann) :=
  (D.roots A d).flatMap fun r => Expr.occ F r.2 r.1

/-- The names of the applications in a definition, one for each occurrence. -/
noncomputable def Definition.names (A : Annotations) (d : Nat) (D : Definition) : List Nat :=
  (D.occs A d 0).filterMap fun o =>
    match o.1 with
    | .apply _ n _ => some n
    | _ => none

/-- An application that binds every member with a `given` of its definition (6.1). -/
def Program.Closed (P : Program) (f : Nat) (args : List (Nat × Expr)) : Prop :=
  ∀ D, P.definitions[f]? = some D → ∀ m ∈ D.members, m.expr.IsGiven → m.label ∈ args.map Prod.fst

/-- The applications in the expressions of a program: the definition they occur in, the definition
applied, the arguments, whether the occurrence is in the body of a list operator, and its evidence. -/
noncomputable def Program.applications (P : Program) (A : Annotations) :
    List (Nat × Nat × List (Nat × Expr) × Bool × Ann) :=
  (P.definitions.zipIdx).flatMap fun p =>
    (p.1.occs A p.2 0).filterMap fun o =>
      match o.1 with
      | .apply f _ args => some (p.2, f, args, o.2.2.1, o.2.2.2)
      | _ => none

/-! ## Scope (6.1, 5.1)

Every name is a member, a binder, a unit and so on: the typing (6.3) holds only where it resolves.
What is left: an application is of a definition listed before the one it occurs in; the names of the
applications in a definition are distinct; and an application in the body of a list operator is
closed. -/

def Scoped (P : Program) (A : Annotations) : Prop :=
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup) ∧
  (∀ a ∈ P.applications A, a.2.1 < a.1) ∧
  (∀ a ∈ P.applications A, a.2.2.2.1 = true → P.Closed a.2.1 a.2.2.1)

/-! ## Well-formedness (6.4) -/

/-- The type of the size of a unit of a measure: a number for a measure of a dimension of its own,
and for a derived measure an amount of its dimension (3.3, 6.4). -/
noncomputable def Program.sizeTy (P : Program) (m : Nat) : Ty :=
  match P.measures[m]? with
  | some (.derived _) => .elem (.measure (.dimension (P.dim m)))
  | _ => .elem .number

/-- The constant size of a unit in the table of a measure of a definition: the size, when it is a
number literal. -/
def Definition.constSize (D : Definition) (m u : Nat) : Option ℚ :=
  (D.size m u).bind Expr.lit?

/-- The definitions that hold a table of a measure. -/
def Program.holders (P : Program) (m : Nat) : Set Nat :=
  {d | ∃ D, P.definitions[d]? = some D ∧ ∃ t ∈ D.tables, t.measure = m}

/-- Two definitions share a unit of one name and one constant size in their tables of a measure. -/
def Program.Shares (P : Program) (m : Nat) (d e : Nat) : Prop :=
  ∃ (D E : Definition) (u : Nat) (q : ℚ), P.definitions[d]? = some D ∧ P.definitions[e]? = some E ∧
    D.constSize m u = some q ∧ E.constSize m u = some q

/-- The tables of a measure of a dimension of its own are linked by units of one name and one
constant size, and the measure has a unit of constant size (3.3). -/
def Program.Linked (P : Program) (m : Nat) : Prop :=
  (∀ d ∈ P.holders m, ∀ e ∈ P.holders m,
    Relation.ReflTransGen (fun a b => a ∈ P.holders m ∧ b ∈ P.holders m ∧ P.Shares m a b) d e) ∧
  ((P.holders m).Nonempty → ∃ (d : Nat) (D : Definition) (u : Nat) (q : ℚ), P.definitions[d]? = some D ∧ D.constSize m u = some q)

/-- A member with a `given` is a list of instances of a definition: a request gives its rows (7.2). -/
def Program.RequestRows (P : Program) (d : Nat) : Prop :=
  ∃ (d' : Nat) (D : Definition) (m : MemberDecl), P.definitions[d']? = some D ∧ m ∈ D.members ∧ m.expr.IsGiven ∧
    (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d))

/-- A request makes an instance of a definition (7.2): it is the root, or a member open to the
request is a list of its instances. -/
def Program.RequestMakes (P : Program) (d : Nat) : Prop :=
  d = P.root ∨ P.RequestRows d

/-- A member of the definition `d` is well formed (6.4 1, 5, 6, 7). -/
def Program.MemberOk (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) : Prop :=
  -- 1. the declared type is well formed, and the expression has it
  m.ty.WF P d ∧ (∀ r, m.ty ≠ .elem (.row r)) ∧
  (∀ r, m.ty = .list (.row r) → r = d ∧ m.expr.IsGiven) ∧
  Typed P ⟨d, []⟩ m.expr m.ty ∧
  -- 5. a `given` is the whole expression of the member whose label it names
  (∀ x ∈ (Expr.occ 0 (A.member d m.label) m.expr), x.1.IsGiven → x.1 = m.expr) ∧
  (∀ l fb, m.expr = .given l fb → l = m.label) ∧
  -- 6. an instance with no fallback is bound by every application, and no request makes one
  (m.expr = .given m.label none → m.ty.instDefs.isSome →
    (∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst) ∧
    ¬ P.RequestMakes d) ∧
  -- 7. the member it is about is a member of the definition, and a `given` is about itself (5.1)
  (∃ D, P.definitions[d]? = some D ∧ (D.member m.about).isSome) ∧ (m.expr.IsGiven → m.about = m.label)

/-- The size of the unit `r` of the table `t` of the definition `d` is well formed (6.4 3). -/
def Program.SizeOk (P : Program) (A : Annotations) (d : Nat) (t : Table) (r : UnitRow) : Prop :=
  Typed P ⟨d, []⟩ r.size (P.sizeTy t.measure) ∧
    (∀ q, r.size = .number q → 0 < q) ∧ ¬ (Expr.occ 0 (A.size d t.measure r.name) r.size).any
      (fun x => decide x.1.IsGiven)

/-- The table `t` of a definition is of a measure of the program, with distinct unit names (6.4 3). -/
def Program.TableOk (P : Program) (t : Table) : Prop :=
  t.measure < P.measures.length ∧ (t.rows.map (·.name)).Nodup

/-- The key of a definition is well formed (6.4 4). -/
def Program.KeyOk (D : Definition) : Prop :=
  D.key.Nodup ∧ (∀ k ∈ D.key, (D.member k).isSome) ∧
  (D.key ≠ [] → ∃ ps, D.keyParts = some ps ∧ ∀ p ∈ ps.dropLast, ¬ p.IsRange)

/-- The labels and tables of a definition are distinct, its tables and key well formed. -/
def Program.ShapeOk (P : Program) (D : Definition) : Prop :=
  (D.members.map (·.label)).Nodup ∧ (D.tables.map (·.measure)).Nodup ∧
  (∀ t ∈ D.tables, P.TableOk t) ∧ Program.KeyOk D

/-- The member and the tables of one definition `d` are well formed (6.4 1, 3, 4, 5, 6). -/
def Program.DefinitionOk (P : Program) (A : Annotations) (d : Nat) (D : Definition) : Prop :=
  P.ShapeOk D ∧ (∀ m ∈ D.members, P.MemberOk A d m) ∧
  ∀ t ∈ D.tables, ∀ r ∈ t.rows, P.SizeOk A d t r

/-- A measure is well formed (6.4 2): a derived measure is declared from measures listed before it,
and the tables of one that has a dimension of its own are linked (3.3). -/
def Program.MeasureOk (P : Program) (i : Nat) : Prop :=
  (∀ fs, P.measures[i]? = some (.derived fs) → (∀ f ∈ fs, f.1 < i ∧ f.2 ≠ 0) ∧ P.dim i ≠ 0) ∧
  (P.measures[i]? = some .own → P.Linked i)

/-- A program is well typed (6.4). -/
def WellTyped (P : Program) (A : Annotations) : Prop :=
  P.root < P.definitions.length ∧
  (∀ i, P.MeasureOk i) ∧
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → P.DefinitionOk A d D)

/-! ## Acceptance (6.5) -/

/-- The evidence has the shape of every expression of the program. -/
def Shaped (P : Program) (A : Annotations) : Prop :=
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d, Ann.Fits r.2 r.1

/-- The evidence is a ranking (6.2): every expression is ranked in the scope of its definition, and
a unit has a higher rank than its size. -/
def RankedProgram (P : Program) (A : Annotations) : Prop :=
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
    (∀ r ∈ D.roots A d, Ranked P A ⟨d, []⟩ [] r.1 r.2) ∧
    ∀ t ∈ D.tables, ∀ r ∈ t.rows, (A.size d t.measure r.name).rank < A.unitRank d t.measure r.name

/-- The number of frames of a definition: the root has one, and so has every application of it in a
definition listed after it, for each frame of the scope of the application; and a request makes up to
`N` instances of it when a member open to the request is a list of them (6.6). -/
noncomputable def Program.frames (P : Program) (A : Annotations) (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, d =>
    (if d = P.root then 1 else 0) +
    ((P.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (P.frames A N fuel p.2) r.2 r.1).filter fun o =>
          match o.1 with
          | .apply f _ _ => f = d
          | _ => false).map (·.2.1)).flatten.sum).sum +
    (if P.RequestRows d then N else 0)

/-- The number of frames of a definition, with enough fuel. -/
noncomputable def Program.framesOf (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  P.frames A N (P.definitions.length + 1) d

/-- The totals of the lists that bind a member of a definition (6.3): the totals of the arguments of
the applications of the definition that bind it. -/
noncomputable def Program.argTotal (P : Program) (A : Annotations) (d l : Nat) : Nat :=
  (((P.applications A).filter fun a => a.2.1 = d).map fun a =>
    (((a.2.2.1.zip a.2.2.2.2.parts).filter fun p => p.1.1 = l).map (·.2.total)).sum).sum

/-- The total of a member with a `given` of a list type holds the totals of its fallback, of the
arguments that bind it, and `N` when a request can supply it (6.3). -/
def Program.TotalOk (P : Program) (A : Annotations) (N d : Nat) (m : MemberDecl) : Prop :=
  ∀ fb, m.expr = .given m.label fb → ∀ T, P.memberTy d m.label = some T → T.IsSeq →
    P.argTotal A d m.label +
      ((fb.toList.zip (A.member d m.label).parts).map (·.2.total)).sum +
      (if T.Suppliable then N else 0) ≤ (A.member d m.label).total

/-- The evidence has the lengths right (6.3), with `N` the greatest number of rows and elements of a
request: the lengths and totals of every expression, and the total of every member with a `given` of
a list type. -/
def LengthsRight (P : Program) (A : Annotations) (N : Nat) : Prop :=
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d,
    Long P A N d (P.framesOf A N d) false [] r.1 r.2) ∧
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ m ∈ D.members, P.TotalOk A N d m

/-- A program is accepted with evidence and `N` (6.5). It depends on no request. -/
structure Accepted (P : Program) (A : Annotations) (N : Nat) : Prop where
  hshaped : Shaped P A
  hscope : Scoped P A
  hranked : RankedProgram P A
  htyped : WellTyped P A
  hlengths : LengthsRight P A N

/-- The evidence of a context is that of the annotations: the rank of the `given` of a member is
that of its expression, and the rank of a unit is that of the annotations. The application of a name
in a definition is the application with that name that no list operator's body and no constraint of a
`given` holds, and there is none else (7.2). -/
def Evidence.Agrees (ev : Evidence) (P : Program) (A : Annotations) : Prop :=
  (∀ d l, ev.member d l = (A.member d l).rank) ∧ (∀ d m u, ev.unit d m u = A.unitRank d m u) ∧
  ∀ (d n : Nat) (l : Option Nat) (e : Expr), ev.application d n = some (l, e) ↔
    ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = l ∧
      ∃ o ∈ Expr.occ 0 r.2.2 r.2.1, o.2.2.1 = false ∧ o.1 = e ∧ ∃ f args, e = .apply f n args

/-! ## Limits, the bound and the plan (6.6) -/

/-- The limits that planning takes: the greatest number of steps of an evaluation, and the greatest
number of rows and of elements of other lists of a request, together. -/
structure Limits where
  steps : Nat
  rows : Nat

/-- The most steps, expressions and so on that a program may have (6.6). -/
def largest : Nat := 1048576

/-- The most a length or a bound may be (6.6). -/
def longest : Nat := 1073741823

/-- The bound (6.6): the number of places that can exist, one step each. It is the sum over the
scopes of the number of frames times the number of expressions that no list operator's body holds,
and a `given` is one of its expressions. -/
noncomputable def Program.bound (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((P.definitions.zipIdx).map fun p =>
    ((p.1.roots A p.2).map fun r =>
      ((Expr.occ (P.framesOf A N p.2) r.2 r.1).map (·.2.1)).sum).sum).sum

/-- Every part of every annotation has a length at most this. -/
inductive Ann.Within (n : Nat) : Ann → Prop where
  | node {a : Ann} (h : a.length ≤ n) (hp : ∀ p ∈ a.parts, Ann.Within n p) : Ann.Within n a

/-- A program is not too large (6.6): no more than `largest` expressions, scopes, definitions or
measures; no definition with more members, no table with more
units, no expression with more operands or branches; no length above `longest`. -/
def TooLarge (P : Program) (A : Annotations) : Prop :=
  largest < P.definitions.length ∨ largest < P.measures.length ∨
  ∃ (d : Nat) (D : Definition), P.definitions[d]? = some D ∧
    (largest < D.members.length ∨
     (∃ t ∈ D.tables, largest < t.rows.length) ∨
     largest < (D.occs A d 0).length ∨
     largest < ((D.occs A d 0).filter fun o => o.1.bodyOp?.isSome).length ∨
     (∃ o ∈ D.occs A d 0, largest < o.1.parts.length) ∨
     (∃ r ∈ D.roots A d, ¬ Ann.Within longest r.2))

/-- A plan holds for a program, its evidence and its limits: accepted, not too large, and its bound
within the step limit and `longest` (6.6). -/
structure Planned (P : Program) (A : Annotations) (L : Limits) : Prop where
  haccepted : Accepted P A L.rows
  hsmall : ¬ TooLarge P A
  hsteps : P.bound A L.rows ≤ L.steps
  hlimit : P.bound A L.rows ≤ longest

end Lemma.Ir
