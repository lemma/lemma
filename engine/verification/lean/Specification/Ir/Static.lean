module
public import Specification.Ir.Ranking
public import Specification.Ir.Roots

/-! The static semantics of a program: scope, well-formedness,
acceptance and the plan. It evaluates no expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Scope

The premises of the scope, checked before the ranking and the typing: every name in an
expression is a member of the definition, a binder in scope, a member label of another definition,
a definition or a measure; an application binds distinct members of its definition, each with a
`given`; an application is of a definition of the program and no definition applies itself, directly
or through others, so a program lists its definitions in any order; the names of the
applications in a definition are distinct; and an application in the body of a list operator is
closed. `self` and the list operators occur only in the scope of a definition by the shape of a
scope (`Scope.definition`). That a factor of a `unit` names a unit that its measure's table has in
every definition of the instance is premised for a factor that has a least type; the typing of `unit`
 requires it of some type of the factor in every case. A goal needs no declaration. -/

/-- The occurrences of an expression with the scope of each: the scope `Γ` of the expression
itself; a part of an expression has its scope; the body of a list operator has the scope of the
operator with a binder of the type of an element of the operand, for each `E` that is the least
element type of the operand (`Typed.LeastElem`). An operand with no least element type has no scope
for its body: what is premised of the occurrences in that body holds vacuously. -/
inductive Program.InScope (P : Program) : Scope → Expr → Scope → Expr → Prop where
  | refl {Γ : Scope} {e : Expr} : Program.InScope P Γ e Γ e
  | part {Γ Γ' : Scope} {e u p : Expr} (h : Program.InScope P Γ e Γ' u) (hn : u.bodyOp? = none)
      (hp : p ∈ u.parts) : Program.InScope P Γ e Γ' p
  | operand {Γ Γ' : Scope} {e u l b : Expr} (h : Program.InScope P Γ e Γ' u)
      (hb : u.bodyOp? = some (l, b)) : Program.InScope P Γ e Γ' l
  | body {Γ Γ' : Scope} {e u l b : Expr} {E : Elem} (h : Program.InScope P Γ e Γ' u)
      (hb : u.bodyOp? = some (l, b)) (hl : Typed.LeastElem P Γ' l E) :
      Program.InScope P Γ e (Γ'.push (.elem E)) b

/-- The names of one expression resolve in the scope `Γ`: a member of the definition, a binder
in scope, a member of every definition a projection names, a definition applied and a measure of a
unit; an application binds distinct members of its definition, each with a `given`. A factor of a
`unit` names a unit that the table of its measure has in every definition of its instance expression
when that expression has a least type with definitions (`Elem.instDefs`: `inst ss` is of `ss`, `row d`
of `d`). -/
def Program.NameOk (P : Program) (Γ : Scope) : Expr → Prop
  | .given l _ => (P.memberTy Γ.definition l).isSome
  | .name l => (P.memberTy Γ.definition l).isSome
  | .binder j => j < Γ.binders.length
  | .project _ l s _ => ∀ d' ∈ s, (P.memberTy d' l).isSome
  | .apply f _ args =>
    f < P.definitions.length ∧ (args.map Prod.fst).Nodup ∧
      ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)
  | .unit fs => ∀ f ∈ fs, f.2.1 < P.measures.length ∧
      ∀ ss, (∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some ss) →
        ∀ d ∈ ss, ((P.definitions[d]?).bind (·.size f.2.1 f.2.2.1)).isSome
  | _ => True

/-- Every name in an expression resolves in the scope `Γ`. The root scope of the expression of a
definition `d` is `⟨d, []⟩`. -/
def Program.Resolves (P : Program) (Γ : Scope) (e : Expr) : Prop :=
  ∀ Γ' u, Program.InScope P Γ e Γ' u → P.NameOk Γ' u

/-- The nodes that a relation reaches from `x` among the first `n` (at least one step). -/
noncomputable def reachCount (R : Nat → Nat → Prop) (n x : Nat) : Nat :=
  ((Finset.range n).filter fun y => Relation.TransGen R x y).card

/-- The definition `d` applies the definition `f` in one of its expressions. -/
def Program.Applies (P : Program) (A : Annotations) (d f : Nat) : Prop :=
  ∃ a ∈ P.applications A, a.1 = d ∧ a.2.1 = f

/-- No definition applies itself, directly or through others. -/
def Program.Acyclic (P : Program) (A : Annotations) : Prop :=
  ∀ d, ¬ Relation.TransGen (P.Applies A) d d

/-- Every application in the definition `f`, and in every definition that `f` applies, directly or
through others, binds every member with a `given` of its definition. -/
def Program.Sealed (P : Program) (A : Annotations) (f : Nat) : Prop :=
  ∀ g, Relation.ReflTransGen (P.Applies A) f g →
    ∀ a ∈ P.applications A, a.1 = g → P.Closed a.2.1 a.2.2.1

/-- An application closed below: it binds every member with a `given` of its definition, and so
does every application in the definitions that it reaches through applications (`Program.Sealed`).
No request supplies a member of an instance below an application in the body of a list operator,
as its path has a position after an application: such an application must be closed below. -/
def Program.ClosedBelow (P : Program) (A : Annotations) (f : Nat) (args : List (Nat × Expr)) :
    Prop :=
  P.Closed f args ∧ P.Sealed A f

/-- The order of the definitions that the plan finds from the applications: the number of
definitions that a definition applies, directly or through others. The program lists its definitions
in any order and the plan does not sort them: this is a function of the program, and a definition
that is applied has a smaller number than one that applies it when no definition applies itself
(`Program.dnum_lt`). -/
noncomputable def Program.dnum (P : Program) (A : Annotations) (d : Nat) : Nat :=
  reachCount (P.Applies A) P.definitions.length d

def Scoped (P : Program) (A : Annotations) : Prop :=
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → (D.names A d).Nodup) ∧
  (∀ a ∈ P.applications A, a.2.1 < P.definitions.length) ∧
  (∀ a ∈ P.applications A, a.2.2.2.1 = true → P.ClosedBelow A a.2.1 a.2.2.1) ∧
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
    ∀ r ∈ D.roots A d, P.Resolves ⟨d, []⟩ r.1) ∧
  P.Acyclic A

/-! ## Well-formedness -/

/-- The type of the size of a unit of a measure: a number for a measure of a dimension of its own,
and for a derived measure an amount of its dimension. -/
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
constant size, and the measure has a unit of constant size. -/
def Program.Linked (P : Program) (m : Nat) : Prop :=
  (∀ d ∈ P.holders m, ∀ e ∈ P.holders m,
    Relation.ReflTransGen (fun a b => a ∈ P.holders m ∧ b ∈ P.holders m ∧ P.Shares m a b) d e) ∧
  ((P.holders m).Nonempty → ∃ (d : Nat) (D : Definition) (u : Nat) (q : ℚ), P.definitions[d]? = some D ∧ D.constSize m u = some q)

/-- The least predicate: the member `l` of an instance of the definition `d'` is open to the request.
It is open when the instance is the root, when it is made by an application that
does not bind `l`, or when it is a row of a member open to the request, whose type is a list of
instances (or rows) of `d'` and whose expression is a `given`: a row binds nothing, so every member of
`d'` with a `given` is open. -/
inductive Program.OpenTo (P : Program) (A : Annotations) : Nat → Nat → Prop
  | root (l : Nat) : P.OpenTo A P.root l
  | applied (d' l : Nat) (a) (ha : a ∈ P.applications A) (hd : a.2.1 = d')
      (hl : l ∉ a.2.2.1.map Prod.fst) : P.OpenTo A d' l
  | row (d' l d'' l'' : Nat) (D : Definition) (m : MemberDecl) (hD : P.definitions[d'']? = some D)
      (hm : m ∈ D.members) (hlab : m.label = l'') (hg : m.expr.IsGiven) (ho : P.OpenTo A d'' l'')
      (hty : m.ty = .list (.inst {d'}) ∨ m.ty = .list (.row d'))
      (E : Definition) (mm : MemberDecl) (hE : P.definitions[d']? = some E) (hmm : mm ∈ E.members)
      (hmlab : mm.label = l) (hmg : mm.expr.IsGiven) : P.OpenTo A d' l

/-- A member with a `given` that is open to the request is a list of instances of a definition: a
request gives its rows. -/
def Program.RequestRows (P : Program) (A : Annotations) (d : Nat) : Prop :=
  ∃ (d' : Nat) (D : Definition) (m : MemberDecl), P.definitions[d']? = some D ∧ m ∈ D.members ∧
    m.expr.IsGiven ∧ P.OpenTo A d' m.label ∧ (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d))

/-- A request makes an instance of a definition: it is the root, or a member open to the
request is a list of its instances. -/
def Program.RequestMakes (P : Program) (A : Annotations) (d : Nat) : Prop :=
  d = P.root ∨ P.RequestRows A d

namespace RecursiveRows

/-- A rank inherited from the owner may not also project down a row at
the same rank. This is checked over all occurrences of the definition. -/
def InheritedRank (D : Definition) (A : Annotations) (d k : Nat) : Prop :=
  ∀ e l S T b a, (Expr.project e l S T,b,a) ∈ D.occs A d → a.rank = k →
    ∀ r ∈ S, (A.member r l).rank ≠ k

/-- Only ordinary data can cross a row edge. In particular no row value
of one owner can become a row of another. -/
def Transferable : Ty → Prop
  | .elem e | .list e => e.NoInstance
  | .keyed .. => False

def Assignments (D R : Definition) (A : Annotations) (d r : Nat)
    (list : MemberDecl) (args : List (Nat × Nat)) : Prop :=
  (args.map Prod.fst).Nodup ∧ ∀ a ∈ args, a.1 ∉ R.key ∧
    ∃ t m, R.member a.1 = some t ∧ t.expr.IsGiven ∧ D.member a.2 = some m ∧
      m.ty = t.ty ∧ Transferable t.ty ∧
      ((A.member d a.2).rank < (A.member r a.1).rank ∨
        (d = r ∧ list.ty = .list (.row r) ∧ (A.member d a.2).rank = (A.member r a.1).rank ∧
          InheritedRank D A d (A.member d a.2).rank))

end RecursiveRows

def Program.RowArgumentsOk (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) : Prop :=
  m.rowArguments ≠ [] → m.expr.IsGiven ∧ ∃ r D R, P.definitions[d]? = some D ∧
    P.definitions[r]? = some R ∧ (m.ty = .list (.inst {r}) ∨ m.ty = .list (.row r)) ∧
    RecursiveRows.Assignments D R A d r m m.rowArguments

/-- A member of the definition `d` is well formed. Clause 1 includes that a row
member is a `given` of the definition itself, and that its fallback, if it has one, is the empty list. -/
def Program.MemberOk (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) : Prop :=
  -- 1. the declared type is well formed, and the expression has it
  m.ty.WF P d ∧ (∀ r, m.ty ≠ .elem (.row r)) ∧
  ((∀ r, m.ty = .list (.row r) → r = d ∧ m.expr.IsGiven) ∧
    -- a row member that has a fallback has the empty list as its fallback
    (∀ r l fb e, m.ty = .list (.row r) → m.expr = .given l fb → fb = some e → ∃ ty, e = .list [] ty)) ∧
  Typed P ⟨d, []⟩ m.expr m.ty ∧
  -- 5. a `given` is the whole expression of the member whose label it names
  (∀ x ∈ (Expr.occ (A.member d m.label) m.expr), x.1.IsGiven → x.1 = m.expr) ∧
  (∀ l fb, m.expr = .given l fb → l = m.label) ∧
  -- 6. an instance with no fallback is bound by every application, and no request makes one
  (m.expr = .given m.label none → m.ty.instDefs.isSome →
    (∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst) ∧
    ¬ P.RequestMakes A d) ∧
  -- 7. the member it is about is a member of the definition, and a `given` is about itself
  (∃ D, P.definitions[d]? = some D ∧ (D.member m.about).isSome) ∧ (m.expr.IsGiven → m.about = m.label) ∧
  P.RowArgumentsOk A d m

/-- The size of a unit of a derived measure with the factors `fs` is an amount of a combination of
units of those factors: the combination `unit fs'` itself, or a number times it, where
the measures and exponents of `fs'` are the factors `fs` (in any order). -/
def Program.FactorSize (fs : List (Nat × Int)) (e : Expr) : Prop :=
  ∃ fs' : List (Expr × Nat × Nat × Int),
    (fs'.map fun f => (f.2.1, f.2.2.2)).Perm fs ∧
      (e = .unit fs' ∨ ∃ n, e = .prim .mul [n, .unit fs'])

/-- The size of the unit `r` of the table `t` of the definition `d` is well formed: it has
the type of the sizes of the measure, a number size is positive, it reads no `given`, and the size of
a unit of a derived measure is an amount of a combination of the units of its factors
(`Program.FactorSize`). -/
def Program.SizeOk (P : Program) (A : Annotations) (d : Nat) (t : Table) (r : UnitRow) : Prop :=
  Typed P ⟨d, []⟩ r.size (P.sizeTy t.measure) ∧
    (∀ q, r.size = .number q → 0 < q) ∧ ¬ (Expr.occ (A.size d t.measure r.name) r.size).any
      (fun x => decide x.1.IsGiven) ∧
    (∀ fs, P.measures[t.measure]? = some (.derived fs) → Program.FactorSize fs r.size)

/-- The table `t` of a definition is of a measure of the program, with distinct unit names. -/
def Program.TableOk (P : Program) (t : Table) : Prop :=
  t.measure < P.measures.length ∧ (t.rows.map (·.name)).Nodup

/-- The key of a definition is well formed. -/
def Program.KeyOk (D : Definition) : Prop :=
  D.key.Nodup ∧ (∀ k ∈ D.key, (D.member k).isSome) ∧
  (D.key ≠ [] → ∃ ps, D.keyParts = some ps)

/-- The labels and tables of a definition are distinct, its tables and key well formed. -/
def Program.ShapeOk (P : Program) (D : Definition) : Prop :=
  (D.members.map (·.label)).Nodup ∧ (D.tables.map (·.measure)).Nodup ∧
  (∀ t ∈ D.tables, P.TableOk t) ∧ Program.KeyOk D

/-- The member and the tables of one definition `d` are well formed. -/
def Program.DefinitionOk (P : Program) (A : Annotations) (d : Nat) (D : Definition) : Prop :=
  P.ShapeOk D ∧ (∀ m ∈ D.members, P.MemberOk A d m) ∧
  ∀ t ∈ D.tables, ∀ r ∈ t.rows, P.SizeOk A d t r

/-- The measure `m` is declared from the measure `f`. -/
def Program.MadeOf (P : Program) (m f : Nat) : Prop :=
  ∃ fs, P.measures[m]? = some (.derived fs) ∧ ∃ x ∈ fs, x.1 = f

/-- A measure is well formed: a derived measure is declared from measures of the program,
with exponents other than zero, none of them itself and none made of it, directly or through others,
and its dimension is not empty; the program lists measures in any order. The tables of one that has
a dimension of its own are linked. -/
def Program.MeasureOk (P : Program) (i : Nat) : Prop :=
  (∀ fs, P.measures[i]? = some (.derived fs) →
    (∀ f ∈ fs, f.1 < P.measures.length ∧ f.2 ≠ 0) ∧ ¬ Relation.TransGen P.MadeOf i i ∧
      P.dim i ≠ 0 ∧ ∀ m, ((P.dim i) m).natAbs ≤ 1024) ∧
  (P.measures[i]? = some .own → P.Linked i)

/-- A program is well typed. -/
def WellTyped (P : Program) (A : Annotations) : Prop :=
  P.root < P.definitions.length ∧
  (∀ i, P.MeasureOk i) ∧
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → P.DefinitionOk A d D)

/-! ## Acceptance -/

/-- The evidence has the shape of every expression of the program. -/
def Shaped (P : Program) (A : Annotations) : Prop :=
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d, Ann.Fits r.2 r.1

/-- The evidence is a ranking: every expression is ranked in the scope of its definition, and
a unit has a higher rank than its size. -/
def RankedProgram (P : Program) (A : Annotations) : Prop :=
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
    (∀ r ∈ D.roots A d, Ranked P A ⟨d, []⟩ [] r.1 r.2) ∧
    ∀ t ∈ D.tables, ∀ r ∈ t.rows, (A.size d t.measure r.name).rank < A.unitRank d t.measure r.name

/-- A program is accepted with evidence. It depends on no request. -/
structure Accepted (P : Program) (A : Annotations) : Prop where
  hshaped : Shaped P A
  hscope : Scoped P A
  hranked : RankedProgram P A
  htyped : WellTyped P A

/-- The evidence of a context is that of the annotations: the rank of the `given` of a member is
that of its expression, and the rank of a unit is that of the annotations. The application of a name
in a definition is the application with that name that no list operator's body holds, and there is
none else. -/
def Evidence.Agrees (ev : Evidence) (P : Program) (A : Annotations) : Prop :=
  (∀ d l, ev.member d l = (A.member d l).rank) ∧ (∀ d m u, ev.unit d m u = A.unitRank d m u) ∧
  ∀ (d n : Nat) (l : Option Nat) (e : Expr), ev.application d n = some (l, e) ↔
    ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = l ∧
      ∃ o ∈ Expr.occ r.2.2 r.2.1, o.2.1 = false ∧ o.1 = e ∧ ∃ f args, e = .apply f n args

end Lemma.Ir
