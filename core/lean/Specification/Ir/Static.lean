module
public import Specification.Ir.Ranking
public import Specification.Ir.Lengths

/-! The static semantics of a program: scope, well-formedness,
acceptance, the limits, the bound and the plan. It evaluates no expression. -/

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
  (∀ a ∈ P.applications A, a.2.2.2.1 = true → P.Closed a.2.1 a.2.2.1) ∧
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
  (∀ x ∈ (Expr.occ 0 (A.member d m.label) m.expr), x.1.IsGiven → x.1 = m.expr) ∧
  (∀ l fb, m.expr = .given l fb → l = m.label) ∧
  -- 6. an instance with no fallback is bound by every application, and no request makes one
  (m.expr = .given m.label none → m.ty.instDefs.isSome →
    (∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst) ∧
    ¬ P.RequestMakes A d) ∧
  -- 7. the member it is about is a member of the definition, and a `given` is about itself
  (∃ D, P.definitions[d]? = some D ∧ (D.member m.about).isSome) ∧ (m.expr.IsGiven → m.about = m.label)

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
    (∀ q, r.size = .number q → 0 < q) ∧ ¬ (Expr.occ 0 (A.size d t.measure r.name) r.size).any
      (fun x => decide x.1.IsGiven) ∧
    (∀ fs, P.measures[t.measure]? = some (.derived fs) → Program.FactorSize fs r.size)

/-- The table `t` of a definition is of a measure of the program, with distinct unit names. -/
def Program.TableOk (P : Program) (t : Table) : Prop :=
  t.measure < P.measures.length ∧ (t.rows.map (·.name)).Nodup

/-- The key of a definition is well formed. -/
def Program.KeyOk (D : Definition) : Prop :=
  D.key.Nodup ∧ (∀ k ∈ D.key, (D.member k).isSome) ∧
  (D.key ≠ [] → ∃ ps, D.keyParts = some ps ∧ ∀ p ∈ ps.dropLast, ¬ p.IsRange)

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

/-- The number of frames of a definition: the root has one, and so has every application of it in the
expressions of a definition, for each frame of the scope of the application, counted to the depth
of the definitions (the fuel of `Program.framesOf` is more than their number); and a request makes up to
`N` instances of it when a member open to the request is a list of them. -/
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
    (if P.RequestRows A d then N else 0)

/-- The number of frames of a definition, with enough fuel. -/
noncomputable def Program.framesOf (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  P.frames A N (P.definitions.length + 1) d

/-- The total of a member with a `given` of a list type holds the totals of its fallback, of the
arguments that bind it, and `N` when a request can supply it. -/
def Program.TotalOk (P : Program) (A : Annotations) (N d : Nat) (m : MemberDecl) : Prop :=
  ∀ fb, m.expr = .given m.label fb → ∀ T, P.memberTy d m.label = some T → T.IsSeq →
    P.argTotal A d m.label +
      ((fb.toList.zip (A.member d m.label).parts).map (·.2.total)).sum +
      (if T.Suppliable then N else 0) ≤ (A.member d m.label).total

/-- The evidence has the lengths right, with `N` the greatest number of rows and elements of a
request: the lengths and totals of every expression, and the total of every member with a `given` of
a list type. -/
def LengthsRight (P : Program) (A : Annotations) (N : Nat) : Prop :=
  (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ r ∈ D.roots A d,
    Long P A N d (P.framesOf A N d) false [] r.1 r.2) ∧
  ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ m ∈ D.members, P.TotalOk A N d m

/-- A program is accepted with evidence and `N`. It depends on no request. -/
structure Accepted (P : Program) (A : Annotations) (N : Nat) : Prop where
  hshaped : Shaped P A
  hscope : Scoped P A
  hranked : RankedProgram P A
  htyped : WellTyped P A
  hlengths : LengthsRight P A N

/-- The evidence of a context is that of the annotations: the rank of the `given` of a member is
that of its expression, and the rank of a unit is that of the annotations. The application of a name
in a definition is the application with that name that no list operator's body holds, and there is
none else. -/
def Evidence.Agrees (ev : Evidence) (P : Program) (A : Annotations) : Prop :=
  (∀ d l, ev.member d l = (A.member d l).rank) ∧ (∀ d m u, ev.unit d m u = A.unitRank d m u) ∧
  ∀ (d n : Nat) (l : Option Nat) (e : Expr), ev.application d n = some (l, e) ↔
    ∃ (D : Definition), P.definitions[d]? = some D ∧ ∃ r ∈ D.rootsOf A d, r.1 = l ∧
      ∃ o ∈ Expr.occ 0 r.2.2 r.2.1, o.2.2.1 = false ∧ o.1 = e ∧ ∃ f args, e = .apply f n args

/-! ## Limits, the bound and the plan -/

/-- The limits that planning takes: the greatest number of steps of an evaluation, and the greatest
number of rows and of elements of other lists of a request, together. -/
structure Limits where
  steps : Nat
  rows : Nat

/-- The most steps, expressions and so on that a program may have. -/
def largest : Nat := 1048576

/-- The most a length or a bound may be. -/
def longest : Nat := 1073741823

/-- The bound: the number of places that can exist, one step each. It is the sum over the
scopes of the number of frames times the number of expressions that no list operator's body holds,
and a `given` is one of its expressions, and a size is two: its expression and the place that reads
it with the check that it is greater than zero, one for each unit row of each table and each
frame of the definition. -/
noncomputable def Program.bound (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((P.definitions.zipIdx).map fun p =>
    ((p.1.roots A p.2).map fun r =>
      ((Expr.occ (P.framesOf A N p.2) r.2 r.1).map (·.2.1)).sum).sum).sum +
  ((P.definitions.zipIdx).map fun p =>
    P.framesOf A N p.2 * (p.1.tables.map fun t => t.rows.length).sum).sum

/-- Every part of every annotation has a length at most this. -/
inductive Ann.Within (n : Nat) : Ann → Prop where
  | node {a : Ann} (h : a.length ≤ n) (hp : ∀ p ∈ a.parts, Ann.Within n p) : Ann.Within n a

/-- The pairs of rows that the `index` expressions of a program can find in conflict: for each
`index` of a list expression, its length times its total, which is no less than the sum over its
frames of the squares of the lengths. -/
noncomputable def Program.indexPairs (P : Program) (A : Annotations) : Nat :=
  ((P.definitions.zipIdx).map fun p =>
    ((p.1.roots A p.2).map fun r =>
      ((Expr.occ 0 r.2 r.1).map fun o =>
        match o.1, o.2.2.2.parts with
        | .index _, [ax] => ax.length * ax.total
        | _, _ => 0).sum).sum).sum

/-- The most pairs of rows that the `index` expressions of a program may find in conflict. -/
def indexLimit : Nat := 1099511627776

/-- A program is not too large: no more than `largest` expressions or scopes in the whole
program (the sum over its definitions of the occurrences, and of the occurrences of a list operator
with a body), definitions or measures; no definition with more members, no table with more units,
no expression with more operands (a `choose`: branches); no length above `longest`. -/
def TooLarge (P : Program) (A : Annotations) : Prop :=
  largest < P.definitions.length ∨ largest < P.measures.length ∨
  largest < ((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum ∨
  largest < ((P.definitions.zipIdx).map fun p =>
    ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum ∨
  (∃ (d : Nat) (D : Definition), P.definitions[d]? = some D ∧
    (largest < D.members.length ∨
     (∃ t ∈ D.tables, largest < t.rows.length) ∨
     (∃ o ∈ D.occs A d 0, largest < o.1.operandCount) ∨
     (∃ r ∈ D.roots A d, ¬ Ann.Within longest r.2))) ∨
  indexLimit < P.indexPairs A

/-- A plan holds for a program, its evidence and its limits: accepted, not too large, and its bound
within the step limit and `longest`. -/
structure Planned (P : Program) (A : Annotations) (L : Limits) : Prop where
  haccepted : Accepted P A L.rows
  hsmall : ¬ TooLarge P A
  hsteps : P.bound A L.rows ≤ L.steps
  hlimit : P.bound A L.rows ≤ longest

end Lemma.Ir
