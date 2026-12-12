module
public import Specification.Ir.Room

/-! What `plan` reports of a program that is rejected. Two layers. The judgment is
`Spot.Holds`: for the program as a whole, every measure, every definition and every expression of a
definition (the expression of a member, the size of a unit), whether the premises of each kind hold
there. The diagnosis is `Reports`: every innermost failure of every kind, each flagged primary or
secondary. There is no first kind and no order of the kinds. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The kind of a rejection: a kind of premise. -/
inductive Rejection where
  | scope
  | ranking
  | typing
  | lengths
  | size
  | steps
deriving DecidableEq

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
and closed below (`Program.ClosedBelow`) in the body of a list operator. -/
def Program.ScopeOk (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) : Prop :=
  Ann.Fits a e ∧ P.Resolves ⟨d, []⟩ e ∧ ∀ o ∈ Expr.occ 0 a e, ∀ f n args, o.1 = .apply f n args →
    f < P.definitions.length ∧ (o.2.2.1 = true → P.ClosedBelow A f args)

/-- The premises of one kind hold at a spot, for a program, its evidence and its limits. A spot
that is not in the program has none to fail. The room of the query is a premise of a ranking only
(`Room.mc` counts by the ranks): the ranking spots reject evidence that is none. -/
def Spot.Holds (P : Program) (A : Annotations) (L : Limits) : Rejection → Spot → Prop
  | .scope, .definition d => ∀ D, P.definitions[d]? = some D → (D.names A d).Nodup
  | .typing, .definition d => ∀ D, P.definitions[d]? = some D → P.ShapeOk D
  | .typing, .measure i => P.MeasureOk i
  | .typing, .program => P.root < P.definitions.length
  | .scope, .program => P.Acyclic A
  | .size, .program => ¬ TooLarge P A
  | .steps, .program => P.bound A L.rows ≤ L.steps ∧ P.bound A L.rows ≤ longest ∧
    (RankedProgram P A → P.queryRoom A L.rows ≤ Room.roomCap) ∧ P.HnfRoom A
  | .scope, .member d l =>
    ∀ D m, P.definitions[d]? = some D → D.member l = some m → P.ScopeOk A d m.expr (A.member d l)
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
      P.ScopeOk A d r.size (A.size d m u)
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

/-! ## Causes

A rejection says where and which kind of premise fails; its cause says which clause of the premise
fails, and where the premise is about an expression, the path of the innermost sub-expression at
which it fails. A path lists the indices of the parts (`Expr.parts`, the fallback of a `given` is
part 0, the operand of a list operator is part 0 and its body part 1) from the root expression of
the member, or of the size of a unit, to the sub-expression; the root has the path `[]`. A cause
holds no type. -/

/-- The root expression of a definition that a path starts from: the expression of the member with
this label, or the size of the unit of this measure with this name. -/
inductive Root where
  | member (label : Nat)
  | size (measure unit : Nat)
deriving DecidableEq

/-- The expression and the evidence of a root of the definition `D`. -/
def Definition.RootAt (A : Annotations) (d : Nat) (D : Definition) :
    Root → Expr → Ann → Prop
  | .member l, e, a => ∃ m ∈ D.members, m.label = l ∧ e = m.expr ∧ a = A.member d l
  | .size m u, e, a =>
    ∃ t ∈ D.tables, t.measure = m ∧ ∃ r ∈ t.rows, r.name = u ∧ e = r.size ∧ a = A.size d m u

/-- Why a premise of a rejection fails: the clause that does not hold, and for an expression,
the path of the innermost sub-expression where it does not. -/
inductive Reason where
  /-- scope, program: a definition applies itself, directly or through others. -/
  | cycle
  /-- scope, definition: two applications in it have one name. -/
  | duplicateName
  /-- scope: the evidence has not the shape of the expression at the sub-expression. -/
  | annotationShape (path : List Nat)
  /-- scope: a name that is no application does not resolve at the sub-expression: a member, a
  binder in scope, a member a projection names, a measure of a unit, or a unit that the table has. -/
  | unresolvedName (path : List Nat)
  /-- scope: the sub-expression is an application of a definition that the program does not have. -/
  | unknownDefinition (path : List Nat)
  /-- scope: the application binds a member twice. -/
  | duplicateArgument (path : List Nat)
  /-- scope: the application binds a member that is not a `given` of its definition. -/
  | argumentNotGiven (path : List Nat)
  /-- scope: the application is in the body of a list operator and is not closed below: it does not
  bind every `given` of its definition, or an application in a definition that it reaches through
  applications does not bind every `given` of its own (`Program.ClosedBelow`). -/
  | applicationOpen (path : List Nat)
  /-- ranking: the evidence is not a ranking at the sub-expression, by the rule of its form. -/
  | rank (path : List Nat)
  /-- ranking, size of a unit: the rank of the size is not below the rank of the unit. -/
  | unitRank
  /-- typing, program: the root is no definition of the program. -/
  | rootOutOfRange
  /-- typing, definition: two members have one label. -/
  | duplicateMemberLabel
  /-- typing, definition: two tables are of one measure. -/
  | duplicateTableMeasure
  /-- typing, definition: the table at this index is of no measure of the program. -/
  | tableMeasureOutOfRange (tableIndex : Nat)
  /-- typing, definition: two units of the table at this index have one name. -/
  | duplicateUnitName (tableIndex : Nat)
  /-- typing, definition: the key names a member twice. -/
  | duplicateKeyLabel
  /-- typing, definition: the key names a label that is no member. -/
  | keyMemberMissing
  /-- typing, definition: every label of the key is a member and a member of the key has a type that is no part of a key. -/
  | keyNotPart
  /-- typing, definition: a part of the key other than the last is a range. -/
  | keyPartRange
  /-- typing, measure: a factor of a derived measure is no measure of the program. -/
  | factorOutOfRange
  /-- typing, measure: a factor of a derived measure has the exponent zero. -/
  | factorExponentZero
  /-- typing, measure: a derived measure is made of itself, directly or through others. -/
  | measureCycle
  /-- typing, measure: the dimension of a derived measure is empty. -/
  | dimensionEmpty
  /-- typing, measure: an exponent of the dimension of a derived measure is above 1,024. -/
  | dimensionTooLarge
  /-- typing, measure: the tables of a measure of a dimension of its own are not linked. -/
  | ownNotLinked
  /-- typing, member: the declared type is not well formed. -/
  | declaredTypeNotWellFormed
  /-- typing, member: a member is of the type of a row, or a list of rows of another
  definition, or a list of rows whose expression is no `given`. -/
  | rowMemberType
  /-- typing, member: the fallback of a row member is not the empty list. -/
  | rowFallbackNotEmpty
  /-- typing, member: the sub-expression has no type in its scope, though its parts have
  types (`Typed.NoTypeAt`). -/
  | noType (path : List Nat)
  /-- typing, member: the expression has a type, but not the declared one or one below it. -/
  | declaredTypeMismatch
  /-- typing, member: a `given` occurs in the expression that is not the whole of it. -/
  | givenNotWhole
  /-- typing, member: a `given` names a label other than that of its member. -/
  | givenLabelMismatch
  /-- typing, member: an instance with no fallback is not bound by an application of its
  definition. -/
  | instanceNotBound
  /-- typing, member: a request makes an instance that has no fallback. -/
  | requestMakesInstance
  /-- typing, member: the member it is about is no member of the definition. -/
  | aboutMissing
  /-- typing, member: a `given` is about another member. -/
  | givenAboutOther
  /-- typing, size of a unit: the size has no type in its scope, though its parts have types. -/
  | sizeNoType (path : List Nat)
  /-- typing, size of a unit: the size has a type, but not the type of the sizes of the
  measure or one below it. -/
  | sizeTypeMismatch
  /-- typing, size of a unit: the size is a number that is not greater than zero. -/
  | sizeNotPositive
  /-- typing, size of a unit: the size reads a `given`. -/
  | sizeReadsGiven
  /-- typing, size of a unit: the size of a unit of a derived measure is not a combination of
  the units of its factors. -/
  | sizeNotFactorForm
  /-- lengths: the evidence has not the lengths or the totals right at the sub-expression. -/
  | length (path : List Nat)
  /-- lengths, member: the total of the member with a `given` of a list type is too small. -/
  | total
  /-- size, program: more definitions than `largest`. -/
  | tooManyDefinitions
  /-- size, program: more measures than `largest`. -/
  | tooManyMeasures
  /-- size, program: more expressions and scopes than `largest` in the whole program. -/
  | tooManyOccurrences
  /-- size, program: more occurrences of list operators with a body than `largest`. -/
  | tooManyBodyOccurrences
  /-- size, program: the definition has more members than `largest`. -/
  | tooManyMembers (definition : Nat)
  /-- size, program: the table at this index of the definition has more units than `largest`. -/
  | tooManyRows (definition tableIndex : Nat)
  /-- size, program: the sub-expression of the root has more operands than `largest`. -/
  | tooManyOperands (definition : Nat) (root : Root) (path : List Nat)
  /-- size, program: the evidence of the sub-expression of the root has a length above `longest`. -/
  | lengthTooLong (definition : Nat) (root : Root) (path : List Nat)
  /-- steps, program: the bound is above the limit of steps. -/
  | boundAboveSteps
  /-- steps, program: the bound is above `longest`. -/
  | boundAboveLongest
  /-- steps, program: the evidence is a ranking (`RankedProgram`) and the room of the query is above
  `roomCap`. The room is counted for a ranking only: evidence that is none is rejected with its
  ranking reports. -/
  | roomAboveLimit
  /-- steps, program: the Hermite normal form of the units that an amount of the shape of the member
  of the definition with the label may name meets an integer of more than `Hnf.roomLimbs` limbs. -/
  | unitSpanTooLarge (definition label : Nat)

/-! ### Where a premise fails in an expression

A walk goes from a sub-expression to one of its parts, by the index of the part, with the scope,
the ranking context or the lengths context of the part. A premise fails at a path when it fails at
the root, and at the end of the path it fails while it holds at every part there: the innermost
sub-expression where it fails. The premise of the ranking and of the typing are relations of rules,
and what is local to the sub-expression is what is left when its parts have the relation. -/

/-- A walk of a path: each index goes by the step from a node and its context to a part and its
context. -/
def Walk {C N : Type} (step : C → N → Nat → C → N → Prop) :
    List Nat → C → N → C → N → Prop
  | [], c, n, c', n' => c' = c ∧ n' = n
  | i :: ns, c, n, c', n' => ∃ c₁ n₁, step c n i c₁ n₁ ∧ Walk step ns c₁ n₁ c' n'

/-- The relation `R` fails at the node and holds at every part of it, whatever the context of the
part. -/
def Walk.Innermost {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (c : C) (n : N) : Prop :=
  ¬ R c n ∧ ∀ i c' n', step c n i c' n' → R c' n'

/-- The relation `R` fails at the root, and the path leads to a node where it fails innermost. -/
def Walk.FailsAt {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (c₀ : C) (n₀ : N) (path : List Nat) : Prop :=
  ¬ R c₀ n₀ ∧ ∃ c n, Walk step path c₀ n₀ c n ∧ Walk.Innermost step R c n

/-- As `Walk.FailsAt`, and the innermost node where the relation fails is one that has the property
`Q` (the node that a secondary failure is found at, `Ranked.Unsupported`). -/
def Walk.FailsAtWith {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (Q : C → N → Prop) (c₀ : C) (n₀ : N) (path : List Nat) : Prop :=
  ¬ R c₀ n₀ ∧ ∃ c n, Walk step path c₀ n₀ c n ∧ Walk.Innermost step R c n ∧ Q c n

/-- A step to a part of an expression and of its evidence, with whether the part is in the body of a
list operator (the occurrences, `Expr.children`). -/
def Expr.AnnStep : Bool → Expr × Ann → Nat → Bool → Expr × Ann → Prop
  | b, n, i, b', n' =>
    n.1.parts[i]? = some n'.1 ∧ n.2.parts[i]? = some n'.2 ∧
      b' = (if n.1.bodyOp?.isSome ∧ i = 1 ∧ n.2.parts.length = 2 then true else b)

/-- A step to a part of the evidence only. -/
def Ann.Step : Unit → Ann → Nat → Unit → Ann → Prop
  | _, a, i, _, p => a.parts[i]? = some p

/-- A step to a part of an expression, with the scope of the part: the body of a list
operator has a binder of the least element type of its operand (`Typed.LeastElem`). -/
def Program.NameStep (P : Program) : Scope → Expr → Nat → Scope → Expr → Prop
  | Γ, e, i, Γ', p =>
    e.parts[i]? = some p ∧
      match e.bodyOp? with
      | some (l, _) => if i = 1 then ∃ E, Typed.LeastElem P Γ l E ∧ Γ' = Γ.push (.elem E)
          else Γ' = Γ
      | none => Γ' = Γ

/-- A step to a part of an expression for its typing: the body of a list operator has a binder
of the least element type of its operand (`Typed.LeastElem`): a body typed with any element type of the
operand is typed with it, so the walk does not depend on a choice. -/
def Program.TypeStep (P : Program) : Scope → Expr → Nat → Scope → Expr → Prop
  | Γ, e, i, Γ', p =>
    e.parts[i]? = some p ∧
      match e.bodyOp? with
      | some (l, _) => if i = 1 then ∃ E, Typed.LeastElem P Γ l E ∧ Γ' = Γ.push (.elem E)
          else Γ' = Γ
      | none => Γ' = Γ

/-- A step to a part of an expression and of its evidence for its ranking: the context of the
ranking is the scope and the ranks and layers of the operands whose bodies hold it. -/
def Program.RankStep (P : Program) :
    Scope × List (Nat × Nat) → Expr × Ann → Nat → Scope × List (Nat × Nat) → Expr × Ann → Prop
  | c, n, i, c', n' =>
    n.1.parts[i]? = some n'.1 ∧ n.2.parts[i]? = some n'.2 ∧
      match n.1.bodyOp? with
      | some (l, _) =>
        if i = 1 then ∃ E al, n.2.parts[0]? = some al ∧ Typed.LeastElem P c.1 l E ∧
          c'.1 = c.1.push (.elem E) ∧ c'.2 = (al.rank, al.layer) :: c.2
        else c' = c
      | none => c' = c

/-- A step to a part of an expression and of its evidence for its lengths: the frames, the
body-ness and the binders of the part. -/
def Expr.LongStep :
    Nat × Bool × List Nat → Expr × Ann → Nat → Nat × Bool × List Nat → Expr × Ann → Prop
  | c, n, i, c', n' =>
    n.1.parts[i]? = some n'.1 ∧ n.2.parts[i]? = some n'.2 ∧
      c'.1 = (Expr.frameAt c.1 c.2.1 n.2 n.1 i).1 ∧ c'.2.1 = (Expr.frameAt c.1 c.2.1 n.2 n.1 i).2 ∧
      c'.2.2 = Expr.ctxAt c.2.2 n.2 n.1 i

/-- The expression has a type in its scope. -/
def Typed.Has (P : Program) (Γ : Scope) (e : Expr) : Prop := ∃ T, Typed P Γ e T

/-- The sub-expression at the path has no type in its scope though every part of it has one, where
the expression has none: the innermost place where the typing fails. -/
def Typed.NoTypeAt (P : Program) (Γ : Scope) (e : Expr) (path : List Nat) : Prop :=
  Walk.FailsAt (P.TypeStep) (fun Γ x => Typed.Has P Γ x) Γ e path

/-- The facts of `Program.NameOk` (`Static.lean` 48 to 59) that the rule of the typing for the
expression asks, and the rule of the ranking for a `given`: `NameOk`, but for an application, where the
rule asks that the definition exists and that each argument names a member that is a `given`
(`Typed.apply`, `ha`), and no distinctness of the arguments. -/
def Program.NameUsed (P : Program) (Γ : Scope) : Expr → Prop
  | .apply f _ args => f < P.definitions.length ∧
      ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)
  | e => P.NameOk Γ e

/-- A fact of the names fails at the sub-expression at the path that has the property `Q`: in the
scope that the walk of `unresolvedName` reaches (`P.NameStep`, so not in the body of an operator whose
operand has no least type), `P.NameUsed` does not hold. -/
def Program.NameBreaks (P : Program) (Γ : Scope) (e : Expr) (path : List Nat)
    (Q : Expr → Prop) : Prop :=
  ∃ Γ' x, Walk P.NameStep path Γ e Γ' x ∧ Q x ∧ ¬ P.NameUsed Γ' x

/-- The typing fails at the path as in `Typed.NoTypeAt`, and a fact of the names that the rule of the
typing asks fails at that sub-expression. -/
def Typed.SecondaryAt (P : Program) (Γ : Scope) (e : Expr) (path : List Nat) : Prop :=
  Typed.NoTypeAt P Γ e path ∧ P.NameBreaks Γ e path (fun _ => True)

/-- The evidence is no ranking at the sub-expression at the path, though it is at every part of it,
where it is none for the expression: the innermost place where the ranking fails. A rule
of the ranking that asks a typing (a body, a unit, a keyed operation, a row) fails at the node where
the typing it asks does not hold. -/
def Ranked.FailsAt (P : Program) (A : Annotations) (Γ : Scope) (e : Expr) (a : Ann)
    (path : List Nat) : Prop :=
  Walk.FailsAt (P.RankStep) (fun c n => Ranked P A c.1 c.2 n.1 n.2) (Γ, []) (e, a) path

/-- A typing that a rule of the ranking asks (`Ranking.lean` 56 to 57, 73, 88 to 89, 96) does not hold
at the node: the rule that applies to the expression cannot be derived for this reason, and the ranking
fails there because no rule applies. The uses: a projection whose operand has no type, where the rank
read is not below (`project`, `hd`: an operand that has a type but not that of a row is a failure of
the ranking itself), a `unit` with a factor whose least type is no instance or row (`unit`, `ht`), a list operator with a
body where the operand is no list or the body has no type in the scope of an element (`body`, `hT` and
`hty`), a keyed operand whose least element type is no instance or row (`keyed`, `hT` and `hs`: the
type of an element has definitions, as `Typed.unique` and `Typed.index` ask in `hs`). -/
def Ranked.Unsupported (P : Program) (A : Annotations) (Γ : Scope) (e : Expr) (a : Ann) : Prop :=
  (∃ x l s T, e = .project x l s T ∧
    ∃ d ∈ s, ¬ (A.member d l).rank < a.rank ∧ ¬ Typed.Has P Γ x) ∨
  (∃ fs, e = .unit fs ∧ ¬ ∃ ss : List (Finset Nat), ss.length = fs.length ∧
    ∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ∨
  (∃ l b, e.bodyOp? = some (l, b) ∧ ¬ ∃ E T₀, Typed P Γ l (.list E) ∧
    Typed P (Γ.push (.elem E)) b T₀) ∨
  (∃ x, (e = .unique x ∨ e = .index x) ∧ ¬ ∃ E s, Typed.LeastElem P Γ x E ∧ E.instDefs = some s)

/-- The ranking fails at the path as in `Ranked.FailsAt`, at a node where `Ranked.Unsupported`, or where
the evidence has not the shape of the expression (every rule of `Ranked` asks it), or at a `given`
where a fact of the names fails (`Ranked.given`, `hT`), the names counting only where the evidence fits
the expression (`Ann.Fits a e`), as for `Long.SecondaryAt`. -/
def Ranked.SecondaryAt (P : Program) (A : Annotations) (Γ : Scope) (e : Expr) (a : Ann)
    (path : List Nat) : Prop :=
  Walk.FailsAtWith (P.RankStep) (fun c n => Ranked P A c.1 c.2 n.1 n.2)
    (fun c n => Ranked.Unsupported P A c.1 n.1 n.2 ∨ n.2.parts.length ≠ n.1.parts.length)
    (Γ, []) (e, a) path ∨
  (Ranked.FailsAt P A Γ e a path ∧ Ann.Fits a e ∧ P.NameBreaks Γ e path Expr.IsGiven)

/-- The lengths and totals are not right at the sub-expression at the path, though they are at every
part of it, where they are not for the expression: the innermost place where the lengths fail
(`Long`). The expression is that of a member or a size of the definition `d`, with `N` rows. -/
def Long.FailsAt (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (a : Ann)
    (path : List Nat) : Prop :=
  Walk.FailsAt Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2)
    (P.framesOf A N d, false, []) (e, a) path

/-- The lengths fail at the path as in `Long.FailsAt`, at a node where the evidence has not the shape
of the expression (`Long.node`, `hl`), or at a `given` whose member is missing where the other
disjunct of `Expr.TotalLocal` does not hold either: `TotalLocal` is `F * a.length ≤ a.total` or the
rule of the form, and for a `given` the rule of the form asks `memberTy d l = some T`. `F` is the
frame count of the node's walk context (`c.1` of `Expr.LongStep`). The names count only where the
evidence fits the expression (`Ann.Fits a e`): the scope reason of an unresolved name is then reported
(`Reason.WalksExpression`), and the typer that reaches the body scope of a list operator runs on
expressions that fit. Where the evidence does not fit, `annotationShape` is the report. -/
def Long.SecondaryAt (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (a : Ann)
    (path : List Nat) : Prop :=
  Walk.FailsAtWith Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2)
    (fun _ n => n.2.parts.length ≠ n.1.parts.length)
    (P.framesOf A N d, false, []) (e, a) path ∨
  (Walk.FailsAtWith Expr.LongStep (fun c n => Long P A N d c.1 c.2.1 c.2.2 n.1 n.2)
    (fun c n => ¬ c.1 * n.2.length ≤ n.2.total)
    (P.framesOf A N d, false, []) (e, a) path ∧
    Ann.Fits a e ∧ P.NameBreaks ⟨d, []⟩ e path Expr.IsGiven)

/-! ### The clauses of the premises -/

/-- The clauses of `Program.ScopeOk` of the expression `e` of the definition `d` with the evidence
`a` that fail, at their paths. -/
def Program.ScopeFails (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) :
    Reason → Prop
  | .annotationShape ns =>
    Walk.FailsAt Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) false (e, a) ns
  | .unresolvedName ns =>
    ∃ Γ x, Walk P.NameStep ns ⟨d, []⟩ e Γ x ∧ ¬ P.NameOk Γ x ∧ ∀ f n args, x ≠ .apply f n args
  | .unknownDefinition ns =>
    (∃ Γ x f n args, Walk P.NameStep ns ⟨d, []⟩ e Γ x ∧ x = .apply f n args ∧
      ¬ f < P.definitions.length) ∨
    (∃ b x xa f n args, Walk Expr.AnnStep ns false (e, a) b (x, xa) ∧ x = .apply f n args ∧
      ¬ f < P.definitions.length)
  | .duplicateArgument ns =>
    ∃ Γ x f n args, Walk P.NameStep ns ⟨d, []⟩ e Γ x ∧ x = .apply f n args ∧
      ¬ (args.map Prod.fst).Nodup
  | .argumentNotGiven ns =>
    ∃ Γ x f n args, Walk P.NameStep ns ⟨d, []⟩ e Γ x ∧ x = .apply f n args ∧
      ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)
  | .applicationOpen ns =>
    ∃ x xa f n args, Walk Expr.AnnStep ns false (e, a) true (x, xa) ∧ x = .apply f n args ∧
      ¬ P.ClosedBelow A f args
  | _ => False

/-- The clauses of the ranking of a member or of the size of a unit that fail, at their paths. -/
def Program.RankFails (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) :
    Reason → Prop
  | .rank ns => Ranked.FailsAt P A ⟨d, []⟩ e a ns
  | _ => False

/-- The clauses of `Program.MemberOk` that fail, at their paths. -/
def Program.MemberFails (P : Program) (A : Annotations) (d : Nat) (m : MemberDecl) : Reason → Prop
  | .declaredTypeNotWellFormed => ¬ m.ty.WF P d
  | .rowMemberType =>
    ¬ ((∀ r, m.ty ≠ .elem (.row r)) ∧ ∀ r, m.ty = .list (.row r) → r = d ∧ m.expr.IsGiven)
  | .rowFallbackNotEmpty =>
    ¬ ∀ r l fb e, m.ty = .list (.row r) → m.expr = .given l fb → fb = some e → ∃ ty, e = .list [] ty
  | .noType ns => Typed.NoTypeAt P ⟨d, []⟩ m.expr ns
  | .declaredTypeMismatch => Typed.Has P ⟨d, []⟩ m.expr ∧ ¬ Typed P ⟨d, []⟩ m.expr m.ty
  | .givenNotWhole =>
    ¬ ∀ x ∈ (Expr.occ 0 (A.member d m.label) m.expr), x.1.IsGiven → x.1 = m.expr
  | .givenLabelMismatch => ¬ ∀ l fb, m.expr = .given l fb → l = m.label
  | .instanceNotBound =>
    m.expr = .given m.label none ∧ m.ty.instDefs.isSome ∧
      ¬ ∀ a ∈ P.applications A, a.2.1 = d → m.label ∈ a.2.2.1.map Prod.fst
  | .requestMakesInstance =>
    m.expr = .given m.label none ∧ m.ty.instDefs.isSome ∧ P.RequestMakes A d
  | .aboutMissing => ¬ ∃ D, P.definitions[d]? = some D ∧ (D.member m.about).isSome
  | .givenAboutOther => m.expr.IsGiven ∧ m.about ≠ m.label
  | _ => False

/-- The clauses of `Program.SizeOk` that fail, at their paths. -/
def Program.SizeFails (P : Program) (A : Annotations) (d : Nat) (t : Table) (r : UnitRow) :
    Reason → Prop
  | .sizeNoType ns => Typed.NoTypeAt P ⟨d, []⟩ r.size ns
  | .sizeTypeMismatch => Typed.Has P ⟨d, []⟩ r.size ∧ ¬ Typed P ⟨d, []⟩ r.size (P.sizeTy t.measure)
  | .sizeNotPositive => ∃ q, r.size = .number q ∧ ¬ 0 < q
  | .sizeReadsGiven => (Expr.occ 0 (A.size d t.measure r.name) r.size).any
      (fun x => decide x.1.IsGiven) = true
  | .sizeNotFactorForm =>
    ∃ fs, P.measures[t.measure]? = some (.derived fs) ∧ ¬ Program.FactorSize fs r.size
  | _ => False

/-- The clauses of `Program.ShapeOk` of the definition `D` that fail. -/
def Program.ShapeFails (P : Program) (D : Definition) : Reason → Prop
  | .duplicateMemberLabel => ¬ (D.members.map (·.label)).Nodup
  | .duplicateTableMeasure => ¬ (D.tables.map (·.measure)).Nodup
  | .tableMeasureOutOfRange i => ∃ t, D.tables[i]? = some t ∧ ¬ t.measure < P.measures.length
  | .duplicateUnitName i => ∃ t, D.tables[i]? = some t ∧ ¬ (t.rows.map (·.name)).Nodup
  | .duplicateKeyLabel => ¬ D.key.Nodup
  | .keyMemberMissing => ¬ ∀ k ∈ D.key, (D.member k).isSome
  | .keyNotPart => D.key ≠ [] ∧ (∀ k ∈ D.key, (D.member k).isSome) ∧ D.keyParts = none
  | .keyPartRange => D.key ≠ [] ∧ ∃ ps, D.keyParts = some ps ∧ ¬ ∀ p ∈ ps.dropLast, ¬ p.IsRange
  | _ => False

/-- The clauses of `Program.MeasureOk` of the measure `i` that fail. -/
def Program.MeasureFails (P : Program) (i : Nat) : Reason → Prop
  | .factorOutOfRange =>
    ∃ fs, P.measures[i]? = some (.derived fs) ∧ ∃ f ∈ fs, ¬ f.1 < P.measures.length
  | .factorExponentZero => ∃ fs, P.measures[i]? = some (.derived fs) ∧ ∃ f ∈ fs, f.2 = 0
  | .measureCycle => (∃ fs, P.measures[i]? = some (.derived fs)) ∧ Relation.TransGen P.MadeOf i i
  | .dimensionEmpty => (∃ fs, P.measures[i]? = some (.derived fs)) ∧ P.dim i = 0
  | .dimensionTooLarge =>
    (∃ fs, P.measures[i]? = some (.derived fs)) ∧ ∃ m, ¬ ((P.dim i) m).natAbs ≤ 1024
  | .ownNotLinked => P.measures[i]? = some .own ∧ ¬ P.Linked i
  | _ => False

/-- The disjuncts of `TooLarge` that hold, at their definitions, roots and paths. -/
def Program.TooLargeFails (P : Program) (A : Annotations) : Reason → Prop
  | .tooManyDefinitions => largest < P.definitions.length
  | .tooManyMeasures => largest < P.measures.length
  | .tooManyOccurrences => largest < ((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum
  | .tooManyBodyOccurrences =>
    largest < ((P.definitions.zipIdx).map fun p =>
      ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum
  | .tooManyMembers d => ∃ D, P.definitions[d]? = some D ∧ largest < D.members.length
  | .tooManyRows d i => ∃ D t, P.definitions[d]? = some D ∧ D.tables[i]? = some t ∧
      largest < t.rows.length
  | .tooManyOperands d r ns =>
    ∃ D e a, P.definitions[d]? = some D ∧ D.RootAt A d r e a ∧
      ∃ b x xa, Walk Expr.AnnStep ns false (e, a) b (x, xa) ∧ largest < x.operandCount
  | .lengthTooLong d r ns =>
    ∃ D e a, P.definitions[d]? = some D ∧ D.RootAt A d r e a ∧
      Walk.FailsAt Ann.Step (fun _ x => Ann.Within longest x) () a ns
  | _ => False

/-- The cause holds at the spot for the kind: its clause of a premise of the kind fails there,
at its path. -/
def Spot.Fails (P : Program) (A : Annotations) (L : Limits) : Rejection → Spot → Reason → Prop
  | .scope, .program, c => c = .cycle ∧ ¬ P.Acyclic A
  | .scope, .definition d, c => c = .duplicateName ∧
    ∃ D, P.definitions[d]? = some D ∧ ¬ (D.names A d).Nodup
  | .typing, .definition d, c => ∃ D, P.definitions[d]? = some D ∧ P.ShapeFails D c
  | .typing, .measure i, c => P.MeasureFails i c
  | .typing, .program, c => c = .rootOutOfRange ∧ ¬ P.root < P.definitions.length
  | .size, .program, c => P.TooLargeFails A c
  | .steps, .program, c =>
    (c = .boundAboveSteps ∧ ¬ P.bound A L.rows ≤ L.steps) ∨
      (c = .boundAboveLongest ∧ ¬ P.bound A L.rows ≤ longest) ∨
      (c = .roomAboveLimit ∧ RankedProgram P A ∧ ¬ P.queryRoom A L.rows ≤ Room.roomCap) ∨
      (∃ d l D m dim, c = .unitSpanTooLarge d l ∧ P.definitions[d]? = some D ∧
        D.member l = some m ∧ Hnf.amountDim m.ty = some dim ∧
        ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim))
  | .scope, .member d l, c =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      P.ScopeFails A d m.expr (A.member d l) c
  | .ranking, .member d l, c =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      P.RankFails A d m.expr (A.member d l) c
  | .typing, .member d l, c =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧ P.MemberFails A d m c
  | .lengths, .member d l, c =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      ((∃ ns, c = .length ns ∧ Long.FailsAt P A L.rows d m.expr (A.member d l) ns) ∨
        (c = .total ∧ ¬ P.TotalOk A L.rows d m))
  | .scope, .size d m u, c =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ P.ScopeFails A d r.size (A.size d m u) c
  | .ranking, .size d m u, c =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧
      (P.RankFails A d r.size (A.size d m u) c ∨
        (c = .unitRank ∧ ¬ (A.size d m u).rank < A.unitRank d m u))
  | .typing, .size d m u, c =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ P.SizeFails A d t r c
  | .lengths, .size d m u, c =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ ∃ ns, c = .length ns ∧ Long.FailsAt P A L.rows d r.size (A.size d m u) ns
  | _, _, _ => False


/-- The causes are all the ways a premise fails: a premise of the kind does not hold at the spot
exactly when some cause holds there. -/
def FailsComplete : Prop :=
  ∀ P A L k s, ¬ Spot.Holds P A L k s ↔ ∃ c, Spot.Fails P A L k s c

/-! ## Secondary failures -/

/-- The principle of `secondary`, written once. A failure of one kind at a node is secondary exactly
when its rule cannot apply there because a hypothesis that belongs to another kind is false at that
node: the Lean then does not decide the failure of its own kind there, and it fails only because no
rule applies. The judgment is existential: a node with a genuine failure of its own kind that also has a
false hypothesis of another kind is flagged secondary. The kinds own: the scope, the facts of
`Program.NameOk` (a name or a `given` resolves to a member by `memberTy`, a binder index is in range, a
projection's member exists in every definition of its set, an applied definition exists and each
argument is bound to a `given` member, the measure of a unit factor exists and the unit is in the
table) and the shape of the evidence (`Ann.Fits`, in `Program.ScopeOk`); the typing, `Typed.Has` and
`Ty.WF`; the ranking and the lengths, their own relations. The order of the dependencies is scope, then typing, then ranking
and lengths: the scope presupposes no other kind, the typing the scope, the ranking the scope and the
typing, the lengths the scope. The flag is a `Bool`, with no pointer. A fact of the scope is asked of the scope that the walk of `unresolvedName` reaches
(`Program.NameBreaks`), at the same path.

The presuppositions are those of the rows below; every other cause is primary. The last two rows are
by decision (the fact is a clause of the typing that is a cause of its own at the same spot).

| cause | presupposed fact | owned by | node | defined at |
| --- | --- | --- | --- | --- |
| `noType`, `sizeNoType` | the member of a `name` or a `given` exists (`memberTy`) | scope | the node | `Typing.lean` 290, 293; `Static.lean` 49, 50 |
| `noType`, `sizeNoType` | the index of a `binder` is in range | scope | the node | `Typing.lean` 295; `Static.lean` 51 |
| `noType`, `sizeNoType` | a projection's member exists in every definition of its set | scope | the node | `Typing.lean` 300; `Static.lean` 52 |
| `noType`, `sizeNoType` | the applied definition exists and each argument names a `given` member, not that the arguments are distinct | scope | the node | `Typing.lean` 304 to 305, 307; `Static.lean` 53 to 55 |
| `noType`, `sizeNoType` | the measure of a unit factor exists, and the unit is in the table of every definition of its instance | scope | the node | `Typing.lean` 313, 316; `Static.lean` 56 to 58 |
| `rank` | the member of a `given` exists (`memberTy`) | scope | the node | `Ranking.lean` 78; `Static.lean` 49 |
| `rank` | the evidence has the shape of the expression | scope | the node | `Ranking.lean` 39, 45, 49, 55, 61, 69, 79, 86, 94; `Evidence.lean` 77 to 79 |
| `rank` | a typing that its rule asks (a projection of a row, a unit factor of a least type that is an instance or a row, the operand of a list operator a list and its body typed, a keyed operand of a least element type that is an instance or a row) | typing | the node | `Ranking.lean` 56 to 57, 73, 88 to 89, 96 |
| `length` | the member of a `given` exists (`memberTy`), the disjunct of a `given` of `Expr.TotalLocal`, and only where its other disjunct `F * a.length ≤ a.total` does not hold at the node (`F` the frames of the node) | scope | the node | `Lengths.lean` 90 to 93; `Static.lean` 49 |
| `length` | the evidence has the shape of the expression | scope | the node | `Lengths.lean` 146; `Evidence.lean` 77 to 79 |
| `declaredTypeMismatch` | the declared type is well formed (`declaredTypeNotWellFormed`) | typing | the member | `Static.lean` 155; `Typing.lean` 281, 301, 327 |
| `sizeTypeMismatch` | the type of the sizes of the measure is well formed | typing | the unit | `Static.lean` 98 to 101, `Typing.lean` 104 to 107, 281 |

Checked, no presupposition of another kind: `Typed.name`, `Typed.given`, `Typed.project`,
`Typed.apply`, `Typed.unit` ask nothing of the ranking or the lengths, and no rule of `Typed` reads
evidence (`Typing.lean` 278 to 405); `Ranked.name`, `project`, `apply`, `unit` (`hu`) and `keyed` (`hk`)
read only evidence (`Ann` fields and `Annotations`), and `Ranked.binder` reads `ops`, vacuous where
the index is out of range (`Ranking.lean` 44 to 99); `Expr.LongSelf` for a `name`, a `project`, a
`binder` and an `apply` reads evidence only, and for a `given` its premise `memberTy d l = some T` makes
it vacuous where the member is missing (`Lengths.lean` 109 to 117); `TotalLocal` for a `name` reads
evidence only (`Lengths.lean` 89); `Program.TotalOk` reads the member of its own definition and is
vacuous where `memberTy` is `none` (`Static.lean` 262 to 266); the frames are a function with fuel,
no hypothesis (`Static.lean` 244 to 258); `MemberOk` 5 and 6 and `SizeOk` read `Expr.occ` and
`Program.applications`, which a wrong evidence shape can only shorten, so they cannot make a premise
fail that holds (`Static.lean` 161 to 166, 184 to 185); `MemberOk` 1 (other than the mismatch), 7,
`ShapeOk`, `MeasureOk`, `Program.SizeOk` (`sizeNotPositive`, `sizeNotFactorForm`) read declarations of
the typing only (`Static.lean` 153 to 219); the scope, whose `Typed.LeastElem` and `Typed.Least` (`Static.lean` 39, 57) are antecedents that
make a premise vacuous where it does not hold; the size and the steps. -/
def Spot.Secondary (P : Program) (A : Annotations) (L : Limits) :
    Rejection → Spot → Reason → Prop
  | .ranking, .member d l, .rank ns =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      Ranked.SecondaryAt P A ⟨d, []⟩ m.expr (A.member d l) ns
  | .ranking, .size d m u, .rank ns =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ Ranked.SecondaryAt P A ⟨d, []⟩ r.size (A.size d m u) ns
  | .typing, .member d l, .noType ns =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      Typed.SecondaryAt P ⟨d, []⟩ m.expr ns
  | .typing, .size d m u, .sizeNoType ns =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ Typed.SecondaryAt P ⟨d, []⟩ r.size ns
  | .typing, .member d l, .declaredTypeMismatch =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧ ¬ m.ty.WF P d
  | .typing, .size d m u, .sizeTypeMismatch =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ ¬ (P.sizeTy t.measure).WF P d
  | .lengths, .member d l, .length ns =>
    ∃ D m, P.definitions[d]? = some D ∧ D.member l = some m ∧
      Long.SecondaryAt P A L.rows d m.expr (A.member d l) ns
  | .lengths, .size d m u, .length ns =>
    ∃ D t r, P.definitions[d]? = some D ∧ t ∈ D.tables ∧ t.measure = m ∧ r ∈ t.rows ∧
      r.name = u ∧ Long.SecondaryAt P A L.rows d r.size (A.size d m u) ns
  | _, _, _ => False

/-! ## What is reported

`plan` reports every innermost failure of every kind, each flagged primary or secondary, with the
following filter. A program of which the occurrences exceed `largest` (`tooManyOccurrences`,
`tooManyBodyOccurrences`) has more paths than `plan` can list, since a sub-expression occurs at many
paths: of such a program the causes that carry a path in an expression are not reported, and every
other cause is, the size causes `tooManyOccurrences`, `tooManyBodyOccurrences`, `tooManyDefinitions`,
`tooManyMeasures`, `tooManyMembers` and `tooManyRows` among them. -/

/-- The cause carries the path of a sub-expression of an expression of a member or of the size of a
unit, and is filtered for a program with too many occurrences: the twelve constructors `annotationShape`,
`unresolvedName`, `unknownDefinition`, `duplicateArgument`, `argumentNotGiven`, `applicationOpen`,
`rank`, `noType`, `sizeNoType`, `length`, and the size causes `tooManyOperands` and `lengthTooLong`,
which carry a definition, a root and a path. Every other constructor carries no path (`tooManyMembers`
and `tooManyRows` carry a definition and a table index) and is reported for every program that has it. -/
def Reason.InExpression : Reason → Prop
  | .annotationShape _ => True
  | .unresolvedName _ => True
  | .unknownDefinition _ => True
  | .duplicateArgument _ => True
  | .argumentNotGiven _ => True
  | .applicationOpen _ => True
  | .rank _ => True
  | .noType _ => True
  | .sizeNoType _ => True
  | .length _ => True
  | .tooManyOperands .. => True
  | .lengthTooLong .. => True
  | _ => False

/-- The cause is found by a walk over the parts of an expression alone, without its evidence: the
causes `unresolvedName`, `unknownDefinition`, `duplicateArgument`, `argumentNotGiven`, `noType` and
`sizeNoType`; and the causes `declaredTypeMismatch` and `sizeTypeMismatch`, which are decided by typing
the expression, and the typing of an expression walks its tree; and `rank`, whose flag asks the typer
for the types of the operands that a rule of the ranking needs, which are expressions of the same tree
(the walk of the ranking itself follows the evidence). An expression is a tree whose sub-expressions may be shared, so the paths of such a walk
are as many as its tree has nodes, which the occurrences of a program count only through its evidence:
an expression of 2^64 leaves with the evidence `Ann.node 0 0 0 0 []` has one occurrence. The causes of
a walk over the expression and its evidence together (`annotationShape`, `applicationOpen`, `rank`,
`length`) are as many as the evidence has nodes, which `TooManyOccurrences` bounds. -/
def Reason.WalksExpression : Reason → Prop
  | .unresolvedName _ => True
  | .unknownDefinition _ => True
  | .duplicateArgument _ => True
  | .argumentNotGiven _ => True
  | .noType _ => True
  | .sizeNoType _ => True
  | .declaredTypeMismatch => True
  | .sizeTypeMismatch => True
  | .rank _ => True
  | _ => False

/-- The evidence of the expression at a spot has its shape (`Ann.Fits`): then the expression has as
many nodes as its evidence, and the paths of a walk over the expression alone are the occurrences. A
spot that is no expression has nothing to fit. -/
def Spot.RootFits (P : Program) (A : Annotations) : Spot → Prop
  | .member d l => ∀ D m, P.definitions[d]? = some D → D.member l = some m →
      Ann.Fits (A.member d l) m.expr
  | .size d m u => ∀ D t r, P.definitions[d]? = some D → t ∈ D.tables → t.measure = m →
      r ∈ t.rows → r.name = u → Ann.Fits (A.size d m u) r.size
  | _ => True

/-- The program has more occurrences than `largest`: of expressions and scopes, or of list operators
with a body. -/
def Program.TooManyOccurrences (P : Program) (A : Annotations) : Prop :=
  P.TooLargeFails A .tooManyOccurrences ∨ P.TooLargeFails A .tooManyBodyOccurrences

/-- A rejection: where it is, the kind of premise, the cause, and whether it is secondary. -/
structure Report where
  spot : Spot
  kind : Rejection
  reason : Reason
  secondary : Bool

/-- The reports of a program that is not planned: every cause that holds at a spot for a kind,
except the causes in an expression of a program that has too many occurrences, and the causes of a walk
over an expression alone (`Reason.WalksExpression`) at a spot whose evidence does not fit it, each flagged exactly
by `Spot.Secondary`. -/
def Reports (P : Program) (A : Annotations) (L : Limits) : Set Report :=
  {r | Spot.Fails P A L r.kind r.spot r.reason ∧
    (r.reason.InExpression → ¬ P.TooManyOccurrences A) ∧
    (r.reason.WalksExpression → Spot.RootFits P A r.spot) ∧
    (r.secondary = true ↔ Spot.Secondary P A L r.kind r.spot r.reason)}

/-- Planning and its reports agree: a program is planned exactly when it has no report. -/
def ReportsComplete : Prop :=
  ∀ P A L, Planned P A L ↔ Reports P A L = ∅

/-- A program that is not planned has a report that is primary: the first failing node in the order of
the kinds of `Spot.Secondary`, scope, typing, then ranking and lengths, is not secondary. -/
def ReportsPrimary : Prop :=
  ∀ P A L, ¬ Planned P A L → ∃ r ∈ Reports P A L, r.secondary = false

/-- Every innermost failure is reported, with its secondary flag, unless it is in an expression of a
program with too many occurrences. -/
def ReportsExact : Prop :=
  ∀ P A L k s c, Spot.Fails P A L k s c → (c.InExpression → ¬ P.TooManyOccurrences A) →
    (c.WalksExpression → Spot.RootFits P A s) →
    ∃ r ∈ Reports P A L, r.spot = s ∧ r.kind = k ∧ r.reason = c

end Lemma.Ir
