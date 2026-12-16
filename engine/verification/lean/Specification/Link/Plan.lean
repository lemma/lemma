module
public import Specification.Link.Answering
public import Specification.Link.Typing

/-! `plan` decomposed into the decisions of the Rust.

`plan.plan` is the reports of the premises that fail, and the premises are decided by functions of
the Rust that return a `Bool`. Each of them is stated as `Decide.<name>`: for Rust data that stand
for the Lean data (`PlanInputs`), the function returns `ok b` (it ends and does not panic) with
`b = true ↔` the Lean proposition. `Produce.<name>` are the functions that make the occurrences
and the applications that some decisions take. `Decide.reports` is the assembly (every reason of every
kind at every spot, each report once), and `plan_of_reports` is that `PlanRefines` follows from it, with
`ReportsComplete` (`Proofs.ReportsComplete`). `PrincipalTypes` is the theorem of the Lean that the
Rust relies on when it decides `Typed` by the least type. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The input relation used by planner components shared with request admission. -/
abbrev PlanRelation := ir.program.Program → ir.annotations.Annotations → Program → Annotations → Prop

/-- A function that returns a `Bool` decides a proposition. -/
def Decides (r : Result Bool) (p : Prop) : Prop := ∃ b, r = .ok b ∧ (b = true ↔ p)

/-- The Rust data of a plan stand for a program and its annotations, which are representable. -/
def PlanInputs (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) : Prop :=
  ProgramRep rp P ∧ WfProgram rp ∧ AnnRep ra P A ∧ WfAnnotations ra ∧ P.Representable ∧
    Annotations.Representable P A

/-! ## The evidence and the scopes of the Rust -/

/-- An annotation of the Rust: a node, or the default tree. -/
def AnnRefRep (ra : ir.annotations.Annotations) : plan.AnnRef → Ann → Prop
  | .Default, a => a = default
  | .Node i, a => AnnTreeRep ra.nodes.val i.val a

/-- The greatest count of the Rust (`plan::bound::CAP`, `2^100`, above every `usize`): the frames,
the totals and the bound are saturated at it. -/
def planCap : Nat := 2 ^ 100

/-- An occurrence (`Expr × Nat × Bool × Ann`): the expression, the frames (saturated at the greatest
count of the Rust), whether it is in the body of a list operator, and its evidence. -/
def OccurrenceRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (o : plan.occurrences.Occurrence) (x : Expr × Nat × Bool × Ann) : Prop :=
  ExprRep rp.exprs.nodes.val o.expr.val x.1 ∧ o.frames.val = Nat.min x.2.1 planCap ∧
    o.in_body = x.2.2.1 ∧
    AnnRefRep ra o.ann x.2.2.2

/-- An application of a program: the definition it occurs in, the definition applied, the
arguments, whether it is in the body of a list operator, and its evidence. -/
def ApplicationRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (a : plan.occurrences.Application) (x : Nat × Nat × List (Nat × Expr) × Bool × Ann) : Prop :=
  NatRep a.definition x.1 ∧ NatRep a.applied x.2.1 ∧
    (∃ n, ExprRep rp.exprs.nodes.val a.expr.val (.apply x.2.1 n x.2.2.1)) ∧
    a.in_body = x.2.2.2.1 ∧ AnnRefRep ra a.ann x.2.2.2.2

/-- A scope of the typer: the definition and the types of the binders, the nearest first. -/
def ScopeRep (s : plan.typing.Scope) (Γ : Scope) : Prop :=
  NatRep s.definition Γ.definition ∧ List.Forall₂ TyRep s.binders.val Γ.binders

/-! ## The occurrences and applications

The expressions that the Rust walks are expressions of the program (`Program.HasExpr`): the parts
of an expression of the program are fewer than `2^32` (`Expr.Counted`), which a node of the table
that no member reaches does not need to be (a `choose` with `2^63` branches has `2^64 + 1` parts,
more than a `Vec` of the Rust holds). -/

def Produce.occurrences (I : PlanRelation := PlanInputs) : Prop :=
  ∀ rp ra P A (frames : U128) (expr : Usize) (a : plan.AnnRef) (F : Nat) (e : Expr) (x : Ann),
    I rp ra P A → P.HasExpr e → frames.val = Nat.min F planCap →
    ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x →
    ∃ v, plan.occurrences.occurrences rp ra frames expr a = .ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (Expr.occ F x e)

def Produce.definitionOccurrences (I : PlanRelation := PlanInputs) : Prop :=
  ∀ rp ra P A (d : Usize) (frames : U128) (F dl : Nat) (D : Definition),
    I rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    frames.val = Nat.min F planCap →
    ∃ v, plan.occurrences.definition_occurrences rp ra d frames = .ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (D.occs A dl F)

def Produce.applications (I : PlanRelation := PlanInputs) : Prop :=
  ∀ rp ra P A, I rp ra P A →
    ∃ v, plan.occurrences.applications rp ra = .ok v ∧
      List.Forall₂ (ApplicationRep rp ra) v.val (P.applications A)

/-! ## Scope -/

def Decide.fits : Prop :=
  ∀ rp ra P A (expr : Usize) (a : plan.AnnRef) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → P.HasExpr e → ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x →
    Decides (plan.scope.fits rp ra expr a) (Ann.Fits x e)

/-- `resolves` walks the tree of the expression, which a `Vec` of the Rust holds when the expression
has an evidence of its shape: the planner calls it after `fits`. -/
def Decide.resolves : Prop :=
  ∀ rp ra P A (d expr : Usize) (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → NatRep d dl → dl < P.definitions.length →
    ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x → Ann.Fits x e →
    Decides (plan.scope.resolves rp d expr) (P.Resolves ⟨dl, []⟩ e)

/-- The decisions of `Program.Sealed`, one for each definition of the program. -/
def SealedRep (s : List Bool) (P : Program) (A : Annotations) : Prop :=
  s.length = P.definitions.length ∧ ∀ f b, s[f]? = some b → (b = true ↔ P.Sealed A f)

def Decide.scopeOk : Prop :=
  ∀ rp ra P A (sealed : Slice Bool) (d expr : Usize) (a : plan.AnnRef)
    (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → SealedRep sealed.val P A → P.HasExpr e → NatRep d dl →
    dl < P.definitions.length → ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x →
    List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ 0 x e) →
    Decides (plan.scope.scope_ok rp ra sealed d expr a occs) (P.ScopeOk A dl e x)

def Decide.namesDistinct : Prop :=
  ∀ rp ra P A (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (D : Definition),
    PlanInputs rp ra P A → P.definitions[dl]? = some D →
    List.Forall₂ (OccurrenceRep rp ra) occs.val (D.occs A dl 0) →
    Decides (plan.scope.names_distinct rp occs) (D.names A dl).Nodup

def Decide.acyclic : Prop :=
  ∀ rp ra P A (apps : Slice plan.occurrences.Application),
    PlanInputs rp ra P A →
    List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A) →
    Decides (plan.scope.acyclic rp apps) (P.Acyclic A)

/-! ## Ranking -/

/-- The annotations of the Rust stand for those of the Lean at every member and every unit, not
only at those of the program (`AnnRep`): a spot with no entry has the default tree and the rank
zero. `Ranked` reads `A.member d l` at the member that a name, a projection, an application or a
key names, and `A.unitRank d m u` at the unit of a factor, wherever these are: at a name with no
member, a factor whose instance is a row and whose definition has no such unit, or a key with no
member, `AnnRep` says nothing of `A`, while the Rust reads its entries. -/
def AnnRepAll (ra : ir.annotations.Annotations) (A : Annotations) : Prop :=
  (∀ d l, TreeRep ra.nodes.val (memberRoot ra d l) (A.member d l)) ∧
    ∀ d m u, match unitRankOf ra d m u with
      | some r => WordRep r (A.unitRank d m u)
      | none => A.unitRank d m u = 0

/-- `ranked` walks the tree of the expression, as `resolves` does (`Decide.leastType` has the same
premise on the tree, which the typer needs of the operands that it types). -/
def Decide.ranked : Prop :=
  ∀ rp ra P A (d expr : Usize) (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → AnnRepAll ra A → NatRep d dl → ExprRep rp.exprs.nodes.val expr.val e →
    AnnRefRep ra a x → (∃ t : Ann, Ann.Fits t e ∧ t.size < nameLimit) →
    Decides (plan.ranking.ranked rp ra d expr a) (Ranked P A ⟨dl, []⟩ [] e x)

/-! ## Typing -/

/-- Every typed expression has a least type: the theorem of the Lean that `least_type` and
`typed_as` rely on (`Typing.PrincipalTypes`). It needs the premise that the declared types of the
program and the binders of the scope are well formed (`Program.DeclWF`, `Scope.WF`): without it it
fails for declared types with an empty set of definitions. -/
def PrincipalTypes : Prop := Typing.PrincipalTypes

/-- `least_type` ends, and is the least type. The expression unfolds to a tree of fewer than `2^32`
positions (the evidence of a spot that passed scope fits it, `Ann.Fits`), and the scope has fewer than
`2^32` binders: the tables of the typer (its scopes, the rows of its memo, its stack) hold at most one
entry for each position, so no `Vec` of the Rust is full. -/
def Decide.leastType : Prop :=
  ∀ rp ra P A (s : plan.typing.Scope) (expr : Usize) (Γ : Scope) (e : Expr),
    PlanInputs rp ra P A → Γ.WF P → ScopeRep s Γ →
    ExprRep rp.exprs.nodes.val expr.val e →
    (∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit) → Γ.binders.length < nameLimit →
    ∃ o, plan.typing.least_type rp s expr = .ok o ∧
      match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
      | none => ∀ T, ¬ Typed P Γ e T

def Decide.typedAs : Prop :=
  ∀ rp ra P A (s : plan.typing.Scope) (expr : Usize) (ty : ir.syntax.Ty) (Γ : Scope) (e : Expr)
    (T : Ty),
    PlanInputs rp ra P A → Γ.WF P → ScopeRep s Γ →
    ExprRep rp.exprs.nodes.val expr.val e → TyRep ty T →
    (∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit) → Γ.binders.length < nameLimit →
    Decides (plan.typing.typed_as rp s expr ty) (Typed P Γ e T)

/-! ### The pieces of the typer (`Specification/Link/Typing.lean`)

`Decide.elemWf`, `Decide.opType` and `Decide.combDim` are the decisions of `types.rs` and
`measures.rs` that `forms.rs` uses; `Typer.Combine`, `Typer.ListBase` and `Typer.Check` are the Rust
`combine`, `list_base` and `check` against `Typing.comb`, `Typing.listBase` and `Typing.check`; the
machine (`Typer::least`) is `Decide.leastType` and `Decide.typedAs`. -/

/-- The scope id `id` of a typer stands for the binders `bs`, the nearest first (0 has none). -/
inductive ScopeIdRep (nodes : List plan.typing.ScopeNode) : Nat → List Ty → Prop where
  | nil : ScopeIdRep nodes 0 []
  | cons {id : Nat} {n : plan.typing.ScopeNode} {T : Ty} {bs : List Ty} (hid : 0 < id)
      (h : nodes[id - 1]? = some n) (ht : TyRep n.ty T) (hr : ScopeIdRep nodes n.parent.val bs) :
      ScopeIdRep nodes id (T :: bs)

/-- What `powType` reads of an operand: its literal value, if it is a number literal. -/
def LitRep : plan.types.Literal → Option ℚ → Prop
  | .NotLiteral, l => l = none
  | .Whole k, l => ∃ q : ℚ, l = some q ∧ q.den = 1 ∧ q.num = k.val ∧ k.val.natAbs < 2 ^ 64
  | .Huge, l => ∃ q : ℚ, l = some q ∧ q.den = 1 ∧ 2 ^ 64 ≤ q.num.natAbs
  | .Fraction, l => ∃ q : ℚ, l = some q ∧ q.den ≠ 1

def Decide.elemWf : Prop :=
  ∀ rp ra P A (d : Usize) (e : ir.syntax.Elem) (dl : Nat) (E : Elem),
    PlanInputs rp ra P A → NatRep d dl → ElemRep e E →
    Decides (plan.types.elem_wf rp d e) (E.WF P dl)

/-- `op_type` is `opType`, but for a dimension with an exponent that no `i64` holds, which no well
formed type has: the Rust gives none. -/
def Decide.opType : Prop :=
  Platform64 → ∀ (op : ir.syntax.Op) (elems : Slice ir.syntax.Elem) (lits : Slice plan.types.Literal)
    (Es : List Elem) (ls : List (Option ℚ)),
    List.Forall₂ ElemRep elems.val Es → List.Forall₂ LitRep lits.val ls → Es.length = ls.length →
    ∃ o, plan.types.op_type op elems lits = .ok o ∧
      match o with
      | some e => ∃ E, ElemRep e E ∧ Lemma.Ir.opType (opIr op) (Es.zip ls) = some E
      | none => Lemma.Ir.opType (opIr op) (Es.zip ls) = none ∨
          ∀ E, Lemma.Ir.opType (opIr op) (Es.zip ls) = some E → ∃ d, E = .measure (.dimension d) ∧ ¬ d.Fits64

def Decide.combDim : Prop :=
  ∀ rp ra P A (fs : Slice (Usize × I64)) (fl : List (Nat × Int)),
    PlanInputs rp ra P A →
    List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fs.val fl →
    ∃ o, plan.measures.comb_dim rp fs = .ok o ∧
      match o with
      | some v => DimRep v (P.combDim fl)
      | none => ¬ (P.combDim fl).Fits64

/-- `Typer::combine` is `Typing.comb`, for the least types `ks` of the parts (as many as the parts). -/
def Typer.Combine : Prop :=
  ∀ rp ra P A (self : plan.typing.Typer) (expr scope : Usize) (e : Expr)
    (kids : Slice ir.syntax.Ty) (ks : List Ty) (D : Nat) (bs : List Ty),
    PlanInputs rp ra P A → ExprRep rp.exprs.nodes.val expr.val e → NatRep self.definition D →
    ScopeIdRep self.scopes.val scope.val bs → List.Forall₂ TyRep kids.val ks →
    ks.length = e.parts.length →
    ∃ o, plan.typing.forms.Typer.combine self rp expr scope kids = .ok o ∧
      match o with
      | some t => ∃ T, TyRep t T ∧ Typing.comb P ⟨D, bs⟩ e ks = some T
      | none => Typing.comb P ⟨D, bs⟩ e ks = none

def Typer.ListBase : Prop :=
  ∀ rp ra P A (self : plan.typing.Typer) (t : ir.syntax.Ty) (T : Ty) (D : Nat),
    PlanInputs rp ra P A → NatRep self.definition D → TyRep t T →
    ∃ o, plan.typing.Typer.list_base self rp t = .ok o ∧
      match o with
      | some e => ∃ E, ElemRep e E ∧ Typing.listBase P D T = some E
      | none => Typing.listBase P D T = none

def Typer.Check : Prop :=
  ∀ rp ra P A (self : plan.typing.Typer) (h w : ir.syntax.Ty) (H W : Ty) (D : Nat),
    PlanInputs rp ra P A → NatRep self.definition D → TyRep h H → TyRep w W →
    Decides (plan.typing.Typer.check self rp h w) (Typing.check P D H W)

def Decide.tySub : Prop :=
  ∀ (a b : ir.syntax.Ty) (T U : Ty), TyRep a T → TyRep b U →
    Decides (plan.types.ty_sub a b) (Ty.Sub T U)

def Decide.tyWf : Prop :=
  ∀ rp ra P A (d : Usize) (t : ir.syntax.Ty) (dl : Nat) (T : Ty),
    PlanInputs rp ra P A → NatRep d dl → TyRep t T →
    Decides (plan.types.ty_wf rp d t) (T.WF P dl)

/-- The dimension of a measure: the Rust gives it when its exponents are `i64`, and none otherwise.
Of a program that is representable the exponents are. -/
def Decide.dim : Prop :=
  ∀ rp ra P A (m : Usize) (ml : Nat),
    PlanInputs rp ra P A → NatRep m ml →
    ∃ o, plan.measures.dim rp m = .ok o ∧
      match o with
      | some v => DimRep v (P.dim ml)
      | none => ¬ (P.dim ml).Fits64

def Decide.measureOk : Prop :=
  ∀ rp ra P A (i : Usize) (il : Nat),
    PlanInputs rp ra P A → NatRep i il → Decides (plan.measures.measure_ok rp i) (P.MeasureOk il)

def Decide.shapeOk : Prop :=
  ∀ rp ra P A (d : Usize) (dl : Nat),
    PlanInputs rp ra P A → NatRep d dl →
    Decides (plan.measures.shape_ok rp d) (∀ D, P.definitions[dl]? = some D → P.ShapeOk D)

def Decide.programRootOk : Prop :=
  ∀ rp ra P A, PlanInputs rp ra P A →
    Decides (plan.premises.program_root_ok rp) (P.root < P.definitions.length)

def Decide.memberOk : Prop :=
  ∀ rp ra P A (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
    PlanInputs rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    D.members[mi.val]? = some m → (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nameLimit) →
    Decides (plan.premises.member_ok rp ra d mi) (P.MemberOk A dl m)

def Decide.sizeOk : Prop :=
  ∀ rp ra P A (d table row : Usize) (dl : Nat) (D : Definition) (t : Table) (r : UnitRow),
    PlanInputs rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    D.tables[table.val]? = some t → t.rows[row.val]? = some r →
    (∃ a : Ann, Ann.Fits a r.size ∧ a.size < nameLimit) →
    Decides (plan.premises.size_ok rp ra d table row) (P.SizeOk A dl t r)

/-! ## Lengths and the bound -/

/-- The data of `Lengths`: the program, the annotations, the applications and the rows. -/
def LengthsRep (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat) : Prop :=
  lens.program = rp ∧ lens.annotations = ra ∧
    List.Forall₂ (ApplicationRep rp ra) lens.apps.val (P.applications A) ∧ NatRep lens.rows N

/-- The members that an expression names exist (`NameOk` of the scope, but for the scope of the
binders): the member of a `given` or a name in the definition `d`, of a projection in every
definition it names, and of every argument in the definition applied. The evidence is looked up by
member (`Annotations.member`), and `AnnRep` constrains it at the members of the program only. -/
def _root_.Lemma.Ir.Program.MembersOf (P : Program) (d : Nat) : Expr → Prop
  | .given l _ => (P.memberTy d l).isSome
  | .name l => (P.memberTy d l).isSome
  | .project _ l s _ => ∀ d' ∈ s, (P.memberTy d' l).isSome
  | .apply f _ args =>
    f < P.definitions.length ∧ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).isSome
  | _ => True

/-- The members that every expression of the occurrences of `e` names exist. -/
def _root_.Lemma.Ir.Program.OccMembers (P : Program) (d : Nat) (x : Ann) (e : Expr) : Prop :=
  ∀ o ∈ Expr.occ 0 x e, P.MembersOf d o.1

/-- The members that every subexpression of `e` names exist (the parts of the parts of `e`, and `e`
itself): the expressions that the walk of `Long` reaches. -/
def _root_.Lemma.Ir.Program.SubMembers (P : Program) (d : Nat) (e : Expr) : Prop :=
  ∀ u, u.Sub e → P.MembersOf d u

/-- `Long` of the Rust is `Long` of the Lean for an expression whose names resolve (`SubMembers`:
the planner gets it from the typing of the member or of the size), with the
frames saturated. -/
def Decide.long : Prop :=
  ∀ rp ra P A (lens : plan.lengths.Lengths) (N : Nat) (d expr : Usize) (frames : U128)
    (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → P.HasExpr e → LengthsRep lens rp ra P A N → NatRep d dl →
    frames.val = Nat.min (P.framesOf A N dl) planCap → ExprRep rp.exprs.nodes.val expr.val e →
    AnnRefRep ra a x → P.SubMembers dl e →
    Decides (plan.lengths.Lengths.long lens d frames expr a)
      (Long P A N dl (P.framesOf A N dl) false [] e x)

def Decide.totalOk : Prop :=
  ∀ rp ra P A (lens : plan.lengths.Lengths) (N : Nat) (d mi : Usize) (dl : Nat) (D : Definition)
    (m : MemberDecl),
    PlanInputs rp ra P A → LengthsRep lens rp ra P A N → NatRep d dl →
    P.definitions[dl]? = some D → D.members[mi.val]? = some m →
    Decides (plan.lengths.Lengths.total_ok lens d mi) (P.TotalOk A N dl m)

/-- The frames of every definition, saturated at the greatest count of the Rust (`2^100`).
`request_rows` says, of each definition, whether a request makes instances of it
(`RequestRows`). -/
def Decide.framesOfAll (I : PlanRelation := PlanInputs) : Prop :=
  ∀ rp ra P A (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (rows : Slice Bool) (n : Usize) (N : Nat),
    I rp ra P A → NatRep n N →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx →
    List.Forall₂ (fun (b : Bool) (d : Nat) => b = true ↔ P.RequestRows A d) rows.val
      (List.range P.definitions.length) →
    ∃ v, plan.lengths.frames_of_all rp occs rows n = .ok v ∧
      List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A N d) planCap)
        v.val (List.range P.definitions.length)

/-- The bound, saturated at the greatest count of the Rust (`2^100`). -/
def Decide.programBound : Prop :=
  ∀ rp ra P A (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (N : Nat),
    PlanInputs rp ra P A →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx →
    List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A N d) planCap)
      frames.val (List.range P.definitions.length) →
    ∃ b, plan.bound.program_bound rp occs frames = .ok b ∧
      b.val = Nat.min (P.bound A N) planCap

def Decide.tooLarge : Prop :=
  ∀ rp ra P A (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)),
    PlanInputs rp ra P A →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx →
    Decides (plan.bound.too_large rp ra occs) (TooLarge P A)

def Decide.stepsHold : Prop :=
  ∀ (b : U128) (rl : plan.reports.Limits) (L : Limits) (B : Nat),
    LimitsRep rl L → b.val = Nat.min B planCap →
    Decides (plan.bound.steps_hold b rl) (B ≤ L.steps ∧ B ≤ longest)

/-! ## The reports -/

/-- `Facts::new` succeeds, its applications are those of the program, it decides `Program.Sealed` of
every definition, `request_rows` decides `RequestRows`, and `member_ok_with` with them decides
`MemberOk`. -/
def Decide.facts : Prop :=
  ∀ rp ra P A, PlanInputs rp ra P A →
    ∃ F : plan.premises.Facts, plan.premises.Facts.new rp ra = .ok F ∧
      List.Forall₂ (ApplicationRep rp ra) F.applications.val (P.applications A) ∧
      SealedRep F.sealed.val P A ∧
      (∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
        Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl)) ∧
      (∀ (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
        NatRep d dl → P.definitions[dl]? = some D → D.members[mi.val]? = some m →
        (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nameLimit) →
        Decides (plan.premises.member_ok_with rp ra F d mi) (P.MemberOk A dl m))

/-- Every decision of the Rust. -/
def Decisions : Prop :=
  Produce.occurrences ∧ Produce.definitionOccurrences ∧ Produce.applications ∧ Decide.fits ∧
  Decide.resolves ∧ Decide.scopeOk ∧ Decide.namesDistinct ∧ Decide.acyclic ∧ Decide.ranked ∧
  Decide.leastType ∧ Decide.typedAs ∧ Decide.tySub ∧ Decide.tyWf ∧ Decide.dim ∧
  Decide.measureOk ∧ Decide.shapeOk ∧ Decide.programRootOk ∧ Decide.memberOk ∧ Decide.sizeOk ∧
  Decide.long ∧ Decide.totalOk ∧ Decide.framesOfAll ∧ Decide.programBound ∧ Decide.tooLarge ∧
  Decide.stepsHold ∧ Decide.facts

/-- `plan.reports` ends and gives the reports of the Lean exactly: every report of the Rust stands
for a report of `Reports P A L`, every report of `Reports P A L` is stood for by a report of the Rust,
and no two reports of the Rust stand for the same report. -/
def Decide.reports : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∃ rs, plan.reports d.program d.annotations d.limits = .ok rs ∧
      (∀ r ∈ rs.val, ∃ x ∈ Reports P A L, ReportRep r x) ∧
      (∀ x ∈ Reports P A L, ∃ r ∈ rs.val, ReportRep r x) ∧
      rs.val.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)

theorem forall₂_choose {α β : Type} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) → ∃ bs, List.Forall₂ R l bs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨bs, hbs⟩ := forall₂_choose l (fun a' ha' => h a' (by simp [ha']))
    exact ⟨b :: bs, .cons hb hbs⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {xs : List β}
    (h : List.Forall₂ R l xs) {a : α} (ha : a ∈ l) : ∃ x ∈ xs, R a x := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨x, hx, hr'⟩ := ih ha'
      exact ⟨x, by simp [hx], hr'⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {xs : List β}
    (h : List.Forall₂ R l xs) {x : β} (hx : x ∈ xs) : ∃ a ∈ l, R a x := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨a, ha, hr'⟩ := ih hx'
      exact ⟨a, by simp [ha], hr'⟩

/-- Reports of the Rust that stand for no report twice stand for a list without repeats. -/
theorem forall₂_nodup {rs : List plan.reports.Report} {xs : List Report}
    (h : List.Forall₂ ReportRep rs xs)
    (hp : rs.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hr hrest ih =>
    rename_i r x rs' xs'
    rw [List.pairwise_cons] at hp
    refine List.nodup_cons.mpr ⟨fun hx => ?_, ih hp.2⟩
    obtain ⟨r', hr', hrr'⟩ := forall₂_mem_right hrest hx
    exact hp.1 r' hr' x hr hrr'

/-- `plan.plan` is `Ok` when there are no reports and `Err` of them otherwise, so `PlanRefines`
follows from the reports with `ReportsComplete`. -/
theorem plan_of_reports (h : Decide.reports) (hc : ReportsComplete) : PlanRefines := by
  classical
  intro d P A L hrep hP hA hL
  obtain ⟨v, hv, h1, h2, h3⟩ := h d P A L hrep hP hA hL
  obtain ⟨xs0, hxs0⟩ := forall₂_choose v.val (fun r hr => by
    obtain ⟨x, -, hx⟩ := h1 r hr
    exact ⟨x, hx⟩)
  have hnd : ∀ xs, List.Forall₂ ReportRep v.val xs → xs.Nodup :=
    fun xs hxs => forall₂_nodup hxs h3
  have hmem : ∀ xs, List.Forall₂ ReportRep v.val xs → ∀ x, x ∈ xs ↔ x ∈ Reports P A L := by
    intro xs hxs x
    constructor
    · intro hx
      obtain ⟨r, hr, hrx⟩ := forall₂_mem_right hxs hx
      obtain ⟨x', hx', hrx'⟩ := h1 r hr
      rw [ReportRep.unique hrx hrx']
      exact hx'
    · intro hx
      obtain ⟨r, hr, hrx⟩ := h2 x hx
      obtain ⟨y, hy, hry⟩ := forall₂_mem_left hxs hr
      rw [ReportRep.unique hrx hry]
      exact hy
  have hlen : v.val.length = xs0.length := hxs0.length_eq
  by_cases he : xs0 = []
  · subst he
    have hnil : v.val = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    have hp : plan.plan d.program d.annotations d.limits = .ok (core.result.Result.Ok ()) := by
      unfold plan.plan
      rw [hv]
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hnil]
    have hR : Reports P A L = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact absurd ((hmem [] hxs0 x).mpr hx) (by simp)
    exact ⟨_, hp, (hc P A L).mpr hR, hR⟩
  · have hne : v.val ≠ [] := fun h0 => he (List.length_eq_zero_iff.mp (by simpa [h0] using hlen.symm))
    have hp : plan.plan d.program d.annotations d.limits = .ok (core.result.Result.Err v) := by
      unfold plan.plan
      rw [hv]
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hne]
    refine ⟨_, hp, ?_⟩
    show ¬ Planned P A L ∧ _
    refine ⟨?_, ⟨xs0, hxs0⟩, fun xs hxs' => ⟨hnd xs hxs', fun h0 => hne (List.length_eq_zero_iff.mp (by simpa [h0] using hxs'.length_eq)), hmem xs hxs'⟩⟩
    intro hpl
    have hR := (hc P A L).mp hpl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs0 he
    have : x ∈ Reports P A L := (hmem xs0 hxs0 x).mp hx
    rw [hR] at this
    exact this

end Lemma.Link
