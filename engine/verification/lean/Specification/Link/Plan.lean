module
public import Specification.Link.Answering
public import Specification.Link.Typing
public import Specification.Ir.WalkGrowth

/-! `plan` decomposed into the decisions of the Rust.

`plan.plan` is the room of the program and the reports of the premises that fail, and the premises are decided by functions of
the Rust that return a `Bool`. Each of them is stated as `Decide.<name>`: for Rust data that stand
for the Lean data (`PlanInputs`), the function returns `ok b` (it ends and does not panic) with
`b = true ↔` the Lean proposition. `Produce.<name>` are the functions that make the occurrences
and the applications that some decisions take. `Decide.reports` is the assembly (every reason of every
kind at every spot, each report once), and `plan_of_reports` is that `PlanRefines` follows from it, with
`ReportsComplete` (`Proofs/Reports`). `PrincipalTypes` is the theorem of the Lean that the
Rust relies on when it decides `Typed` by the least type. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A function that returns a `Bool` decides a proposition. -/
def Decides (r : Result Bool) (p : Prop) : Prop := ∃ b, r = .ok b ∧ (b = true ↔ p)

/-- The Rust data of a plan stand for a program and its annotations, which the machine has room for. -/
def PlanInputs (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) : Prop :=
  ProgramRep rp P ∧ WfProgram rp ∧ AnnRep ra P A ∧ WfAnnotations ra ∧ P.Fits ∧
    Annotations.Fits P A ∧ DataRoom rp ra

/-! ## The evidence and the scopes of the Rust -/

/-- An annotation of the Rust: a node, or the default tree. -/
def RawAnnRefRep (ra : ir.annotations.Annotations) : plan.AnnRef → Ann → Prop
  | .Default, a => a = default
  | .Node i, a => AnnTreeRep ra.nodes.val i.val a

/-- A reference reached by the planner after the expanded occurrence check.
Repeated uses of a shared node each contribute their full subtree. -/
def AnnRefRep (ra : ir.annotations.Annotations) : plan.AnnRef → Ann → Prop
  | .Default, a => a = default
  | .Node i, a => AnnTreeRep ra.nodes.val i.val a ∧ a.size < nodeLimit

/-- An occurrence (`Expr × Bool × Ann`): the expression, whether it is in the body of a list
operator, and its evidence. -/
def OccurrenceRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (o : plan.occurrences.Occurrence) (x : Expr × Bool × Ann) : Prop :=
  ExprRep rp.exprs.nodes.val o.expr.val x.1 ∧ o.in_body = x.2.1 ∧ AnnRefRep ra o.ann x.2.2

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

def Produce.occurrences : Prop :=
  ∀ rp ra P A (expr : Usize) (a : plan.AnnRef) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → P.HasExpr e →
    ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x →
    ∃ v, plan.occurrences.occurrences rp ra expr a = .ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (Expr.occ x e)

/-- The shared walk records the precise extent of each declaration. -/
def DefinitionWalkRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (A : Annotations) (v : plan.occurrences.DefinitionWalk) (p : Definition × Nat) : Prop :=
  List.Forall₂ (OccurrenceRep rp ra) v.entries.val (p.1.occs A p.2) ∧
  Execution.RootEnds (p.1.rootsOf A p.2) (v.roots.val.map fun root => root.«end».val)

def CheckedWalkRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (A : Annotations) (v : plan.occurrences.CheckedWalk) (p : Definition × Nat) : Prop :=
  DefinitionWalkRep rp ra A v.walk p ∧ v.count.val = (p.1.names A p.2).length ∧
    (v.distinct = true ↔ (p.1.names A p.2).Nodup)

/-- Shared planning data preserve declaration order, first matches and
the complete walk for each definition. -/
structure ReportIndexes (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (sh : plan.Shared) : Prop where
  members : KeyTableRep sh.members (onTwo (memberAt rp))
  roots : KeyTableRep sh.roots (onTwo (memberAnnAt ra))
  walks : List.Forall₂ (CheckedWalkRep rp ra A) sh.occs.val P.definitions.zipIdx

def Produce.definitionOccurrences : Prop :=
  ∀ rp ra P A (d : Usize) (dl : Nat) (D : Definition),
    PlanInputs rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    ∃ v : plan.occurrences.DefinitionWalk,
      plan.occurrences.definition_occurrences rp ra d = .ok v.entries ∧
      DefinitionWalkRep rp ra A v (D,dl) ∧
      ∀ idx, eval.context.member_ann_table ra = .ok idx →
        plan.occurrences.indexed_occurrences
          plan.occurrences.Direct.Insts.Lemma_irPlanOccurrencesRootBuffer rp ra d idx
          (alloc.vec.Vec.new _) () = .ok (.Ok v,())

def Produce.applications : Prop :=
  ∀ rp ra P A, PlanInputs rp ra P A →
    ∃ v, plan.occurrences.applications rp ra = .ok v ∧
      List.Forall₂ (ApplicationRep rp ra) v.val (P.applications A)

/-! ## Scope -/

def Decide.fits : Prop :=
  ∀ rp ra P A (e : Expr) (x : Ann), PlanInputs rp ra P A → P.HasExpr e →
    ∀ occs : Slice plan.occurrences.Occurrence,
      List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ x e) →
      Decides (plan.scope.occurrences_fit rp ra occs) (Ann.Fits x e)

/-- The direct writer grants each reservation. A decision returns a
Boolean with the corresponding truth value and no storage failure. -/
def DirectDecision (call : Result (core.result.Result Bool eval.storage.Stop × Unit))
    (p : Prop) : Prop := ∃ b, call = .ok (.Ok b,()) ∧ (b = true ↔ p)

/-- `resolves` walks the tree of the expression, which a `Vec` of the Rust holds when the expression
has an evidence of its shape: the planner calls it after `fits`. -/
def Decide.resolves : Prop :=
  ∀ rp ra P A (members : eval.table.KeyTable) (d expr : Usize) (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → KeyTableRep members (onTwo (memberAt rp)) → NatRep d dl → dl < P.definitions.length →
    ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x → Ann.Fits x e →
    DirectDecision (plan.scope.resolves
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer () members rp d expr) (P.Resolves ⟨dl, []⟩ e)

/-- The decisions of `Program.Sealed`, one for each definition of the program. -/
def SealedRep (s : List Bool) (P : Program) (A : Annotations) : Prop :=
  s.length = P.definitions.length ∧ ∀ f b, s[f]? = some b → (b = true ↔ P.Sealed A f)

def Decide.scopeOk : Prop :=
  ∀ rp ra P A (members : eval.table.KeyTable) (sealed : Slice Bool) (d expr : Usize) (a : plan.AnnRef)
    (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → KeyTableRep members (onTwo (memberAt rp)) → SealedRep sealed.val P A → P.HasExpr e → NatRep d dl →
    dl < P.definitions.length → ExprRep rp.exprs.nodes.val expr.val e → AnnRefRep ra a x →
    List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ x e) →
    DirectDecision (plan.scope.scope_ok
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer () members rp ra sealed (d, expr) occs) (P.ScopeOk A dl e x)

def Decide.namesDistinct : Prop :=
  ∀ rp ra P A (occs : Slice plan.occurrences.Occurrence) (dl : Nat) (D : Definition),
    PlanInputs rp ra P A → P.definitions[dl]? = some D →
    List.Forall₂ (OccurrenceRep rp ra) occs.val (D.occs A dl) →
    ∃ n b, plan.occurrences.check_names
        plan.occurrences.Direct.Insts.Lemma_irPlanOccurrencesRootBuffer rp occs () =
        .ok (.Ok (n,b),()) ∧ n.val = (D.names A dl).length ∧ (b = true ↔ (D.names A dl).Nodup)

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
  (∀ d l, TreeRep ra.nodes.val (memberRoot ra d l) (A.member d l) ∧ (A.member d l).size < nodeLimit) ∧
    ∀ d m u, match unitRankOf ra d m u with
      | some r => WordRep r (A.unitRank d m u)
      | none => A.unitRank d m u = 0

/-- `ranked` walks the tree of the expression, as `resolves` does (`Decide.leastType` has the same
premise on the tree, which the typer needs of the operands that it types). -/
def Decide.ranked : Prop :=
  ∀ rp ra P A (members roots : eval.table.KeyTable) (d expr : Usize) (a : plan.AnnRef) (dl : Nat) (e : Expr) (x : Ann),
    PlanInputs rp ra P A → AnnRepAll ra A → KeyTableRep members (onTwo (memberAt rp)) →
    KeyTableRep roots (onTwo (memberAnnAt ra)) →
    NatRep d dl → ExprRep rp.exprs.nodes.val expr.val e →
    AnnRefRep ra a x → (∃ t : Ann, Ann.Fits t e ∧ t.size < nodeLimit) →
    DirectDecision (plan.ranking.ranked plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      () members roots rp ra (d,expr,a)) (Ranked P A ⟨dl, []⟩ [] e x)

/-! ## Typing -/

/-- Every typed expression has a least type: the theorem of the Lean that `least_type` and
`typed_as` rely on (`Typing.PrincipalTypes`). It needs the premise that the declared types of the
program and the binders of the scope are well formed (`Program.DeclWF`, `Scope.WF`): without it it
fails for declared types with an empty set of definitions. -/
def PrincipalTypes : Prop := Typing.PrincipalTypes

/-- A standalone type question can scan declarations. During admission the
same question uses the validated first-occurrence index. -/
def MemberSource (rp : ir.program.Program) (index : Option eval.table.KeyTable) : Prop :=
  ∀ table, index = some table → KeyTableRep table (onTwo (memberAt rp))

/-- `least_with` ends, and is the least type. The expression unfolds to a tree of fewer than `2^32`
positions (the evidence of a spot that passed scope fits it, `Ann.Fits`), and the scope has fewer than
`2^32` binders: the tables of the typer (its scopes, the rows of its memo, its stack) hold at most one
entry for each position, so no `Vec` of the Rust is full. -/
def Decide.leastType : Prop :=
  ∀ rp ra P A (index : Option eval.table.KeyTable), MemberSource rp index →
    ∀ (s : plan.typing.Scope) (expr : Usize) (Γ : Scope) (e : Expr),
    PlanInputs rp ra P A → Γ.WF P → ScopeRep s Γ →
    ExprRep rp.exprs.nodes.val expr.val e →
    (∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit) → Γ.binders.length < nodeLimit →
    ∃ o, plan.typing.least_with index rp s expr = .ok o ∧
      match o with
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ e T
      | none => ∀ T, ¬ Typed P Γ e T

def Decide.typedAs : Prop :=
  ∀ rp ra P A (index : Option eval.table.KeyTable), MemberSource rp index →
    ∀ (s : plan.typing.Scope) (expr : Usize) (ty : ir.syntax.Ty) (Γ : Scope) (e : Expr)
    (T : Ty),
    PlanInputs rp ra P A → Γ.WF P → ScopeRep s Γ →
    ExprRep rp.exprs.nodes.val expr.val e → TyRep ty T →
    (∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit) → Γ.binders.length < nodeLimit →
    Decides (plan.typing.typed_with index rp s expr ty) (Typed P Γ e T)

/-! ### The pieces of the typer (`Specification/Link/Typing.lean`)

`Decide.elemWf`, `Decide.opType` and `Decide.combDim` are the decisions of `types.rs` and
`measures.rs` that `forms.rs` uses; `Typer.Combine`, `Typer.ListBase` and `Typer.Check` are the Rust
`combine`, `try_list_base` and `check` against `Typing.comb`, `Typing.listBase` and `Typing.check`; the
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
  ∀ (op : ir.syntax.Op) (elems : Slice ir.syntax.Elem) (lits : Slice plan.types.Literal)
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

open plan.occurrences.Direct.Insts in
abbrev directCombine := plan.typing.forms.Typer.try_combine
  Lemma_irPlanTypingInferenceBuffer
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

/-- `Typer::try_combine` is `Typing.comb`, for the least types `ks` of the parts (as many as the parts). -/
def Typer.Combine : Prop :=
  ∀ rp ra P A (self : plan.typing.Typer) (expr scope : Usize) (e : Expr)
    (kids : Slice ir.syntax.Ty) (ks : List Ty) (D : Nat) (bs : List Ty),
    PlanInputs rp ra P A → ∀ index, MemberSource rp index →
    ExprRep rp.exprs.nodes.val expr.val e → NatRep self.definition D →
    ScopeIdRep self.scopes.val scope.val bs → List.Forall₂ TyRep kids.val ks →
    ks.length = e.parts.length →
    ∃ o, directCombine self index rp expr scope kids () = .ok (.Ok o,()) ∧
      match o with
      | some t => ∃ T, TyRep t T ∧ Typing.comb P ⟨D, bs⟩ e ks = some T
      | none => Typing.comb P ⟨D, bs⟩ e ks = none

open plan.occurrences.Direct.Insts in
abbrev directBase := plan.typing.Typer.try_list_base (Lemma_irPlanPremisesTableBuffer Usize)
  (Lemma_irPlanPremisesTableBuffer (Usize × I64))

def Typer.ListBase : Prop :=
  ∀ rp ra P A (self : plan.typing.Typer) (t : ir.syntax.Ty) (T : Ty) (D : Nat),
    PlanInputs rp ra P A → NatRep self.definition D → TyRep t T →
    ∃ o, directBase self rp t () = .ok (.Ok o,()) ∧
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

/-- A projected row is an instance outside its owning definition. -/
def Decide.calleeSub : Prop :=
  ∀ (a b : ir.syntax.Ty) (T U : Ty), TyRep a T → TyRep b U →
    Decides (plan.types.callee_sub a b) (Ty.Sub T.callee U)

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
    PlanInputs rp ra P A → NatRep i il → DirectDecision (plan.measures.try_measure_ok plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer () rp i) (P.MeasureOk il)

def Decide.shapeOk : Prop :=
  ∀ rp ra P A (members : eval.table.KeyTable) (d : Usize) (dl : Nat),
    PlanInputs rp ra P A → KeyTableRep members (onTwo (memberAt rp)) → NatRep d dl →
    Decides (plan.measures.shape_ok members rp d) (∀ D, P.definitions[dl]? = some D → P.ShapeOk D)

def Decide.programRootOk : Prop :=
  ∀ rp ra P A, PlanInputs rp ra P A →
    Decides (plan.premises.program_root_ok rp) (P.root < P.definitions.length)

/-- The extra rank scan of a row binding visits projection targets even on
ill-typed inputs. The annotation relation there follows from the spot check. -/
def RowEvidence (ra : ir.annotations.Annotations) (A : Annotations) (m : MemberDecl) : Prop :=
  m.rowArguments ≠ [] → AnnRepAll ra A

def Decide.memberOk : Prop :=
  ∀ rp ra P A (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
    PlanInputs rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    D.members[mi.val]? = some m → (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nodeLimit) →
    RowEvidence ra A m → Decides (plan.premises.member_ok rp ra d mi) (P.MemberOk A dl m)

def Decide.sizeOk : Prop :=
  ∀ rp ra P A (index : Option eval.table.KeyTable), MemberSource rp index →
    ∀ (d table row : Usize) (dl : Nat) (D : Definition) (t : Table) (r : UnitRow),
    PlanInputs rp ra P A → NatRep d dl → P.definitions[dl]? = some D →
    D.tables[table.val]? = some t → t.rows[row.val]? = some r →
    (∃ a : Ann, Ann.Fits a r.size ∧ a.size < nodeLimit) →
    Decides (plan.premises.size_ok_with index rp ra d table row) (P.SizeOk A dl t r)

/-! ## The members that an expression names -/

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
  ∀ o ∈ Expr.occ x e, P.MembersOf d o.1

/-- The members that every subexpression of `e` names exist (the parts of the parts of `e`, and `e`
itself). -/
def _root_.Lemma.Ir.Program.SubMembers (P : Program) (d : Nat) (e : Expr) : Prop :=
  ∀ u, u.Sub e → P.MembersOf d u

/-! ## The reports -/

/-- `Facts::new` succeeds, its applications are those of the program, it decides `Program.Sealed` of
every definition, `request_rows` decides `RequestRows`, and `member_ok_with` with them decides
`MemberOk`. -/
def Decide.facts : Prop :=
  ∀ rp ra P A, PlanInputs rp ra P A →
    ∃ F : plan.premises.Facts, plan.premises.Facts.new rp ra = .ok F ∧
      List.Forall₂ (ApplicationRep rp ra) F.applications.val (P.applications A) ∧
      SealedRep F.sealed.val P A ∧
      (F.acyclic = true ↔ P.Acyclic A) ∧
      (∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
        Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl)) ∧
      (∀ (index : Option eval.table.KeyTable), MemberSource rp index →
        ∀ (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl),
        NatRep d dl → P.definitions[dl]? = some D → D.members[mi.val]? = some m →
        (∃ a : Ann, Ann.Fits a m.expr ∧ a.size < nodeLimit) →
        RowEvidence ra A m → Decides (plan.premises.member_ok_with index rp ra F d mi) (P.MemberOk A dl m))

/-- Every decision of the Rust. -/
def Decisions : Prop :=
  Produce.occurrences ∧ Produce.definitionOccurrences ∧ Produce.applications ∧ Decide.fits ∧
  Decide.resolves ∧ Decide.scopeOk ∧ Decide.namesDistinct ∧ Decide.acyclic ∧ Decide.ranked ∧
  Decide.leastType ∧ Decide.typedAs ∧ Decide.tySub ∧ Decide.tyWf ∧ Decide.dim ∧
  Decide.measureOk ∧ Decide.shapeOk ∧ Decide.programRootOk ∧ Decide.memberOk ∧ Decide.sizeOk ∧
  Decide.facts

/-- `plan.reports` ends and gives the reports of the Lean exactly: every report of the Rust stands
for a report of `Reports P A`, every report of `Reports P A` is stood for by a report of the Rust,
and the reports of the Rust are in the order of the reports (`Report.Before`), so no two stand for
the same report. -/
def Decide.reports : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Fits → Annotations.Fits P A → DataRoom d.program d.annotations →
    ∃ rs, plan.reports d.program d.annotations = .ok rs ∧
      (∀ r ∈ rs.val, ∃ x ∈ Reports P A, ReportRep r x) ∧
      (∀ x ∈ Reports P A, ∃ r ∈ rs.val, ReportRep r x) ∧
      rs.val.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x')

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

/-- Reports of the Rust in the order of the reports stand for a list in that order. -/
theorem forall₂_before {P : Program} {A : Annotations} {rs : List plan.reports.Report}
    {xs : List Report} (h : List.Forall₂ ReportRep rs xs)
    (hp : rs.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' →
      Report.Before P A x x')) : xs.Pairwise (Report.Before P A) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hr hrest ih =>
    rename_i r x rs' xs'
    rw [List.pairwise_cons] at hp
    refine List.pairwise_cons.mpr ⟨fun x' hx' => ?_, ih hp.2⟩
    obtain ⟨r', hr', hrr'⟩ := forall₂_mem_right hrest hx'
    exact hp.1 r' hr' x x' hr hrr'

/-- Reports of the Rust that stand for a list in the order of the reports are in that order. -/
theorem forall₂_before_rep {P : Program} {A : Annotations} {rs : List plan.reports.Report}
    {xs : List Report} (h : List.Forall₂ ReportRep rs xs) (hs : xs.Pairwise (Report.Before P A)) :
    rs.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x') := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hr hrest ih =>
    rename_i r x rs' xs'
    rw [List.pairwise_cons] at hs
    refine List.pairwise_cons.mpr ⟨fun r' hr' y y' hy hy' => ?_, ih hs.2⟩
    obtain ⟨x', hx', hrx'⟩ := forall₂_mem_left hrest hr'
    have e1 := ReportRep.unique hr hy
    have e2 := ReportRep.unique hrx' hy'
    subst e1
    subst e2
    exact hs.1 x' hx'

/-- A list in the order of the reports has no report twice. -/
theorem nodup_of_before {P : Program} {A : Annotations} {xs : List Report}
    (h : xs.Pairwise (Report.Before P A)) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => Report.Before.irrefl P A a (h.1 a ha), ih h.2⟩

/-- `plan.verdict` is `Ok` when there are no reports and `Err` of them otherwise. -/
theorem verdict_of_reports (h : Decide.reports) (hc : ReportsComplete) (d : PlanData) (P : Program)
    (A : Annotations) (hrep : PlanRep d P A) (hP : P.Fits) (hA : Annotations.Fits P A)
    (hR : DataRoom d.program d.annotations) :
    ∃ r, plan.verdict d.program d.annotations = .ok r ∧
      match r with
      | .Ok () => Accepted P A ∧ Reports P A = ∅
      | .Err rs => ¬ Accepted P A ∧ (∃ xs, List.Forall₂ ReportRep rs.val xs) ∧
        ∀ xs, List.Forall₂ ReportRep rs.val xs →
          xs.Nodup ∧ xs ≠ [] ∧ (∀ x, x ∈ xs ↔ x ∈ Reports P A) ∧
            xs.Pairwise (Report.Before P A) := by
  classical
  obtain ⟨v, hv, h1, h2, h3⟩ := h d P A hrep hP hA hR
  obtain ⟨xs0, hxs0⟩ := forall₂_choose v.val (fun r hr => by
    obtain ⟨x, -, hx⟩ := h1 r hr
    exact ⟨x, hx⟩)
  have hnd : ∀ xs, List.Forall₂ ReportRep v.val xs → xs.Nodup :=
    fun xs hxs => nodup_of_before (forall₂_before hxs h3)
  have hmem : ∀ xs, List.Forall₂ ReportRep v.val xs → ∀ x, x ∈ xs ↔ x ∈ Reports P A := by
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
    have hp : plan.verdict d.program d.annotations = .ok (core.result.Result.Ok ()) := by
      unfold plan.verdict
      rw [hv, bind_ok]
      unfold plan.finish
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hnil]
    have hR : Reports P A = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact absurd ((hmem [] hxs0 x).mpr hx) (by simp)
    exact ⟨_, hp, (hc P A).mpr hR, hR⟩
  · have hne : v.val ≠ [] := fun h0 => he (List.length_eq_zero_iff.mp (by simpa [h0] using hlen.symm))
    have hp : plan.verdict d.program d.annotations = .ok (core.result.Result.Err v) := by
      unfold plan.verdict
      rw [hv, bind_ok]
      unfold plan.finish
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hne]
    refine ⟨_, hp, ?_⟩
    show ¬ Accepted P A ∧ _
    refine ⟨?_, ⟨xs0, hxs0⟩, fun xs hxs' => ⟨hnd xs hxs', fun h0 => hne (List.length_eq_zero_iff.mp (by simpa [h0] using hxs'.length_eq)), hmem xs hxs', forall₂_before hxs' h3⟩⟩
    intro hpl
    have hR := (hc P A).mp hpl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs0 he
    have : x ∈ Reports P A := (hmem xs0 hxs0 x).mp hx
    rw [hR] at this
    exact this

/-- `plan.plan` stops when the machine has no room for the program, and otherwise it is
`plan.verdict`, so `PlanRefines` follows from the room and the reports with `ReportsComplete`. -/
theorem plan_of_reports (hr : RoomRefines) (h : Decide.reports) (hc : ReportsComplete) :
    PlanRefines := by
  intro d P A hrep hP hA
  obtain ⟨r, run, hroom⟩ := hr d.program d.annotations P A hrep.1 hrep.2.1 hrep.2.2.1 hrep.2.2.2.1
    hP hA
  unfold plan.plan
  rw [run]
  cases r with
  | Err s =>
    refine ⟨.Err s, ?_, hroom⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok u =>
    obtain ⟨v, hv, hcase⟩ := verdict_of_reports h hc d P A hrep hroom.1 hroom.2.1 hroom.2.2
    refine ⟨.Ok v, ?_, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, hv]
    · cases v <;> exact hcase

end Lemma.Link
