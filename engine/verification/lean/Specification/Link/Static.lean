module
public import Specification.Link.Numbers
public import Specification.Ir.Reports

/-! The static data of the Rust as the static data of the specification.

The Rust holds a program as tables of nodes whose parts are ids of earlier nodes, so that a node is
found before it is added (`Exprs::intern`). What a Rust value stands for is a relation, not a
function: `ExprRep nodes i e` says that the node `i` of the table stands for the expression `e`.
A relation is functional and, on a table that is hash-consed, injective (`WfExprs`); it is what the
proofs use, by induction on its derivation.

A number that names something is below `2^32` (`Ir.nameLimit`), so that a representation implies
`Ir.Representable` (`Named` below); a `Vec` that is a set of definitions is sorted without
duplicates, a dimension sorted by measure with no exponent zero, so that a set and a dimension have
one representation. Annotations are looked up as the Lean `Annotations` are: the first entry of a
spot, and the default tree of no entry. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! ## Numbers -/

/-- A `usize` of a number that names something: below `2^32`. -/
def NatRep (u : Usize) (n : Nat) : Prop := u.val = n ∧ n < nameLimit

/-- A `usize` of a number of the evidence: a rank or a layer. -/
def WordRep (u : Usize) (n : Nat) : Prop := u.val = n ∧ n < wordLimit

/-- Every `usize` is a number of the evidence. -/
theorem WordRep.of_val (u : Usize) : WordRep u u.val := by
  refine ⟨rfl, ?_⟩
  have := u.hBounds
  simpa [wordLimit, Usize.numBits, UScalarTy.numBits] using this

/-- An `i64` of an exponent of a unit or a measure. -/
def IntRep (z : I64) (n : Int) : Prop := z.val = n ∧ Exponent n

/-- The values of the ids of a `Vec` of ids. -/
def ids (v : alloc.vec.Vec Usize) : List Nat := v.val.map (·.val)

theorem wordLimit_usize : wordLimit = Usize.max + 1 := by
  simp [wordLimit, Usize.max, Usize.numBits]

theorem wordLimit_bits : wordLimit = 2 ^ Usize.numBits := by
  simp [wordLimit, Usize.numBits]

/-- The indices for the parts of an expression and for the binders around it: a sixteenth of those of
the machine, since a place makes a cell for each of them. -/
def partRoom : Nat := wordLimit / 16

/-- The measures of a dimension are below this: below the limit of names
and within a 128th of the indices. On a 64-bit machine it is the limit of names. `plan::room` stops
when a type of the program names more, and a run stops before its first step when the program has more
measures (`storage::measures_room`). -/
def measureLimit : Nat := min nameLimit (measuresRoom + 1)

theorem measureLimit_le : measureLimit ≤ nameLimit := Nat.min_le_left _ _

theorem lt_measureLimit {n : Nat} (h : n < nameLimit) (hr : n ≤ measuresRoom) :
    n < measureLimit := by
  unfold measureLimit
  omega

/-- Two dimensions fit one vector. -/
theorem measureLimit_twice : 2 * measureLimit < Usize.max := by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  unfold measureLimit nameLimit
  omega

theorem measureLimit_le_nodeLimit : measureLimit ≤ nodeLimit := by
  unfold measureLimit nodeLimit nameLimit wordLimit
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, UScalarTy.numBits, Usize.numBits, h]

/-- The set of definitions that a sorted `Vec` without duplicates stands for: definitions below
`nodeLimit`, so that two sets fit one vector. -/
def SetRep (v : alloc.vec.Vec Usize) (s : Finset Nat) : Prop :=
  (ids v).Pairwise (· < ·) ∧ (∀ x ∈ ids v, x < nodeLimit) ∧ s = (ids v).toFinset

/-- The dimension that a `Vec` of measures and exponents stands for: sorted by measure, no
exponent zero, the exponents of an `i64`, the measures below `measureLimit`. -/
def DimListRep (v : List (Usize × I64)) (d : Dimension) : Prop :=
  (v.map (·.1.val)).Pairwise (· < ·) ∧ (∀ p ∈ v, p.1.val < measureLimit ∧ p.2.val ≠ 0) ∧
    ∀ m, d m = ((v.find? fun p => p.1.val == m).map fun p => p.2.val).getD 0

/-- The dimension that a `Vec` of measures and exponents stands for. -/
def DimRep (v : alloc.vec.Vec (Usize × I64)) (d : Dimension) : Prop := DimListRep v.val d

/-! ## Types -/

def MeasRep : ir.syntax.Meas → Meas → Prop
  | .Ratio, .ratio => True
  | .Dimension v, .dimension d => DimRep v d
  | _, _ => False

def RangeOfRep : ir.syntax.RangeOf → RangeOf → Prop
  | .Number, .number => True
  | .Measure m, .measure n => MeasRep m n
  | _, _ => False

def PartRep : ir.syntax.Part → Part → Prop
  | .Boolean, .boolean => True
  | .Number, .number => True
  | .Text, .text => True
  | .Measure m, .measure n => MeasRep m n
  | _, _ => False

def KeyPartRep : ir.syntax.KeyPart → KeyPart → Prop
  | .Plain p, .plain q => PartRep p q
  | .Range p, .range q => PartRep p q
  | _, _ => False

def ElemRep : ir.syntax.Elem → Elem → Prop
  | .Boolean, .boolean => True
  | .Number, .number => True
  | .Text, .text => True
  | .Measure m, .measure n => MeasRep m n
  | .Range r, .range s => RangeOfRep r s
  | .Inst v, .inst s => SetRep v s
  | .Row d, .row e => d.val = e ∧ e < nodeLimit
  | _, _ => False

def TyRep : ir.syntax.Ty → Ty → Prop
  | .Elem e, .elem f => ElemRep e f
  | .List e, .list f => ElemRep e f
  | .Keyed v ps, .keyed s qs => SetRep v s ∧ List.Forall₂ KeyPartRep ps.val qs
  | _, _ => False

/-- The operator. -/
def opIr : ir.syntax.Op → Op
  | .Add => .add | .Sub => .sub | .Mod => .mod | .Mul => .mul | .Div => .div | .Pow => .pow
  | .Abs => .abs | .Round => .round | .Floor => .floor | .Ceil => .ceil
  | .Sqrt => .sqrt | .Sin => .sin | .Cos => .cos | .Tan => .tan | .Asin => .asin
  | .Acos => .acos | .Atan => .atan | .Log => .log | .Exp => .exp
  | .Lt => .lt | .Le => .le | .Gt => .gt | .Ge => .ge | .Is => .is | .Not => .not
  | .ToNumber => .toNumber | .ToRatio => .toRatio | .TextLength => .textLength

/-- The direction. -/
def directionIr : ir.syntax.Direction → Direction
  | .Asc => .asc
  | .Desc => .desc

/-! ## Expressions -/

/-- The ids of the parts of a node, in the order of `Expr.parts`. -/
def nodeParts : ir.program.Node → List Nat
  | .Given _ (some j) => [j.val]
  | .Project e _ _ _ => [e.val]
  | .Apply _ _ args => args.val.map (·.expr.val)
  | .Unit fs => fs.val.map (·.instance.val)
  | .Prim _ es => ids es
  | .Range a b => [a.val, b.val]
  | .Lower e => [e.val]
  | .IsVeto e => [e.val]
  | .Upper e => [e.val]
  | .Member a b => [a.val, b.val]
  | .And es => ids es
  | .Or es => ids es
  | .Choose d bs _ => d.val :: bs.val.flatMap fun b => [b.condition.val, b.value.val]
  | .Violate _ es _ => ids es
  | .List es _ => ids es
  | .Append a b => [a.val, b.val]
  | .Map a b => [a.val, b.val]
  | .Filter a b => [a.val, b.val]
  | .Sort a b _ => [a.val, b.val]
  | .Find a b => [a.val, b.val]
  | .Any a b => [a.val, b.val]
  | .All a b => [a.val, b.val]
  | .Sum a b _ => [a.val, b.val]
  | .Product a b => [a.val, b.val]
  | .Top a b => [a.val, b.val]
  | .First e => [e.val]
  | .Last e => [e.val]
  | .Unique e => [e.val]
  | .Index e => [e.val]
  | .Lookup t ks => t.val :: ids ks
  | _ => []

mutual

/-- The node `i` of a table stands for the expression `e` (the Lean `Expr`). -/
inductive ExprRep (nodes : List ir.program.Node) : Nat → Expr → Prop where
  | boolean {i : Nat} {b : Bool} (h : nodes[i]? = some (.Boolean b)) : ExprRep nodes i (.boolean b)
  | number {i : Nat} {r : math.rationals.Rational} {q : ℚ} (h : nodes[i]? = some (.Number r))
      (hv : Rational.Wf r) (hq : Rational.toQ r = q) (hs : NumSized q) : ExprRep nodes i (.number q)
  | text {i : Nat} {v : alloc.vec.Vec U32} {ps : List Nat} (h : nodes[i]? = some (.Text v))
      (hp : v.val.map (·.val) = ps) : ExprRep nodes i (.text ps)
  | givenNone {i : Nat} {u : Usize} {l : Nat} (h : nodes[i]? = some (.Given u none))
      (hl : NatRep u l) : ExprRep nodes i (.given l none)
  | givenSome {i : Nat} {u j : Usize} {l : Nat} {e : Expr}
      (h : nodes[i]? = some (.Given u (some j))) (hl : NatRep u l) (he : ExprRep nodes j.val e) :
      ExprRep nodes i (.given l (some e))
  | self {i : Nat} (h : nodes[i]? = some .SelfInstance) : ExprRep nodes i .self
  | name {i : Nat} {u : Usize} {l : Nat} (h : nodes[i]? = some (.Name u)) (hl : NatRep u l) :
      ExprRep nodes i (.name l)
  | binder {i : Nat} {u : Usize} {k : Nat} (h : nodes[i]? = some (.Binder u)) (hk : NatRep u k) :
      ExprRep nodes i (.binder k)
  | project {i : Nat} {j u : Usize} {ds : alloc.vec.Vec Usize} {t : ir.syntax.Ty} {e : Expr}
      {l : Nat} {s : Finset Nat} {ty : Ty} (h : nodes[i]? = some (.Project j u ds t))
      (he : ExprRep nodes j.val e) (hl : NatRep u l) (hs : SetRep ds s) (ht : TyRep t ty) :
      ExprRep nodes i (.project e l s ty)
  | apply {i : Nat} {d n : Usize} {args : alloc.vec.Vec ir.program.Argument} {dl nl : Nat}
      {ars : List (Nat × Expr)} (h : nodes[i]? = some (.Apply d n args)) (hd : NatRep d dl)
      (hn : NatRep n nl) (ha : ArgsRep nodes args.val ars) : ExprRep nodes i (.apply dl nl ars)
  | unit {i : Nat} {fs : alloc.vec.Vec ir.program.Factor} {fl : List (Expr × Nat × Nat × Int)}
      (h : nodes[i]? = some (.Unit fs)) (hf : FactorsRep nodes fs.val fl) :
      ExprRep nodes i (.unit fl)
  | prim {i : Nat} {o : ir.syntax.Op} {v : alloc.vec.Vec Usize} {es : List Expr}
      (h : nodes[i]? = some (.Prim o v)) (he : List.Forall₂ (ExprRep nodes) (ids v) es) :
      ExprRep nodes i (.prim (opIr o) es)
  | range {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Range a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.range x y)
  | lower {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.Lower a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.lower x)
  | upper {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.Upper a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.upper x)
  | member {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Member a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.member x y)
  | and {i : Nat} {v : alloc.vec.Vec Usize} {es : List Expr} (h : nodes[i]? = some (.And v))
      (he : List.Forall₂ (ExprRep nodes) (ids v) es) : ExprRep nodes i (.and es)
  | or {i : Nat} {v : alloc.vec.Vec Usize} {es : List Expr} (h : nodes[i]? = some (.Or v))
      (he : List.Forall₂ (ExprRep nodes) (ids v) es) : ExprRep nodes i (.or es)
  | choose {i : Nat} {d : Usize} {bs : alloc.vec.Vec ir.program.Branch} {t : ir.syntax.Ty}
      {x : Expr} {bl : List (Expr × Expr)} {ty : Ty} (h : nodes[i]? = some (.Choose d bs t))
      (hd : ExprRep nodes d.val x) (hb : BranchesRep nodes bs.val bl) (ht : TyRep t ty) :
      ExprRep nodes i (.choose x bl ty)
  | violate {i : Nat} {g : Usize} {v : alloc.vec.Vec Usize} {t : ir.syntax.Ty} {gl : Nat}
      {es : List Expr} {ty : Ty} (h : nodes[i]? = some (.Violate g v t)) (hg : NatRep g gl)
      (he : List.Forall₂ (ExprRep nodes) (ids v) es) (ht : TyRep t ty) :
      ExprRep nodes i (.violate gl es ty)
  | list {i : Nat} {v : alloc.vec.Vec Usize} {t : ir.syntax.Elem} {es : List Expr} {ty : Elem}
      (h : nodes[i]? = some (.List v t)) (he : List.Forall₂ (ExprRep nodes) (ids v) es)
      (ht : ElemRep t ty) : ExprRep nodes i (.list es ty)
  | append {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Append a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.append x y)
  | map {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Map a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.map x y)
  | filter {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Filter a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.filter x y)
  | sort {i : Nat} {a b : Usize} {x y : Expr} {d : ir.syntax.Direction}
      (h : nodes[i]? = some (.Sort a b d)) (hx : ExprRep nodes a.val x)
      (hy : ExprRep nodes b.val y) : ExprRep nodes i (.sort x y (directionIr d))
  | find {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Find a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.find x y)
  | any {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Any a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.any x y)
  | all {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.All a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.all x y)
  | sum {i : Nat} {a b : Usize} {x y : Expr} {t : ir.syntax.Elem} {ty : Elem}
      (h : nodes[i]? = some (.Sum a b t)) (hx : ExprRep nodes a.val x)
      (hy : ExprRep nodes b.val y) (ht : ElemRep t ty) : ExprRep nodes i (.sum x y ty)
  | product {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Product a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.product x y)
  | top {i : Nat} {a b : Usize} {x y : Expr} (h : nodes[i]? = some (.Top a b))
      (hx : ExprRep nodes a.val x) (hy : ExprRep nodes b.val y) : ExprRep nodes i (.top x y)
  | first {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.First a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.first x)
  | last {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.Last a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.last x)
  | unique {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.Unique a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.unique x)
  | index {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.Index a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.index x)
  | lookup {i : Nat} {t : Usize} {v : alloc.vec.Vec Usize} {x : Expr} {es : List Expr}
      (h : nodes[i]? = some (.Lookup t v)) (hx : ExprRep nodes t.val x)
      (he : List.Forall₂ (ExprRep nodes) (ids v) es) : ExprRep nodes i (.lookup x es)
  | sizeOf {i : Nat} {m u : Usize} {ml ul : Nat} (h : nodes[i]? = some (.SizeOf m u))
      (hm : NatRep m ml) (hu : NatRep u ul) : ExprRep nodes i (.sizeOf ml ul)
  | isVeto {i : Nat} {a : Usize} {x : Expr} (h : nodes[i]? = some (.IsVeto a))
      (hx : ExprRep nodes a.val x) : ExprRep nodes i (.isVeto x)

/-- The arguments of an application: the label of the member and the expression. -/
inductive ArgsRep (nodes : List ir.program.Node) :
    List ir.program.Argument → List (Nat × Expr) → Prop where
  | nil : ArgsRep nodes [] []
  | cons {a : ir.program.Argument} {xs : List ir.program.Argument} {l : Nat} {e : Expr}
      {rest : List (Nat × Expr)} (hl : NatRep a.label l) (he : ExprRep nodes a.expr.val e)
      (hr : ArgsRep nodes xs rest) : ArgsRep nodes (a :: xs) ((l, e) :: rest)

/-- The factors of a unit: the instance expression, the measure, the unit and the exponent. -/
inductive FactorsRep (nodes : List ir.program.Node) :
    List ir.program.Factor → List (Expr × Nat × Nat × Int) → Prop where
  | nil : FactorsRep nodes [] []
  | cons {f : ir.program.Factor} {fs : List ir.program.Factor} {e : Expr} {m u : Nat} {z : Int}
      {rest : List (Expr × Nat × Nat × Int)} (he : ExprRep nodes f.instance.val e)
      (hm : NatRep f.measure m) (hu : NatRep f.unit u) (hz : IntRep f.exponent z)
      (hr : FactorsRep nodes fs rest) : FactorsRep nodes (f :: fs) ((e, m, u, z) :: rest)

/-- The branches of a `choose`: the condition and the value. -/
inductive BranchesRep (nodes : List ir.program.Node) :
    List ir.program.Branch → List (Expr × Expr) → Prop where
  | nil : BranchesRep nodes [] []
  | cons {b : ir.program.Branch} {bs : List ir.program.Branch} {c v : Expr}
      {rest : List (Expr × Expr)} (hc : ExprRep nodes b.condition.val c)
      (hv : ExprRep nodes b.value.val v) (hr : BranchesRep nodes bs rest) :
      BranchesRep nodes (b :: bs) ((c, v) :: rest)

end

/-- The number that a node holds is a valid representation: `Exprs::find` compares the numbers of
the nodes by their representations (`same_rational`), which are the same exactly when the numbers
are for valid representations only. -/
def NodeValid : ir.program.Node → Prop
  | .Number r => Rational.Wf r
  | _ => True

/-- The table is well formed, as the Rust builds it: the parts of a node are earlier nodes, no
two ids stand for one expression (the table is hash-consed), and the numbers of its nodes are
valid. -/
def WfExprs (nodes : List ir.program.Node) : Prop :=
  (∀ i n, nodes[i]? = some n → ∀ j ∈ nodeParts n, j < i) ∧
    (∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j) ∧
    ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → NodeValid n

/-! ## Programs -/

def MemberRep (nodes : List ir.program.Node) (m : ir.program.Member) (d : MemberDecl) : Prop :=
  NatRep m.label d.label ∧ TyRep m.ty d.ty ∧ NatRep m.about d.about ∧
    ExprRep nodes m.expr.val d.expr ∧
    List.Forall₂ (fun a b => NatRep a.1 b.1 ∧ NatRep a.2 b.2) m.row_arguments.val d.rowArguments

def UnitRowRep (nodes : List ir.program.Node) (r : ir.program.UnitRow) (u : UnitRow) : Prop :=
  NatRep r.name u.name ∧ ExprRep nodes r.size.val u.size

def TableRep (nodes : List ir.program.Node) (t : ir.program.Table) (u : Table) : Prop :=
  NatRep t.measure u.measure ∧ List.Forall₂ (UnitRowRep nodes) t.rows.val u.rows

def DefRep (nodes : List ir.program.Node) (d : ir.program.Definition) (D : Definition) : Prop :=
  List.Forall₂ (MemberRep nodes) d.members.val D.members ∧ List.Forall₂ NatRep d.key.val D.key ∧
    List.Forall₂ (TableRep nodes) d.tables.val D.tables

def MeasureDeclRep : ir.program.MeasureDecl → MeasureDecl → Prop
  | .Own, .own => True
  | .Derived v, .derived fs =>
    List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2) v.val fs
  | _, _ => False

/-- Every unit of every table of the Lean program has its `sizeOf` node in the table of the Rust
program (`Prepared::new` adds them: `Ctx::size_of_expr`). -/
def SizeNodesRust (rp : ir.program.Program) (P : Program) : Prop :=
  ∀ D ∈ P.definitions, ∀ t ∈ D.tables, ∀ r ∈ t.rows,
    ∃ i, ExprRep rp.exprs.nodes.val i (.sizeOf t.measure r.name)

/-- Representation at admission. Only member expressions and unit definitions
need to be present. Preparation interns the synthetic unit reads. -/
def ProgramRep (rp : ir.program.Program) (P : Program) : Prop :=
  List.Forall₂ (DefRep rp.exprs.nodes.val) rp.definitions.val P.definitions ∧
    List.Forall₂ MeasureDeclRep rp.measures.val P.measures ∧ NatRep rp.root P.root

/-- The index of the table agrees with its nodes (as `IndexAgrees` for the heap): its slots are more
than the nodes, a slot holds none (0) or an id plus one, no id is in two slots, and the id of every
node is in the slot of its hash (`hash_node`) or in a later one (cyclically), with no empty slot
between. `Exprs::find` probes from the slot of the hash of a node to the first empty slot. -/
def ExprsIndexAgrees (e : ir.program.Exprs) : Prop :=
  e.nodes.val.length < e.slots.val.length ∧
  (∀ (k : Nat) (x : Usize), e.slots.val[k]? = some x → x.val ≤ e.nodes.val.length) ∧
  (∀ (k k' : Nat) (x : Usize), e.slots.val[k]? = some x → e.slots.val[k']? = some x →
    x.val ≠ 0 → k = k') ∧
  ∀ (i : Nat) (n : ir.program.Node), e.nodes.val[i]? = some n →
    ∃ h : Usize, ir.program.hash_node n = .ok h ∧
      ∃ (d : Nat) (x : Usize), d < e.slots.val.length ∧
        e.slots.val[(h.val + d) % e.slots.val.length]? = some x ∧ x.val = i + 1 ∧
        ∀ d' < d, ∀ y : Usize,
          e.slots.val[(h.val + d') % e.slots.val.length]? = some y → y.val ≠ 0

/-- The table of a program is well formed (`WfExprs`), and its index agrees with its nodes
(`ExprsIndexAgrees`). -/
def WfProgram (rp : ir.program.Program) : Prop :=
  WfExprs rp.exprs.nodes.val ∧ ExprsIndexAgrees rp.exprs

/-! ## Annotations -/

/-- The node `i` of the table of annotations stands for the tree `a`. -/
inductive AnnTreeRep (nodes : List ir.annotations.AnnNode) : Nat → Ann → Prop where
  | node {i : Nat} {n : ir.annotations.AnnNode} {r l : Nat} {ps : List Ann}
      (h : nodes[i]? = some n) (hr : WordRep n.rank r) (hl : WordRep n.layer l)
      (hp : List.Forall₂ (AnnTreeRep nodes) (ids n.parts) ps) :
      AnnTreeRep nodes i (.node r l ps)

/-- The tree of a spot: the one that the first entry names, and the default tree when no entry
names one (`Annotations` of the Lean is total). -/
def TreeRep (nodes : List ir.annotations.AnnNode) (root : Option Usize) (a : Ann) : Prop :=
  match root with
  | some r => AnnTreeRep nodes r.val a
  | none => a = default

def memberRoot (ra : ir.annotations.Annotations) (d l : Nat) : Option Usize :=
  (ra.members.val.find? fun m => m.definition.val == d && m.label.val == l).map (·.root)

def sizeRoot (ra : ir.annotations.Annotations) (d m u : Nat) : Option Usize :=
  (ra.sizes.val.find? fun s => s.definition.val == d && s.measure.val == m && s.unit.val == u).map
    (·.root)

def unitRankOf (ra : ir.annotations.Annotations) (d m u : Nat) : Option Usize :=
  (ra.unit_ranks.val.find? fun r =>
    r.definition.val == d && r.measure.val == m && r.unit.val == u).map (·.rank)

/-- The annotations of the Rust stand for the annotations of the Lean at the spots of the program:
the members of its definitions, and the units of their tables. The first entry of a spot is the
one that counts, and a spot without an entry has the default tree and the rank zero. What the Lean
annotations are elsewhere is no input of the Rust. -/
def AnnRep (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) : Prop :=
  ∀ d D, P.definitions[d]? = some D →
    (∀ m ∈ D.members, TreeRep ra.nodes.val (memberRoot ra d m.label) (A.member d m.label)) ∧
    ∀ t ∈ D.tables, ∀ r ∈ t.rows,
      TreeRep ra.nodes.val (sizeRoot ra d t.measure r.name) (A.size d t.measure r.name) ∧
      match unitRankOf ra d t.measure r.name with
      | some u => WordRep u (A.unitRank d t.measure r.name)
      | none => A.unitRank d t.measure r.name = 0

/-- The table of annotations is well formed: the parts of a node are earlier nodes, and the roots
are nodes. -/
def WfAnnotations (ra : ir.annotations.Annotations) : Prop :=
  (∀ i n, ra.nodes.val[i]? = some n → ∀ j ∈ ids n.parts, j < i) ∧
    (∀ m ∈ ra.members.val, m.root.val < ra.nodes.val.length) ∧
    (∀ s ∈ ra.sizes.val, s.root.val < ra.nodes.val.length)

/-- The encoder can additionally provide disjoint trees. Admission also accepts
shared children and repeated roots and counts each expanded use. -/
def TreeAnnotations (ra : ir.annotations.Annotations) : Prop :=
  (∀ i n, ra.nodes.val[i]? = some n → ∀ j ∈ ids n.parts, j < i) ∧
    (∀ m ∈ ra.members.val, m.root.val < ra.nodes.val.length) ∧
    (∀ s ∈ ra.sizes.val, s.root.val < ra.nodes.val.length) ∧
    ((ra.nodes.val.flatMap fun n => ids n.parts) ++ ra.members.val.map (·.root.val) ++
      ra.sizes.val.map (·.root.val)).Nodup ∧
    ra.nodes.val.length < 2 ^ 32

/-- The tables of the Rust hold entries at the spots of the program only: the members of its
definitions, and the units of their tables. -/
def AnnAtSpots (ra : ir.annotations.Annotations) (P : Program) : Prop :=
  (∀ e ∈ ra.members.val, ∃ D, P.definitions[e.definition.val]? = some D ∧
    ∃ m ∈ D.members, m.label = e.label.val) ∧
  (∀ e ∈ ra.sizes.val, ∃ D, P.definitions[e.definition.val]? = some D ∧
    ∃ t ∈ D.tables, t.measure = e.measure.val ∧ ∃ r ∈ t.rows, r.name = e.unit.val) ∧
  (∀ e ∈ ra.unit_ranks.val, ∃ D, P.definitions[e.definition.val]? = some D ∧
    ∃ t ∈ D.tables, t.measure = e.measure.val ∧ ∃ r ∈ t.rows, r.name = e.unit.val)

/-! ## Reports -/

def rejectionIr : plan.reports.Rejection → Rejection
  | .Scope => .scope
  | .Ranking => .ranking
  | .Typing => .typing

def SpotRep : plan.reports.Spot → Spot → Prop
  | .Program, .program => True
  | .Measure m, .measure n => NatRep m n
  | .Definition d, .definition e => NatRep d e
  | .Member d l, .member e k => NatRep d e ∧ NatRep l k
  | .Size d m u, .size e n v => NatRep d e ∧ NatRep m n ∧ NatRep u v
  | _, _ => False

/-- A path of the Rust stands for a path of the Lean: the indices of the parts. -/
def IndexPathRep (p : alloc.vec.Vec Usize) (ns : List Nat) : Prop := List.Forall₂ NatRep p.val ns

/-- A reason of the Rust stands for a reason of the Lean, constructor for constructor. -/
def ReasonRep : plan.reports.Reason → Reason → Prop
  | .Cycle, .cycle => True
  | .DuplicateName, .duplicateName => True
  | .UnitRank, .unitRank => True
  | .RootOutOfRange, .rootOutOfRange => True
  | .DuplicateMemberLabel, .duplicateMemberLabel => True
  | .DuplicateTableMeasure, .duplicateTableMeasure => True
  | .DuplicateKeyLabel, .duplicateKeyLabel => True
  | .KeyMemberMissing, .keyMemberMissing => True
  | .KeyNotPart, .keyNotPart => True
  | .FactorOutOfRange, .factorOutOfRange => True
  | .FactorExponentZero, .factorExponentZero => True
  | .MeasureCycle, .measureCycle => True
  | .DimensionEmpty, .dimensionEmpty => True
  | .DimensionTooLarge, .dimensionTooLarge => True
  | .OwnNotLinked, .ownNotLinked => True
  | .DeclaredTypeNotWellFormed, .declaredTypeNotWellFormed => True
  | .RowMemberType, .rowMemberType => True
  | .RowArguments, .rowArguments => True
  | .RowFallbackNotEmpty, .rowFallbackNotEmpty => True
  | .DeclaredTypeMismatch, .declaredTypeMismatch => True
  | .GivenNotWhole, .givenNotWhole => True
  | .GivenLabelMismatch, .givenLabelMismatch => True
  | .InstanceNotBound, .instanceNotBound => True
  | .RequestMakesInstance, .requestMakesInstance => True
  | .AboutMissing, .aboutMissing => True
  | .GivenAboutOther, .givenAboutOther => True
  | .SizeTypeMismatch, .sizeTypeMismatch => True
  | .SizeNotPositive, .sizeNotPositive => True
  | .SizeReadsGiven, .sizeReadsGiven => True
  | .SizeNotFactorForm, .sizeNotFactorForm => True
  | .AnnotationShape p, .annotationShape ns => IndexPathRep p ns
  | .UnresolvedName p, .unresolvedName ns => IndexPathRep p ns
  | .UnknownDefinition p, .unknownDefinition ns => IndexPathRep p ns
  | .DuplicateArgument p, .duplicateArgument ns => IndexPathRep p ns
  | .ArgumentNotGiven p, .argumentNotGiven ns => IndexPathRep p ns
  | .ApplicationOpen p, .applicationOpen ns => IndexPathRep p ns
  | .Rank p, .rank ns => IndexPathRep p ns
  | .NoType p, .noType ns => IndexPathRep p ns
  | .SizeNoType p, .sizeNoType ns => IndexPathRep p ns
  | .TableMeasureOutOfRange d, .tableMeasureOutOfRange e => NatRep d e
  | .DuplicateUnitName d, .duplicateUnitName e => NatRep d e
  | _, _ => False

/-- A report of the Rust stands for a report of the Lean. -/
def ReportRep (r : plan.reports.Report) (x : Report) : Prop :=
  SpotRep r.spot x.spot ∧ rejectionIr r.rejection = x.kind ∧ ReasonRep r.reason x.reason ∧
    r.secondary = x.secondary

theorem NatRep.unique {u : Usize} {a b : Nat} (ha : NatRep u a) (hb : NatRep u b) : a = b :=
  ha.1.symm.trans hb.1

theorem IndexPathRep.unique {p : alloc.vec.Vec Usize} {a b : List Nat} (ha : IndexPathRep p a)
    (hb : IndexPathRep p b) : a = b := by
  unfold IndexPathRep at ha hb
  generalize p.val = l at ha hb
  induction ha generalizing b with
  | nil => cases hb; rfl
  | cons h _ ih =>
    cases hb with
    | cons h' hr => rw [NatRep.unique h h', ih hr]

theorem SpotRep.unique {r : plan.reports.Spot} {x y : Spot} (hx : SpotRep r x) (hy : SpotRep r y) :
    x = y := by
  cases r <;> cases x <;> simp only [SpotRep] at hx <;> cases y <;> simp only [SpotRep] at hy <;>
    first
    | rfl
    | (rw [NatRep.unique hx hy])
    | (rw [NatRep.unique hx.1 hy.1, NatRep.unique hx.2 hy.2])
    | (rw [NatRep.unique hx.1 hy.1, NatRep.unique hx.2.1 hy.2.1, NatRep.unique hx.2.2 hy.2.2])

theorem ReasonRep.unique {r : plan.reports.Reason} {x y : Reason} (hx : ReasonRep r x)
    (hy : ReasonRep r y) : x = y := by
  cases r <;> cases x <;> simp only [ReasonRep] at hx <;> cases y <;> simp only [ReasonRep] at hy <;>
    first
    | rfl
    | (rw [IndexPathRep.unique hx hy])
    | (rw [NatRep.unique hx hy])


theorem ReportRep.unique {r : plan.reports.Report} {x y : Report} (hx : ReportRep r x)
    (hy : ReportRep r y) : x = y := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  cases x
  cases y
  simp only [Report.mk.injEq]
  exact ⟨SpotRep.unique x1 y1, x2.symm.trans y2, ReasonRep.unique x3 y3, x4.symm.trans y4⟩

/-! ## What a representation implies -/

/-- A representation implies that the numbers are named (`Ir.Representable`): the numbers that name
something are below `2^32` because `NatRep` says so, the exponents because `IntRep` does, the
exponents of a dimension are those of an `i64`, and a number written in a program is valid, so
within the limit of exact arithmetic. A Rust `Vec` may have more items than `2^32`, and so the
counts (`Counted`, `DimsFit`) are no part of what a representation implies; they are what
`EncodeExists` needs of the Lean data. -/
def RepNamed : Prop :=
  ∀ rp P, ProgramRep rp P → P.Named

end Lemma.Link
