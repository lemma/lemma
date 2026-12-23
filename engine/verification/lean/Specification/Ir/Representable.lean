module
public import Specification.Ir.Answers

/-! The programs, annotations and requests that `plan` and the functions take:
the numbers that name things (labels, names, goals, definitions, measures, units,
code points) are below 4,294,967,296 and the exponents of units and measures
are below 2,147,483,648 in absolute value; a program is data of that size, and there is no other.

`Named` is what the numbers must be, `Counted` is what the lists must be (fewer than 4,294,967,296
items), for a program and its annotations; the Rust data of `Specification.Link` holds exactly the
first of them. A request has no count, length, row number or position that is limited: what it asks
of the machine is its work (`Ctx.requestWork`). A number written in
a program or a request is within the limit of exact arithmetic, and a dimension of a measure
has exponents of an `i64`, which is what the Rust holds. -/

@[expose] public section

namespace Lemma.Ir

/-- Numbers that name something are below this. -/
def nameLimit : Nat := 4294967296

/-- Exponents of units and measures are below this in absolute value. -/
def exponentLimit : Int := 2147483648

/-- An exponent of a unit or a measure. -/
def Exponent (z : Int) : Prop := -exponentLimit < z ∧ z < exponentLimit

/-- The exponents of a dimension fit an `i64`, which is what the Rust holds. -/
def Dimension.Fits64 (d : Dimension) : Prop := ∀ m, -(2 ^ 63 : Int) ≤ d m ∧ d m < 2 ^ 63

/-! ## Types -/

def Meas.Named : Meas → Prop
  | .ratio => True
  | .dimension d => (∀ m ∈ d.support, m < nameLimit) ∧ d.Fits64

def Meas.Counted : Meas → Prop
  | .ratio => True
  | .dimension d => d.support.card < nameLimit

def RangeOf.Named : RangeOf → Prop
  | .number => True
  | .measure m => m.Named

def RangeOf.Counted : RangeOf → Prop
  | .number => True
  | .measure m => m.Counted

def Part.Named : Part → Prop
  | .measure m => m.Named
  | _ => True

def Part.Counted : Part → Prop
  | .measure m => m.Counted
  | _ => True

def KeyPart.Named : KeyPart → Prop
  | .plain h => h.Named
  | .range h => h.Named

def KeyPart.Counted : KeyPart → Prop
  | .plain h => h.Counted
  | .range h => h.Counted

def Elem.Named : Elem → Prop
  | .measure m => m.Named
  | .range r => r.Named
  | .inst s => ∀ d ∈ s, d < nameLimit
  | .row d => d < nameLimit
  | _ => True

def Elem.Counted : Elem → Prop
  | .measure m => m.Counted
  | .range r => r.Counted
  | .inst s => s.card < nameLimit
  | _ => True

def Ty.Named : Ty → Prop
  | .elem e => e.Named
  | .list e => e.Named
  | .keyed s ps => (∀ d ∈ s, d < nameLimit) ∧ ∀ p ∈ ps, p.Named

def Ty.Counted : Ty → Prop
  | .elem e => e.Counted
  | .list e => e.Counted
  | .keyed s ps => s.card < nameLimit ∧ ps.length < nameLimit ∧ ∀ p ∈ ps, p.Counted

/-! ## Expressions -/

/-- The exclusive upper bound of a target word. -/
def wordLimit : Nat := 2 ^ System.Platform.numBits

/-- A rational must fit both the data format and the target's limb-vector indices. -/
def numBitLimit : Nat := min (32 * nameLimit) (32 * (wordLimit - 1) + 1)

def NumSized (q : ℚ) : Prop :=
  Nat.size q.num.natAbs < numBitLimit ∧ Nat.size q.den < numBitLimit

/-- The numbers of an expression itself, not of its parts. -/
def Expr.Named : Expr → Prop
  | .number q => NumSized q
  | .text ps => ∀ p ∈ ps, p < nameLimit
  | .given l _ => l < nameLimit
  | .name l => l < nameLimit
  | .binder k => k < nameLimit
  | .project _ l ds t => l < nameLimit ∧ (∀ d ∈ ds, d < nameLimit) ∧ t.Named
  | .apply d n args => d < nameLimit ∧ n < nameLimit ∧ ∀ a ∈ args, a.1 < nameLimit
  | .unit fs => ∀ f ∈ fs, f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2
  | .choose _ _ t => t.Named
  | .violate g _ t => g < nameLimit ∧ t.Named
  | .list _ t => t.Named
  | .sum _ _ t => t.Named
  | .sizeOf m u => m < nameLimit ∧ u < nameLimit
  | _ => True

/-- The lengths of the lists of an expression itself, other than its parts. -/
def Expr.CountedSelf : Expr → Prop
  | .text ps => ps.length < nameLimit
  | .project _ _ ds t => ds.card < nameLimit ∧ t.Counted
  | .choose _ _ t => t.Counted
  | .violate _ _ t => t.Counted
  | .list _ t => t.Counted
  | .sum _ _ t => t.Counted
  | _ => True

/-- The lengths of the lists of an expression itself, and of its parts: every expression has fewer
than 4,294,967,296 parts, whatever it is. -/
def Expr.Counted (e : Expr) : Prop := e.parts.length < nameLimit ∧ e.CountedSelf

/-- An expression is part of another, or the same. -/
def Expr.Sub (e root : Expr) : Prop := Relation.ReflTransGen (fun a b => a ∈ b.parts) e root

/-- The expressions of a program: the parts of the expressions of its members and of the sizes of
its units, and the expression `sizeOf` of each unit of a table, which has no parts. -/
def Program.HasExpr (P : Program) (e : Expr) : Prop :=
  ∃ D ∈ P.definitions, (∃ m ∈ D.members, e.Sub m.expr) ∨
    ∃ t ∈ D.tables, ∃ r ∈ t.rows, e.Sub r.size ∨ e = .sizeOf t.measure r.name

def MeasureDecl.Named : MeasureDecl → Prop
  | .own => True
  | .derived fs => ∀ f ∈ fs, f.1 < nameLimit ∧ Exponent f.2

def MeasureDecl.Counted : MeasureDecl → Prop
  | .own => True
  | .derived fs => fs.length < nameLimit

/-- The numbers of a program that name something are below 4,294,967,296, the exponents of units
and measures are below 2,147,483,648. -/
def Program.Named (P : Program) : Prop :=
  P.root < nameLimit ∧ (∀ m ∈ P.measures, m.Named) ∧
    (∀ D ∈ P.definitions, (∀ m ∈ D.members, m.label < nameLimit ∧ m.about < nameLimit ∧ m.ty.Named ∧
      ∀ a ∈ m.rowArguments, a.1 < nameLimit ∧ a.2 < nameLimit) ∧
      (∀ l ∈ D.key, l < nameLimit) ∧
      ∀ t ∈ D.tables, t.measure < nameLimit ∧ ∀ r ∈ t.rows, r.name < nameLimit) ∧
    ∀ e, P.HasExpr e → e.Named

/-- Every list of a program has fewer than 4,294,967,296 items, and so has the set of its
expressions, on every machine. A machine without the indices for a program stops a run
(`machine::rule_room`). -/
def Program.Counted (P : Program) : Prop :=
  P.definitions.length < nameLimit ∧ P.measures.length < nameLimit ∧ (∀ m ∈ P.measures, m.Counted) ∧
    (∀ D ∈ P.definitions, D.members.length < nameLimit ∧ D.key.length < nameLimit ∧
      D.tables.length < nameLimit ∧ (∀ m ∈ D.members, m.ty.Counted ∧ m.rowArguments.length < nameLimit) ∧
      ∀ t ∈ D.tables, t.rows.length < nameLimit) ∧
    (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum < nameLimit ∧
    -- and so is the number of tables of all its definitions together: the reports of `plan` are
    -- at most a bounded number for each table, so that their number is below the word of the Rust
    (P.definitions.map fun D => D.tables.length).sum < nameLimit ∧
    (∀ e, P.HasExpr e → e.Counted) ∧
    ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length < nameLimit

/-- The dimension of every measure of a program has exponents of an `i64`. -/
def Program.DimsFit (P : Program) : Prop := ∀ m, (P.dim m).Fits64

/-- The programs that `plan` takes: those that the data format holds, the same on every machine. A
machine without the room for a program stops (`Program.Fits`). -/
def Program.Representable (P : Program) : Prop := P.Named ∧ P.Counted ∧ P.DimsFit

/-- The numbers of a tree of annotations fit the target word and its parts fit the data format. -/
inductive Ann.Named : Ann → Prop where
  | node {r l : Nat} {ps : List Ann} (hr : r < wordLimit) (hl : l < wordLimit)
      (hc : ps.length < nameLimit) (hp : ∀ p ∈ ps, Ann.Named p) : Ann.Named (.node r l ps)

/-- The number of nodes of a tree of annotations. -/
def Ann.size : Ann → Nat
  | .node _ _ ps => 1 + (ps.attach.map fun p => Ann.size p.1).sum
termination_by a => sizeOf a
decreasing_by
  have := List.sizeOf_lt_of_mem p.2
  simp
  omega

/-- The annotation fields at each member and unit fit the target word. -/
def Annotations.SpotsNamed (P : Program) (A : Annotations) : Prop :=
  ∀ d D, P.definitions[d]? = some D →
    (∀ m ∈ D.members, (A.member d m.label).Named) ∧
    ∀ t ∈ D.tables, ∀ r ∈ t.rows, (A.size d t.measure r.name).Named ∧
      A.unitRank d t.measure r.name < wordLimit

/-- The nodes of the trees of annotations at the spots of a program, together: one tree for every
member of every definition and every unit of every table, counted once for each spot. -/
def Annotations.spotNodes (P : Program) (A : Annotations) : Nat :=
  (P.definitions.zipIdx.map fun p =>
    (p.1.members.map fun m => (A.member p.2 m.label).size).sum +
      (p.1.tables.map fun t => (t.rows.map fun r => (A.size p.2 t.measure r.name).size).sum).sum).sum

/-- The evidence is given at the spots of the program only: at a member that no definition
has, and at a unit that no table has, the tree is the default tree and the rank of a unit is 0.
The ranking reads the evidence at names, keys and units that the program may
not have (a rejected program), so what the evidence holds there is part of the input. -/
def Annotations.OnSpots (P : Program) (A : Annotations) : Prop :=
  (∀ d l, (∀ D, P.definitions[d]? = some D → D.member l = none) → A.member d l = default) ∧
  ∀ d m u, (∀ D, P.definitions[d]? = some D → ∀ t ∈ D.tables, t.measure = m →
      ∀ r ∈ t.rows, r.name ≠ u) → A.size d m u = default ∧ A.unitRank d m u = 0

/-- The annotations at the spots of a program fit the target word, their trees have fewer than
4,294,967,296 nodes together (the table of the plan holds them), and they are the default elsewhere. -/
def Annotations.Representable (P : Program) (A : Annotations) : Prop :=
  Annotations.SpotsNamed P A ∧ Annotations.spotNodes P A < nameLimit ∧ Annotations.OnSpots P A

/-! ## Requests -/

/-- A key whose labels and applications, which name something of a program, are below
4,294,967,296. A position is an index of the machine (`Ctx.requestIndex`). -/
def Key.Named (k : Key) : Prop :=
  ∀ s ∈ k, match s with
    | .label l => l < nameLimit
    | .application n => n < nameLimit
    | .position _ => True

/-- A request value whose measures, units and code points are below 4,294,967,296. A number written in
it may be beyond the limit of exact arithmetic: the value is then of the wrong shape. The length of
a text or a list, the number of factors and the number of rows are indices of the machine
(`ReqVal.index`). -/
inductive ReqVal.Named : ReqVal → Prop where
  | bool {b : Bool} : ReqVal.Named (.bool b)
  | num {q : ℚ} (h : NumSized q) : ReqVal.Named (.num q)
  | text {ps : List Nat} (h : ∀ p ∈ ps, p < nameLimit) : ReqVal.Named (.text ps)
  | amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} (h : NumSized n)
      (hf : ∀ f ∈ fs, f.1.Named ∧ f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2) :
      ReqVal.Named (.amount n fs)
  | ratio {n : ℚ} {u : RatioUnit} (h : NumSized n) : ReqVal.Named (.ratio n u)
  | range {a b : ReqVal} (ha : ReqVal.Named a) (hb : ReqVal.Named b) : ReqVal.Named (.range a b)
  | list {items : List ReqVal} (hi : ∀ x ∈ items, ReqVal.Named x) : ReqVal.Named (.list items)
  | rows {n : Nat} : ReqVal.Named (.rows n)

/-- The parts of a request value: the ends of a range and the items of a list. -/
def ReqVal.parts : ReqVal → List ReqVal
  | .range a b => [a, b]
  | .list items => items
  | _ => []

/-- A request value is a value of another, or the same. -/
def ReqVal.Sub (y x : ReqVal) : Prop := Relation.ReflTransGen (fun a b => a ∈ b.parts) y x

/-- The values of a request and their subvalues. -/
def Ctx.reqVals (c : Ctx) : Set ReqVal := {y | ∃ k x, c.req k = some x ∧ y.Sub x}

/-- The keys that a request names: the empty key, its keys and the keys of the amounts of its values,
with all their prefixes (the instances that the Rust holds a path of). -/
def Ctx.reqPaths (c : Ctx) : Set Key :=
  {k | k = [] ∨ (∃ k0 x, c.req k0 = some x ∧ k <+: k0) ∨
    ∃ y ∈ c.reqVals, ∃ n fs f, y = .amount n fs ∧ f ∈ fs ∧ k <+: f.1}

mutual

/-- The number of cells that reading a supplied value adds to the heap, at most: a part of the work
of a call (`Works`), no limit of a request. A path of an amount adds a cell for each
of its parts, and a few more. -/
def ReqVal.cost : ReqVal → Nat
  | .bool _ => 4
  | .num _ => 4
  | .text _ => 4
  | .amount _ fs => 16 + (fs.map fun f => 8 * (f.1.length + 3)).sum
  | .ratio _ _ => 24
  | .range a b => 16 + a.cost + b.cost
  | .list items => 16 + 2 * items.length + ReqVal.costs items
  | .rows n => 16 + 8 * n

def ReqVal.costs : List ReqVal → Nat
  | [] => 0
  | x :: xs => x.cost + ReqVal.costs xs

end

/-- The cells of the values of a request are at most `cells`: each key of the request once. -/
def Ctx.RequestCostWithin (c : Ctx) (cells : Nat) : Prop :=
  ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
    (ks.map fun k => ((c.req k).map ReqVal.cost).getD 0).sum ≤ cells

/-- The cells of the values of a request: the least number that they are within (`0` for a request
that is not finite, which no context of the functions has). -/
noncomputable def Ctx.requestCost (c : Ctx) : Nat := sInf {n | c.RequestCostWithin n}

/-- The number of keys that a request names (`reqPaths`; `0` when they are not finite, which they are
for every context of the functions). -/
noncomputable def Ctx.requestPaths (c : Ctx) : Nat := c.reqPaths.ncard

/-- The number of a value that the Rust holds in an index: the length of a text or a list, the number
of factors or the number of rows. -/
def ReqVal.index : ReqVal → Nat
  | .text ps => ps.length
  | .amount _ fs => fs.length
  | .list items => items.length
  | .rows n => n
  | _ => 0

/-- The largest number of a request that the Rust holds in an index: a position of a key that it
names, or the number of a value (`ReqVal.index`). It is `0` when there is none. -/
noncomputable def Ctx.requestIndex (c : Ctx) : Nat :=
  sInf {n | (∀ k ∈ c.reqPaths, ∀ j, Segment.position j ∈ k → j ≤ n) ∧ ∀ y ∈ c.reqVals, y.index ≤ n}

/-- The work of a request: the keys that it names, its values with their parts, each once, and the
largest number that it holds in an index. -/
noncomputable def Ctx.requestWork (c : Ctx) : Nat :=
  c.requestPaths + c.reqVals.ncard + c.requestIndex

/-- The request of a context is finite, and the numbers of its keys and values that name something of
a program are named. No size of it is a limit: a request that asks more indices than the machine
has (`Ctx.requestWork`) is a stop of the calls (`Answering`). -/
def Ctx.RequestRepresentable (c : Ctx) : Prop :=
  (∃ ks : List Key, ∀ k, c.req k ≠ none → k ∈ ks) ∧
    ∀ k rv, c.req k = some rv → k.Named ∧ rv.Named

/-- A context that the functions take: its program, the annotations of its plan and its request. -/
def Ctx.Representable (c : Ctx) : Prop :=
  c.prog.Representable ∧ Annotations.Representable c.prog c.ann ∧ c.RequestRepresentable

/-! ## The work of planning

`plan`, the list check and the preparation of a run hold each item of a program and its evidence in
vectors, and count the items before they start. The work of planning is that count. It is linear in the
items; no product of two counts is in it. -/

/-- The measures and the definitions that a dimension or a set of a type names are at most `n`. -/
def Meas.Below (n : Nat) : Meas → Prop
  | .ratio => True
  | .dimension d => ∀ m ∈ d.support, m ≤ n

def RangeOf.Below (n : Nat) : RangeOf → Prop
  | .number => True
  | .measure m => m.Below n

def Part.Below (n : Nat) : Part → Prop
  | .measure m => m.Below n
  | _ => True

def KeyPart.Below (n : Nat) : KeyPart → Prop
  | .plain h => h.Below n
  | .range h => h.Below n

def Elem.Below (n : Nat) : Elem → Prop
  | .measure m => m.Below n
  | .range r => r.Below n
  | .inst s => ∀ d ∈ s, d ≤ n
  | .row d => d ≤ n
  | _ => True

def Ty.Below (n : Nat) : Ty → Prop
  | .elem e => e.Below n
  | .list e => e.Below n
  | .keyed s ps => (∀ d ∈ s, d ≤ n) ∧ ∀ p ∈ ps, p.Below n

/-- The measures and the definitions that the types of an expression itself name, and the definitions
that its operand may be an instance of, are at most `n`, and so are its parts. -/
def Expr.Below (n : Nat) (e : Expr) : Prop :=
  e.parts.length ≤ n ∧
    match e with
    | .project _ _ ds t => (∀ d ∈ ds, d ≤ n) ∧ t.Below n
    | .choose _ _ t => t.Below n
    | .violate _ _ t => t.Below n
    | .list _ t => t.Below n
    | .sum _ _ t => t.Below n
    | _ => True

/-- The number of expressions of a program, each once: the length of the shortest list that has them
all (`0` for a program with no finite list of them, which none of the data format is). -/
noncomputable def Program.expressions (P : Program) : Nat :=
  sInf {n | ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length ≤ n}

/-- The least number that bounds what the types of a program name and the parts of each of its
expressions (`Expr.Below`), and at least 2, the parts of an expression that holds no list of them. Two
sets of definitions or two dimensions of types that a program names are together at most twice this. -/
noncomputable def Program.largest (P : Program) : Nat :=
  sInf {n | 2 ≤ n ∧ (∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below n) ∧ ∀ e, P.HasExpr e → e.Below n}

/-- The members of the definitions of a program together. -/
def Program.memberCount (P : Program) : Nat := (P.definitions.map fun D => D.members.length).sum

/-- The tables of units of the definitions of a program together. -/
def Program.tableCount (P : Program) : Nat := (P.definitions.map fun D => D.tables.length).sum

/-- The rows of the tables of units of a program together. -/
def Program.rowCount (P : Program) : Nat :=
  (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum

/-- The largest row binding vector. A row captures only the bindings on its own
list member. No planner or evaluation buffer concatenates different members' vectors. -/
def Program.rowArgumentCount (P : Program) : Nat :=
  (P.definitions.flatMap fun D => D.members.map fun m => m.rowArguments.length).toFinset.sup id

theorem Program.rowArgumentCount_le {P : Program} {n : Nat} :
    P.rowArgumentCount ≤ n ↔ ∀ D ∈ P.definitions, ∀ m ∈ D.members, m.rowArguments.length ≤ n := by
  simp [Program.rowArgumentCount, Finset.sup_le_iff]
  constructor
  · exact fun h D hd m hm => h _ D hd m hm rfl
  · rintro h _ D hd m hm rfl
    exact h D hd m hm

/-- The items of a program. Two dimensions or two sets merge in one vector, so the measures and
`Program.largest` count twice. -/
noncomputable def Program.size (P : Program) : Nat :=
  P.definitions.length + 2 * P.measures.length + P.memberCount + P.tableCount +
    P.rowCount + P.expressions + 2 * P.largest + P.rowArgumentCount

/-- The work of planning a program with its evidence: its items, an entry of the evidence for each
member, two for each row (its tree and its rank), and twice the nodes of the trees at its spots, which
the table of the evidence holds and the planner walks. -/
noncomputable def planWork (P : Program) (A : Annotations) : Nat :=
  P.size + P.memberCount + 2 * P.rowCount + 2 * Annotations.spotNodes P A

/-- The nodes of the evidence are fewer than this when the machine has room for it: fewer than the
data format holds, and within a 64th of the indices. -/
def nodeLimit : Nat := min nameLimit (wordLimit / 64)

/-- The machine has room for a program of the data format: the indices that its items ask. -/
def Program.Fits (P : Program) : Prop := 64 * P.size < wordLimit ∧ P.Representable

/-- The machine has room for evidence of the data format (`Annotations.Representable`). -/
def Annotations.Fits (P : Program) (A : Annotations) : Prop :=
  Annotations.SpotsNamed P A ∧ Annotations.spotNodes P A < nodeLimit ∧ Annotations.OnSpots P A

/-- A machine with the indices that the work of planning asks has room for the program and its
evidence. -/
theorem fits_of_planWork {P : Program} {A : Annotations} (hP : P.Representable)
    (hA : Annotations.Representable P A) (h : 64 * planWork P A < wordLimit) :
    P.Fits ∧ Annotations.Fits P A := by
  unfold planWork at h
  have := hA.2.1
  have hword : 64 ≤ wordLimit := by
    unfold wordLimit
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨by omega, hP⟩, hA.1, ?_, hA.2.2⟩
  unfold nodeLimit
  omega

/-- The machine has room for the program and the evidence of a context that the functions take. -/
def Ctx.Fits (c : Ctx) : Prop :=
  c.prog.Fits ∧ Annotations.Fits c.prog c.ann ∧ c.RequestRepresentable

end Lemma.Ir
