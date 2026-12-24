module
public import Specification.Ir.Representable

/-! The stored artifact: a program and its evidence as the tables that the data format holds.
Nothing is assumed of it.

`Artifact.Valid` is what the data format holds: one clause for each check of
`plan::admission::validate`. A `Defect` is a reason of a rejection, one for each reason of
`plan::admission::Invalid`, and `Defect.Holds` is the fault of the artifact that the reason names.
Every clause compares with `nameLimit`, but for the two defects `tables` and `rows`: the Rust finds
them where the sum of the tables or of the rows leaves a word of the machine
(`Counts::definition`, `Counts::table`), so they compare with `wordLimit`. An artifact that has a
defect is not valid (`Defect.Holds.invalid`). -/

@[expose] public section

namespace Lemma.Ir

/-! ## The stored artifact: the tables as they are written -/

namespace Stored

/-- What an amount is of, as written: the ratio, or the pairs of a measure and its exponent. -/
inductive Meas where
  | ratio
  | dimension (pairs : List (Nat × Int))

/-- What a range is of, as written. -/
inductive RangeOf where
  | number
  | measure (m : Meas)

/-- The type of a part of a key, as written. -/
inductive Part where
  | boolean | number | text
  | measure (m : Meas)

/-- The type of a part of a key, or of a range of that kind, as written. -/
inductive KeyPart where
  | plain (h : Part)
  | range (h : Part)

/-- The type of an element, as written: a set of definitions is the list of its numbers. -/
inductive Elem where
  | boolean | number | text
  | measure (m : Meas)
  | range (r : RangeOf)
  | inst (definitions : List Nat)
  | row (definition : Nat)

/-- A type, as written. -/
inductive Ty where
  | elem (e : Elem)
  | list (e : Elem)
  | keyed (definitions : List Nat) (parts : List KeyPart)

/-- A number as written: two whole numbers, or a sign and two lists of limbs of 32 bits, the least
first. -/
inductive Number where
  | small (numerator denominator : Int)
  | large (negative : Bool) (numerator denominator : List Nat)

/-- A node of the table of expressions: its parts are numbers of nodes. -/
inductive Node where
  | boolean (b : Bool)
  | number (q : Number)
  | text (points : List Nat)
  | given (label : Nat) (fallback : Option Nat)
  | self
  | name (label : Nat)
  | binder (k : Nat)
  | project (e label : Nat) (definitions : List Nat) (ty : Ty)
  | apply (definition name : Nat) (arguments : List (Nat × Nat))
  | unit (factors : List (Nat × Nat × Nat × Int))
  | prim (op : Op) (operands : List Nat)
  | range (lo hi : Nat)
  | lower (e : Nat)
  | upper (e : Nat)
  | member (x r : Nat)
  | and (operands : List Nat)
  | or (operands : List Nat)
  | choose (default : Nat) (branches : List (Nat × Nat)) (ty : Ty)
  | violate (goal : Nat) (args : List Nat) (ty : Ty)
  | list (elements : List Nat) (ty : Elem)
  | append (l₁ l₂ : Nat)
  | map (l body : Nat)
  | filter (l cond : Nat)
  | sort (l key : Nat) (dir : Direction)
  | find (l cond : Nat)
  | any (l cond : Nat)
  | all (l cond : Nat)
  | sum (l body : Nat) (ty : Elem)
  | product (l body : Nat)
  | top (l count : Nat)
  | first (l : Nat)
  | last (l : Nat)
  | unique (l : Nat)
  | index (l : Nat)
  | lookup (t : Nat) (keys : List Nat)
  | sizeOf (measure unit : Nat)
  | isVeto (operand : Nat)

/-- A member as written: its expression is the number of a node. -/
structure Member where
  label : Nat
  ty : Ty
  about : Nat
  expr : Nat
  rowArguments : List (Nat × Nat)

/-- A row of a table of units as written: its size is the number of a node. -/
structure UnitRow where
  name : Nat
  size : Nat

/-- The table of a measure, as written. -/
structure Table where
  measure : Nat
  rows : List UnitRow

/-- A definition, as written. -/
structure Definition where
  members : List Member
  key : List Nat
  tables : List Table

/-- A node of the table of annotations: its parts are numbers of nodes of that table. -/
structure AnnNode where
  rank : Nat
  layer : Nat
  parts : List Nat

/-- An entry of the evidence for a member: the root of its tree is the number of a node. -/
structure MemberAnn where
  definition : Nat
  label : Nat
  root : Nat

/-- An entry of the evidence for the size of a unit: the root of its tree is the number of a
node. -/
structure SizeAnn where
  definition : Nat
  measure : Nat
  unit : Nat
  root : Nat

/-- An entry of the evidence for the rank of a unit. -/
structure UnitRank where
  definition : Nat
  measure : Nat
  unit : Nat
  rank : Nat

end Stored

/-- A stored artifact: a program and its evidence as tables. Nothing is assumed of it. The index of
the table of expressions is no part of it: admission builds that index from the nodes. -/
structure Artifact where
  definitions : List Stored.Definition
  measures : List MeasureDecl
  root : Nat
  nodes : List Stored.Node
  annNodes : List Stored.AnnNode
  members : List Stored.MemberAnn
  sizes : List Stored.SizeAnn
  unitRanks : List Stored.UnitRank

namespace Stored

/-- The parts of a node, in the order of `plan::occurrences::part_at`. -/
def Node.parts : Node → List Nat
  | .given _ (some f) => [f]
  | .project e _ _ _ => [e]
  | .apply _ _ args => args.map (·.2)
  | .unit fs => fs.map (·.1)
  | .prim _ xs => xs
  | .and xs => xs
  | .or xs => xs
  | .range a b => [a, b]
  | .member a b => [a, b]
  | .append a b => [a, b]
  | .map a b => [a, b]
  | .filter a b => [a, b]
  | .sort a b _ => [a, b]
  | .find a b => [a, b]
  | .any a b => [a, b]
  | .all a b => [a, b]
  | .sum a b _ => [a, b]
  | .product a b => [a, b]
  | .top a b => [a, b]
  | .lower a => [a]
  | .upper a => [a]
  | .first a => [a]
  | .last a => [a]
  | .unique a => [a]
  | .index a => [a]
  | .isVeto a => [a]
  | .choose d bs _ => d :: bs.flatMap fun b => [b.1, b.2]
  | .violate _ args _ => args
  | .list xs _ => xs
  | .lookup t ks => t :: ks
  | _ => []

end Stored

/-! ## Validity: the clauses that `plan::admission::validate` decides -/

/-- A set of numbers as the data format holds it: fewer than 4,294,967,296 numbers that name
something, in ascending order, each once. -/
def IdsOk (ds : List Nat) : Prop :=
  ds.length < nameLimit ∧ (∀ d ∈ ds, d < nameLimit) ∧ ds.Pairwise (· < ·)

namespace Stored

/-- A measure as the data format holds it: the measures of a dimension name something and are in
ascending order, each once, and no exponent is zero. -/
def Meas.Ok : Meas → Prop
  | .ratio => True
  | .dimension ps => ps.length < nameLimit ∧ (∀ p ∈ ps, p.1 < nameLimit ∧ p.2 ≠ 0) ∧
      (ps.map (·.1)).Pairwise (· < ·)

/-- The type of an element as the data format holds it. -/
def Elem.Ok : Elem → Prop
  | .measure m => m.Ok
  | .range (.measure m) => m.Ok
  | .inst ds => IdsOk ds
  | .row d => d < nameLimit
  | _ => True

/-- The type of a part of a key or of its range as the data format holds it. -/
def KeyPart.Ok : KeyPart → Prop
  | .plain (.measure m) => m.Ok
  | .range (.measure m) => m.Ok
  | _ => True

/-- A type as the data format holds it. -/
def Ty.Ok : Ty → Prop
  | .elem e => e.Ok
  | .list e => e.Ok
  | .keyed ds ps => IdsOk ds ∧ ps.length < nameLimit ∧ ∀ k ∈ ps, k.Ok

/-- The natural number of limbs of 32 bits, the least first. -/
def limbsValue (ls : List Nat) : Nat := ls.foldr (fun l acc => l + 2 ^ 32 * acc) 0

/-- The limbs end in no zero: the last limb, if there is one, is not zero. -/
def Trimmed (ls : List Nat) : Prop := ∀ h : ls ≠ [], ls.getLast h ≠ 0

/-- The one representation of a number: `admission::number` and the gcd of
`unique_representation`. -/
def Number.Canonical : Number → Prop
  | .small n d => 0 < d ∧ -(2 ^ 127 : Int) < n ∧ Int.gcd n d = 1
  | .large neg n d =>
    limbsValue d ≠ 0 ∧ Trimmed n ∧ Trimmed d ∧ ¬ (neg = true ∧ limbsValue n = 0) ∧
    ¬ (limbsValue n < 2 ^ 127 ∧ limbsValue d < 2 ^ 127) ∧
    Nat.size (limbsValue n) < 32 * nameLimit ∧ Nat.size (limbsValue d) < 32 * nameLimit ∧
    Nat.gcd (limbsValue n) (limbsValue d) = 1

/-- `valid_node`, but for the counts of parts. -/
def Node.Names : Node → Prop
  | .number q => q.Canonical
  | .text ps => ps.length < nameLimit
  | .given l _ => l < nameLimit
  | .name l => l < nameLimit
  | .binder l => l < nameLimit
  | .project _ l ds ty => l < nameLimit ∧ IdsOk ds ∧ ty.Ok
  | .apply d n args => d < nameLimit ∧ n < nameLimit ∧ ∀ a ∈ args, a.1 < nameLimit
  | .unit fs => ∀ f ∈ fs, f.2.1 < nameLimit ∧ f.2.2.1 < nameLimit ∧ Exponent f.2.2.2
  | .choose _ _ ty => ty.Ok
  | .violate g _ ty => g < nameLimit ∧ ty.Ok
  | .list _ e => e.Ok
  | .sum _ _ e => e.Ok
  | .sizeOf _ _ => False
  | _ => True

/-- `valid_node` with the limit 4,294,967,295 and the gcd: fewer than 4,294,967,296 parts. -/
def Node.Fields (n : Node) : Prop := n.parts.length < nameLimit ∧ n.Names

/-- The members and the key of a definition as the data format holds them
(`declarations::members`). -/
def Definition.MembersOk (D : Definition) : Prop :=
  D.members.length < nameLimit ∧ D.key.length < nameLimit ∧ (∀ l ∈ D.key, l < nameLimit) ∧
  ∀ m ∈ D.members, m.label < nameLimit ∧ m.about < nameLimit ∧ m.ty.Ok ∧
    m.rowArguments.length < nameLimit ∧ ∀ a ∈ m.rowArguments, a.1 < nameLimit ∧ a.2 < nameLimit

end Stored

/-- The nodes of the tree of each entry of a table whose parts are earlier entries. -/
def sizesOf (parts : List (List Nat)) : List Nat :=
  parts.foldl (fun acc ps => acc ++ [1 + (ps.map fun j => acc.getD j 0).sum]) []

namespace Artifact

/-- The tables of all definitions together. -/
def tableCount (t : Artifact) : Nat := (t.definitions.map fun D => D.tables.length).sum

/-- The rows of all tables together. -/
def rowCount (t : Artifact) : Nat :=
  (t.definitions.map fun D => (D.tables.map fun T => T.rows.length).sum).sum

/-- The units of the tables, each pair of a measure and a name once. -/
def distinctUnits (t : Artifact) : Nat :=
  (t.definitions.flatMap fun D => D.tables.flatMap fun T =>
    T.rows.map fun r => (T.measure, r.name)).dedup.length

/-- The dimension of a measure of the artifact (`Program.dim`, which reads the measures only). -/
noncomputable def dim (t : Artifact) (m : Nat) : Dimension := (Program.mk [] t.measures 0).dim m

/-- The expressions of the members and of the sizes of the units, in the order of the program. -/
def roots (t : Artifact) : List Nat :=
  t.definitions.flatMap fun D =>
    D.members.map (·.expr) ++ D.tables.flatMap fun T => T.rows.map (·.size)

/-- The nodes of the tree of each node of the table of expressions. -/
def exprSizes (t : Artifact) : List Nat := sizesOf (t.nodes.map Stored.Node.parts)

/-- The nodes of the tree of each node of the table of annotations. -/
def annSizes (t : Artifact) : List Nat := sizesOf (t.annNodes.map (·.parts))

/-- The occurrences of expressions: every root with every repeated part counted again. -/
def occurrences (t : Artifact) : Nat := (t.roots.map fun r => t.exprSizes.getD r 0).sum

/-- The root of the first entry of the evidence for a member. -/
def memberRoot (t : Artifact) (d l : Nat) : Option Nat :=
  (t.members.find? fun e => e.definition == d && e.label == l).map (·.root)

/-- The root of the first entry of the evidence for the size of a unit. -/
def sizeRoot (t : Artifact) (d m u : Nat) : Option Nat :=
  (t.sizes.find? fun e => e.definition == d && e.measure == m && e.unit == u).map (·.root)

/-- The nodes of the tree of the evidence at a spot: one for a spot without an entry. -/
def treeSize (t : Artifact) : Option Nat → Nat
  | none => 1
  | some r => t.annSizes.getD r 0

/-- The nodes of the trees of the evidence at the spots, a spot without an entry counting one. -/
def trees (t : Artifact) : Nat :=
  (t.definitions.zipIdx.map fun p =>
    (p.1.members.map fun m => t.treeSize (t.memberRoot p.2 m.label)).sum +
      (p.1.tables.map fun T =>
        (T.rows.map fun r => t.treeSize (t.sizeRoot p.2 T.measure r.name)).sum).sum).sum

/-- Every entry of the evidence is at a spot of the program, and its root is a node. -/
def AtSpots (t : Artifact) : Prop :=
  (∀ e ∈ t.members, e.root < t.annNodes.length ∧ ∃ D, t.definitions[e.definition]? = some D ∧
    ∃ m ∈ D.members, m.label = e.label) ∧
  (∀ e ∈ t.sizes, e.root < t.annNodes.length ∧ ∃ D, t.definitions[e.definition]? = some D ∧
    ∃ T ∈ D.tables, T.measure = e.measure ∧ ∃ r ∈ T.rows, r.name = e.unit) ∧
  ∀ e ∈ t.unitRanks, ∃ D, t.definitions[e.definition]? = some D ∧
    ∃ T ∈ D.tables, T.measure = e.measure ∧ ∃ r ∈ T.rows, r.name = e.unit

/-- The node with the number `i` is one that the data format holds: its fields are, its parts are
earlier nodes, and no earlier node is equal to it. -/
def NodeOk (t : Artifact) (i : Nat) (n : Stored.Node) : Prop :=
  n.Fields ∧ (∀ j ∈ n.parts, j < i) ∧ ∀ j < i, t.nodes[j]? ≠ some n

/-- The node of the annotations with the number `i` is one that the data format holds: it has
fewer than 4,294,967,296 parts, and they are earlier nodes. -/
def AnnNodeOk (i : Nat) (n : Stored.AnnNode) : Prop :=
  n.parts.length < nameLimit ∧ ∀ j ∈ n.parts, j < i

/-- No two entries of the evidence are for one member, for the size of one unit, or for the rank of
one unit. -/
def TargetsDistinct (t : Artifact) : Prop :=
  (t.members.map fun e => (e.definition, e.label)).Nodup ∧
  (t.sizes.map fun e => (e.definition, e.measure, e.unit)).Nodup ∧
  (t.unitRanks.map fun e => (e.definition, e.measure, e.unit)).Nodup

/-- The artifact is one that the data format holds. Each field is one check of
`plan::admission::validate`, and no field names the word of a machine. -/
structure Valid (t : Artifact) : Prop where
  program : t.root < nameLimit ∧ t.definitions.length < nameLimit ∧
    t.measures.length < nameLimit ∧ t.nodes.length < nameLimit
  members : ∀ D ∈ t.definitions, D.MembersOk
  tables : ∀ D ∈ t.definitions, ∀ T ∈ D.tables, T.measure < nameLimit ∧ T.rows.length < nameLimit
  units : ∀ D ∈ t.definitions, ∀ T ∈ D.tables, ∀ r ∈ T.rows, r.name < nameLimit
  tableCount : t.tableCount < nameLimit
  rowCount : t.rowCount < nameLimit
  allowance : t.nodes.length + t.distinctUnits < nameLimit
  factors : ∀ m ∈ t.measures, m.Named ∧ m.Counted
  dimensions : ∀ i < t.measures.length, (t.dim i).Fits64
  nodes : ∀ i n, t.nodes[i]? = some n → t.NodeOk i n
  roots : ∀ r ∈ t.roots, r < t.nodes.length
  annNodes : ∀ i n, t.annNodes[i]? = some n → AnnNodeOk i n
  distinct : t.TargetsDistinct
  targets : t.AtSpots
  occurrences : t.occurrences < nameLimit
  trees : t.trees < nameLimit

end Artifact

/-- Why an artifact is rejected: the reasons of `plan::admission::Invalid`. -/
inductive Defect where
  | program | member | tables | rows | table | unit | count | factors | dimension
  | annotation (node : Nat)
  | duplicateTarget | target
  | expression (node : Nat)
  | unnumbered

/-- The defect is one that the artifact has. The defects `tables` and `rows` are the sums that
leave a word of the machine: the Rust reports them where `usize` would overflow. Sums that a word
holds and the data format does not are the defect `count`. -/
def Defect.Holds (t : Artifact) : Defect → Prop
  | .program => ¬ (t.root < nameLimit ∧ t.definitions.length < nameLimit ∧
      t.measures.length < nameLimit ∧ t.nodes.length < nameLimit)
  | .member => ∃ D ∈ t.definitions, ¬ D.MembersOk
  | .tables => wordLimit ≤ t.tableCount
  | .rows => wordLimit ≤ t.rowCount
  | .table => ∃ D ∈ t.definitions, ∃ T ∈ D.tables,
      ¬ (T.measure < nameLimit ∧ T.rows.length < nameLimit)
  | .unit => ∃ D ∈ t.definitions, ∃ T ∈ D.tables, ∃ r ∈ T.rows, nameLimit ≤ r.name
  | .count => nameLimit ≤ t.rowCount ∨ nameLimit ≤ t.tableCount ∨
      nameLimit ≤ t.nodes.length + t.distinctUnits
  | .factors => ∃ m ∈ t.measures, ¬ (m.Named ∧ m.Counted)
  | .dimension => ∃ i < t.measures.length, ¬ (t.dim i).Fits64
  | .annotation i => ∃ n, t.annNodes[i]? = some n ∧ ¬ Artifact.AnnNodeOk i n
  | .duplicateTarget => ¬ t.TargetsDistinct
  | .target => ¬ t.AtSpots
  | .expression i => (∃ n, t.nodes[i]? = some n ∧ ¬ t.NodeOk i n) ∨
      (i ∈ t.roots ∧ t.nodes.length ≤ i)
  | .unnumbered => nameLimit ≤ t.occurrences ∨ nameLimit ≤ t.trees

/-- A word of this machine holds every number that names something. -/
theorem nameLimit_le_wordLimit : nameLimit ≤ wordLimit := by
  unfold nameLimit wordLimit
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- Every defect is a genuine one: an artifact that has it is not valid. -/
theorem Defect.Holds.invalid {t : Artifact} {d : Defect} (h : d.Holds t) : ¬ t.Valid := by
  intro v
  cases d with
  | program => exact h v.program
  | member =>
    obtain ⟨D, hD, bad⟩ := h
    exact bad (v.members D hD)
  | tables =>
    have small := v.tableCount
    have wide := nameLimit_le_wordLimit
    simp only [Defect.Holds] at h
    omega
  | rows =>
    have small := v.rowCount
    have wide := nameLimit_le_wordLimit
    simp only [Defect.Holds] at h
    omega
  | table =>
    obtain ⟨D, hD, T, hT, bad⟩ := h
    exact bad (v.tables D hD T hT)
  | unit =>
    obtain ⟨D, hD, T, hT, r, hr, bad⟩ := h
    have := v.units D hD T hT r hr
    omega
  | count =>
    have a := v.rowCount
    have b := v.tableCount
    have c := v.allowance
    simp only [Defect.Holds] at h
    omega
  | factors =>
    obtain ⟨m, hm, bad⟩ := h
    exact bad (v.factors m hm)
  | dimension =>
    obtain ⟨i, hi, bad⟩ := h
    exact bad (v.dimensions i hi)
  | annotation i =>
    obtain ⟨n, get, bad⟩ := h
    exact bad (v.annNodes i n get)
  | duplicateTarget => exact h v.distinct
  | target => exact h v.targets
  | expression i =>
    rcases h with ⟨n, get, bad⟩ | ⟨mem, big⟩
    · exact bad (v.nodes i n get)
    · have := v.roots i mem
      omega
  | unnumbered =>
    have a := v.occurrences
    have b := v.trees
    simp only [Defect.Holds] at h
    omega

end Lemma.Ir
