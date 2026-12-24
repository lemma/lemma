module
public import Specification.Link.Admission
public import Specification.Ir.Artifact

/-! The stored artifact that Rust data are.

`artifactOf` reads a program and its annotations as the tables of `Ir.Artifact`: every table entry
by entry, every `usize`, `i64`, `i128` and `u32` by its value. It is total and assumes nothing of
the data. The hash index `exprs.slots` is no part of the artifact. `defectOf` reads a reason of
`plan::admission::Invalid` as the defect of the same name. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The defect that a reason of `plan::admission::Invalid` names. -/
def defectOf : plan.admission.Invalid → Defect
  | .Program => .program
  | .Member => .member
  | .Tables => .tables
  | .Rows => .rows
  | .Table => .table
  | .Unit => .unit
  | .Count => .count
  | .Factors => .factors
  | .Dimension => .dimension
  | .Annotation i => .annotation i.val
  | .DuplicateTarget => .duplicateTarget
  | .Target => .target
  | .Expression i => .expression i.val
  | .Unnumbered => .unnumbered

def storedMeas : ir.syntax.Meas → Stored.Meas
  | .Ratio => .ratio
  | .Dimension v => .dimension (v.val.map fun x => (x.1.val, x.2.val))

def storedRange : ir.syntax.RangeOf → Stored.RangeOf
  | .Number => .number
  | .Measure m => .measure (storedMeas m)

def storedPart : ir.syntax.Part → Stored.Part
  | .Boolean => .boolean
  | .Number => .number
  | .Text => .text
  | .Measure m => .measure (storedMeas m)

def storedKeyPart : ir.syntax.KeyPart → Stored.KeyPart
  | .Plain h => .plain (storedPart h)
  | .Range h => .range (storedPart h)

def storedElem : ir.syntax.Elem → Stored.Elem
  | .Boolean => .boolean
  | .Number => .number
  | .Text => .text
  | .Measure m => .measure (storedMeas m)
  | .Range r => .range (storedRange r)
  | .Inst v => .inst (ids v)
  | .Row d => .row d.val

def storedTy : ir.syntax.Ty → Stored.Ty
  | .Elem e => .elem (storedElem e)
  | .List e => .list (storedElem e)
  | .Keyed v ps => .keyed (ids v) (ps.val.map storedKeyPart)

def storedNumber : math.rationals.Rational → Stored.Number
  | .Small x => .small x.numerator.val x.denominator.val
  | .Large x => .large x.negative (x.numerator.limbs.val.map (·.val))
      (x.denominator.limbs.val.map (·.val))

def storedNode : ir.program.Node → Stored.Node
  | .Boolean b => .boolean b
  | .Number r => .number (storedNumber r)
  | .Text v => .text (v.val.map (·.val))
  | .Given l f => .given l.val (f.map (·.val))
  | .SelfInstance => .self
  | .Name l => .«name» l.val
  | .Binder k => .binder k.val
  | .Project e l ds ty => .project e.val l.val (ids ds) (storedTy ty)
  | .Apply d n args => .apply d.val n.val (args.val.map fun x => (x.label.val, x.expr.val))
  | .Unit fs => .unit (fs.val.map fun f =>
      (f.instance.val, f.measure.val, f.unit.val, f.exponent.val))
  | .Prim op xs => .prim (opIr op) (ids xs)
  | .Range x y => .range x.val y.val
  | .Lower x => .lower x.val
  | .Upper x => .upper x.val
  | .Member x y => .member x.val y.val
  | .And xs => .and (ids xs)
  | .Or xs => .or (ids xs)
  | .Choose d bs ty => .choose d.val (bs.val.map fun b => (b.condition.val, b.value.val))
      (storedTy ty)
  | .Violate g args ty => .violate g.val (ids args) (storedTy ty)
  | .List xs e => .list (ids xs) (storedElem e)
  | .Append x y => .append x.val y.val
  | .Map x y => .map x.val y.val
  | .Filter x y => .filter x.val y.val
  | .Sort x y d => .sort x.val y.val (directionIr d)
  | .Find x y => .find x.val y.val
  | .Any x y => .any x.val y.val
  | .All x y => .all x.val y.val
  | .Sum x y e => .sum x.val y.val (storedElem e)
  | .Product x y => .product x.val y.val
  | .Top x y => .top x.val y.val
  | .First x => .first x.val
  | .Last x => .last x.val
  | .Unique x => .unique x.val
  | .Index x => .index x.val
  | .Lookup t ks => .lookup t.val (ids ks)
  | .SizeOf m u => .sizeOf m.val u.val
  | .IsVeto x => .isVeto x.val

def storedMember (m : ir.program.Member) : Stored.Member :=
  { label := m.label.val, ty := storedTy m.ty, about := m.about.val, expr := m.expr.val,
    rowArguments := m.row_arguments.val.map fun x => (x.1.val, x.2.val) }

def storedRow (r : ir.program.UnitRow) : Stored.UnitRow :=
  { «name» := r.name.val, size := r.size.val }

def storedTable (t : ir.program.Table) : Stored.Table :=
  { measure := t.measure.val, rows := t.rows.val.map storedRow }

def storedDefinition (d : ir.program.Definition) : Stored.Definition :=
  { members := d.members.val.map storedMember, key := ids d.key,
    tables := d.tables.val.map storedTable }

def storedMeasure : ir.program.MeasureDecl → MeasureDecl
  | .Own => .own
  | .Derived v => .derived (v.val.map fun x => (x.1.val, x.2.val))

/-- The artifact that Rust data are: every table read entry by entry, every `usize`, `i64`, `i128`
and `u32` by its value. Total. The index `exprs.slots` is no part of it. -/
def artifactOf (p : ir.program.Program) (a : ir.annotations.Annotations) : Artifact :=
  { definitions := p.definitions.val.map storedDefinition
    measures := p.measures.val.map storedMeasure
    root := p.root.val
    nodes := p.exprs.nodes.val.map storedNode
    annNodes := a.nodes.val.map fun n =>
      { rank := n.rank.val, layer := n.layer.val, parts := ids n.parts }
    members := a.members.val.map fun e =>
      { definition := e.definition.val, label := e.label.val, root := e.root.val }
    sizes := a.sizes.val.map fun e =>
      { definition := e.definition.val, measure := e.measure.val, unit := e.unit.val,
        root := e.root.val }
    unitRanks := a.unit_ranks.val.map fun e =>
      { definition := e.definition.val, measure := e.measure.val, unit := e.unit.val,
        rank := e.rank.val } }

end Lemma.Link
