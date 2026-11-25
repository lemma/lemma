import Specification.Written

/-! What a tree of the generated types means, and what numbering does with it.

A tree is its terms in postfix order. With `EvalMeans` this says that the Rust computes the meaning
of a tree. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open ir.program evaluation.request planning planning.rejections

/-! ## Postfix -/

/-- The number of the parts of a term. -/
def partCount : ir.tree.Form → Nat
  | .Primitive _ n => n.val
  | .Junction _ n => n.val
  | .Choose n => 1 + 2 * n.val
  | .Probe => 1
  | .Project _ _ => 1
  | .List n => n.val
  | .End _ => 1
  | .Each _ _ => 1
  | .Quantity q => if q.owned then 1 else 0
  | .Magnitude _ _ => 1
  | .Keep _ n _ => n.val
  | .Fresh f => f.operands.val + if f.owned then 1 else 0
  | .Sum s => if s.owned then 2 else 1
  | .Apply a => a.arguments.val.countP (·.literal.isNone) + a.implicits.val.length
  | _ => 0

/-- A literal argument of one of the first definitions. -/
def LiteralAt (ds : List ir.tree.Definition) (before f k : Nat) : Prop :=
  f < before ∧ ∃ d, ds[f]? = some d ∧ k < d.literals.val.length

/-- A list operator has one of the first bodies, and an application has literal arguments that its
definition lists, which is one of the first. -/
def Refers (ds : List ir.tree.Definition) (before bodies : Nat) : ir.tree.Form → Prop
  | .Each _ b => b.val < bodies
  | .Sum s => s.body.val < bodies
  | .Apply a => ∀ x ∈ a.arguments.val, ∀ k, x.literal = some k →
      LiteralAt ds before a.definition.val k.val
  | _ => True

/-- The terms are so many trees, one after another, with the first bodies and the literal arguments
of the first definitions. -/
inductive Trees (ds : List ir.tree.Definition) (before bodies : Nat) :
    List ir.tree.Term → Nat → Prop
  | nil : Trees ds before bodies [] 0
  | term {ts t k} : Refers ds before bodies t.form →
      Trees ds before bodies ts (k + partCount t.form) →
      Trees ds before bodies (ts ++ [t]) (k + 1)

/-- The defaults, the owners, the conditions of predicates, the bodies, the providers, the scales and
the literal arguments are each one tree. The body of a list operator has only the bodies before it.
All have only literal arguments of the definitions before this one. -/
structure DefinitionWhole (ds : List ir.tree.Definition) (before : Nat) (t : ir.tree.Definition) :
    Prop where
  operators : ∀ (i : Nat) body, t.bodies.val[i]? = some body → Trees ds before i body.terms.val 1
  defaults : ∀ x ∈ t.parameters.val, ∀ e, x.default = some e →
    Trees ds before t.bodies.val.length e.val 1
  owners : ∀ x ∈ t.parameters.val, ∀ e, x.owner = some e →
    Trees ds before t.bodies.val.length e.val 1
  predicates : ∀ x ∈ t.parameters.val, ∀ c ∈ x.predicates.val,
    Trees ds before t.bodies.val.length c.condition.val 1
  bodies : ∀ o ∈ t.outlets.val, Trees ds before t.bodies.val.length o.body.val 1
  providers : ∀ b ∈ t.providers.val, Trees ds before t.bodies.val.length b.term.val 1
  scales : ∀ s ∈ t.scales.val, Trees ds before t.bodies.val.length s.term.val 1
  literals : ∀ l ∈ t.literals.val, Trees ds before t.bodies.val.length l.terms.val 1

/-! ## The terms of a tree, in the order in which they are written -/

def parameterTerms (x : ir.tree.Parameter) : List ir.tree.Term :=
  ((x.default.toList ++ x.owner.toList).flatMap (·.val)) ++
    x.predicates.val.flatMap (·.condition.val)

def definitionTerms (d : ir.tree.Definition) : List ir.tree.Term :=
  d.bodies.val.flatMap (·.terms.val) ++ d.parameters.val.flatMap parameterTerms ++
    d.outlets.val.flatMap (·.body.val) ++ d.providers.val.flatMap (·.term.val) ++
    d.scales.val.flatMap (·.term.val) ++ d.literals.val.flatMap (·.terms.val)

def rootTerms (t : ir.tree.Program) : List ir.tree.Term := t.implicits.val.flatMap (·.root.val)

def programTerms (t : ir.tree.Program) : List ir.tree.Term :=
  t.definitions.val.flatMap definitionTerms ++ rootTerms t

/-! ## Everything is used -/

/-- The body of a list operator. -/
def bodyOf : ir.tree.Form → Option Nat
  | .Each _ b => some b.val
  | .Sum s => some s.body.val
  | _ => none

/-- A literal argument that a definition lists is one of an application in the program. -/
def LiteralUsed (t : ir.tree.Program) (f k : Nat) : Prop :=
  ∃ x ∈ programTerms t, ∃ a, x.form = .Apply a ∧ a.definition.val = f ∧
    ∃ b ∈ a.arguments.val, ∃ n, b.literal = some n ∧ n.val = k

/-- The unit has a scale that definitions give. -/
def IsDynamicUnit (t : ir.tree.Program) (F u : Nat) : Prop :=
  ∃ f : ir.tree.Family, t.families.val[F]? = some f ∧ f.units.val[u]? = some .Dynamic

/-- The tree has no part that nothing uses. -/
structure Used (t : ir.tree.Program) : Prop where
  /-- The list operators of a definition have its bodies in order, each body once. -/
  operators : ∀ d ∈ t.definitions.val, (definitionTerms d).filterMap (fun x => bodyOf x.form) =
    List.range d.bodies.val.length
  /-- Only a parameter with a measure in its type has an owner. -/
  owners : ∀ d ∈ t.definitions.val, ∀ x ∈ d.parameters.val, measureOf x.declared = none →
    x.owner = none
  /-- Definitions give scales only to dynamic units. -/
  scales : ∀ d ∈ t.definitions.val, ∀ s ∈ d.scales.val, IsDynamicUnit t s.family.val s.unit.val
  /-- Every literal argument that a definition lists is one of some application. -/
  literals : ∀ (f : Nat) (d : ir.tree.Definition) (k : Nat), t.definitions.val[f]? = some d →
    k < d.literals.val.length → LiteralUsed t f k

/-- The definitions are whole, and the root bindings are each one tree, which may have literal
arguments of all definitions. Everything is used. -/
structure Whole (t : ir.tree.Program) : Prop extends Used t where
  implicits : ∀ i ∈ t.implicits.val,
    Trees t.definitions.val t.definitions.val.length 0 i.root.val 1
  definitions : ∀ (i : Nat) d, t.definitions.val[i]? = some d →
    DefinitionWhole t.definitions.val i d

/-! ## Meaning -/

/-- A list operator of a tree is one of the meaning. -/
inductive TreeList : ir.tree.ListOperator → Meaning.ListOperator → Prop
  | map : TreeList .Map .map
  | filter : TreeList .Filter .filter
  | sort {d} : TreeList (.Sort d) (.sort d)
  | find : TreeList .Find .find
  | junction {β} : TreeList (.Junction β) (.junction β)
  | sum {k} : TreeList (.Sum (writtenAmount k)) (.sum k)
  | product {k} : TreeList (.Product (writtenAmount k)) (.product k)
  | unique : TreeList .Unique .unique
  | index : TreeList .Index .index

/-- Where terms are: the definitions of the program, how many are before theirs, the bodies of their
definition, and the number of its parameters. -/
structure TreeSite where
  definitions : List ir.tree.Definition
  before : Nat
  bodies : List ir.tree.Body
  count : Nat

/-- Where the terms of a definition are. -/
def siteOf (ds : List ir.tree.Definition) (before : Nat) (d : ir.tree.Definition) : TreeSite :=
  ⟨ds, before, d.bodies.val, d.parameters.val.length⟩

mutual

/-- A term of a tree of a site is with these parts a term of the meaning. Types have no meaning of
their own. A literal argument is a tree of the definition that is applied, and no part. -/
inductive Composes : TreeSite → ir.tree.Form → List Meaning.Term → Meaning.Term → Prop
  | boolean {S b} : Composes S (.Boolean b) [] (.boolean b)
  | number {S r} : Composes S (.Number r) [] (.number (rational r))
  | ratio {S r} : Composes S (.Ratio r) [] (.ratio (rational r))
  | text {S} {t : alloc.vec.Vec U32} : Composes S (.Text t) [] (.text (pointsOf t.val))
  | date {S d} : Composes S (.Date d) [] (.date (dateOf d.date) d.placed)
  | time {S t} : Composes S (.Time t) [] (.time (timeOf t.time) t.placed)
  | instant {S} : Composes S .Instant [] .instant
  | parameter {S} {l : Usize} : l.val < S.count → Composes S (.Read l) [] (.parameter l.val)
  | result {S} {l : Usize} {r : Nat} : l.val = S.count + r → Composes S (.Read l) [] (.result r)
  | binder {S} {k : Usize} : Composes S (.Binder k) [] (.binder k.val)
  | primitive {S op n es} : n.val = es.length →
      Composes S (.Primitive (writtenOperator op) n) es (.primitive op es)
  | junction {S β n es} : n.val = es.length → Composes S (.Junction β n) es (.junction β es)
  | choose {S n d bs} : n.val = bs.length →
      Composes S (.Choose n) (d :: bs.flatMap fun b => [b.1, b.2]) (.choose d bs)
  | veto {S kind} {m : Usize} : Composes S (.Veto (writtenVeto kind) m) [] (.veto kind m.val)
  | isVeto {S e} : Composes S .Probe [e] (.isVeto e)
  | self {S} : Composes S .Own [] .self
  | project {S label ds e} : Composes S (.Project label ds) [e] (.project e label.val)
  | list {S n es} : n.val = es.length → Composes S (.List n) es (.list es)
  | end' {S last e} : Composes S (.End last) [e] (.end last e)
  | each {S op op' b body e T} : S.bodies[b.val]? = some body → TreeList op op' →
      TreeTerms S body.terms.val [T] →
      Composes S (.Each op b) [e] (.each op' e T)
  | quantity {S} {q : ir.tree.Quantity} : q.owned = false → Composes S (.Quantity q) []
      (.quantity (rational q.number) q.family.val q.unit.val none)
  | owned {S} {q : ir.tree.Quantity} {e} : q.owned = true → Composes S (.Quantity q) [e]
      (.quantity (rational q.number) q.family.val q.unit.val (some e))
  | magnitude {S F u e} : Composes S (.Magnitude F u) [e] (.magnitude e F.val u.val)
  | keep {S op n j es} : n.val = es.length →
      Composes S (.Keep (writtenOperator op) n j) es (.keep op es j.val)
  | fresh {S} {f : ir.tree.Fresh} {op es} : f.operator = writtenOperator op →
      f.operands.val = es.length → f.owned = false →
      Composes S (.Fresh f) es (.fresh op es f.family.val none)
  | freshOwned {S} {f : ir.tree.Fresh} {op es e} : f.operator = writtenOperator op →
      f.operands.val = es.length → f.owned = true →
      Composes S (.Fresh f) (e :: es) (.fresh op es f.family.val (some e))
  | total {S} {s : ir.tree.Sum} {body e T} : s.owned = false → S.bodies[s.body.val]? = some body →
      TreeTerms S body.terms.val [T] →
      Composes S (.Sum s) [e] (.total s.family.val none e T)
  | totalOwned {S} {s : ir.tree.Sum} {body e ω T} : s.owned = true →
      S.bodies[s.body.val]? = some body → TreeTerms S body.terms.val [T] →
      Composes S (.Sum s) [e, ω] (.total s.family.val (some ω) e T)
  | implicit {S g} : Composes S (.Implicit g) [] (.implicit g.val)
  | apply {S f n xs gs args providers} :
      xs.val.map (fun x => (x.parameter.val, x.literal.isSome)) =
        args.map (fun a => (a.1, a.2.1)) →
      gs.val.map (·.val) = providers.map (·.1) →
      Refers S.definitions S.before S.bodies.length (.Apply ⟨f, n, xs, gs⟩) →
      (∀ (i : Nat) (x : ir.tree.Argument) (a : Nat × Bool × Meaning.Term) (k : Usize)
        (d : ir.tree.Definition) (l : ir.tree.Literal), xs.val[i]? = some x → args[i]? = some a →
        x.literal = some k → S.definitions[f.val]? = some d → d.literals.val[k.val]? = some l →
        TreeTerms (siteOf S.definitions f.val d) l.terms.val [a.2.2]) →
      Composes S (.Apply ⟨f, n, xs, gs⟩)
        ((args.filter fun a => !a.2.1).map (·.2.2) ++ providers.map (·.2))
        (.apply f.val n.val args providers)

/-- The terms are these trees, one after another. -/
inductive TreeTerms : TreeSite → List ir.tree.Term → List Meaning.Term → Prop
  | nil {S} : TreeTerms S [] []
  | term {S ts t others parts T} :
      TreeTerms S ts (others ++ parts) →
      Composes S t.form parts T →
      TreeTerms S (ts ++ [t]) (others ++ [T])

end

/-- The terms are a tree. -/
def TreeTerm (S : TreeSite) (ts : List ir.tree.Term) (T : Meaning.Term) : Prop :=
  TreeTerms S ts [T]

/-- A parameter of a tree. -/
structure TreeParameter (S : TreeSite) (x : ir.tree.Parameter) (q : Meaning.Parameter) : Prop where
  label : x.label.val = q.label
  measure : match measureOf x.declared, q.measure with
    | none, none => True
    | some m, some (F, ω) => m.family.val = F ∧ match x.owner, ω with
      | none, none => True
      | some e, some t => TreeTerm S e.val t
      | _, _ => False
    | _, _ => False
  list : x.declared.list.isSome = q.list
  rows : (rowDefinition x.declared).map (·.val) = q.rows
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => TreeTerm S e.val t
    | _, _ => False
  predicates : List.Forall₂ (fun c r => c.message.val = r.message ∧
    TreeTerm S c.condition.val r.condition) x.predicates.val q.predicates

/-- The trees are of a definition, with so many definitions before it. -/
structure TreeDefinition (ds : List ir.tree.Definition) (before : Nat) (d : ir.tree.Definition)
    (D : Meaning.Definition) : Prop where
  operators : ∀ (i : Nat) body, d.bodies.val[i]? = some body → Trees ds before i body.terms.val 1
  parameters : List.Forall₂ (TreeParameter (siteOf ds before d)) d.parameters.val D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    TreeTerm (siteOf ds before d) o.body.val r.body) d.outlets.val
    D.results
  providers : List.Forall₂ (fun b x => b.implicit.val = x.1 ∧
    TreeTerm (siteOf ds before d) b.term.val x.2) d.providers.val
    D.providers

/-- The definition gives scales that are whole, its owners are, and its literal arguments: what a
meaning says nothing of. -/
structure SizesWhole (ds : List ir.tree.Definition) (before : Nat) (d : ir.tree.Definition) :
    Prop where
  owners : ∀ x ∈ d.parameters.val, ∀ e, x.owner = some e →
    Trees ds before d.bodies.val.length e.val 1
  scales : ∀ s ∈ d.scales.val, Trees ds before d.bodies.val.length s.term.val 1
  literals : ∀ l ∈ d.literals.val, Trees ds before d.bodies.val.length l.terms.val 1

/-- The scales that definitions give, with the positions of the definitions. -/
def scalesOf (ds : List ir.tree.Definition) :
    List (Nat × ir.tree.Definition × ir.tree.DefinedScale) :=
  ds.zipIdx.flatMap fun x => x.1.scales.val.map fun s => (x.2, x.1, s)

/-- A scale of a tree: a literal, or those that definitions give. -/
inductive TreeScale (ds : List ir.tree.Definition) (F u : Nat) : ir.tree.Scale → Meaning.Scale → Prop
  | literal {q} : TreeScale ds F u (.Literal q) (.literal (rational q))
  | dynamic {xs} : List.Forall₂ (fun a x => a.1 = x.1 ∧
      TreeTerm (siteOf ds a.1 a.2.1) a.2.2.term.val x.2)
      ((scalesOf ds).filter fun a => a.2.2.family.val = F ∧ a.2.2.unit.val = u) xs →
      TreeScale ds F u .Dynamic (.dynamic xs)

/-- The trees are of a program. -/
structure TreeProgram (t : ir.tree.Program) (P : Meaning.Program) : Prop where
  root : t.root.val = P.root
  precision : P.precision = precision
  sizes : ∀ (i : Nat) d, t.definitions.val[i]? = some d → SizesWhole t.definitions.val i d
  /-- A meaning says nothing of a part that nothing uses. -/
  used : Used t
  families : t.families.val.length = P.families.length ∧
    ∀ (F : Nat) f scales, t.families.val[F]? = some f → P.families[F]? = some scales →
      f.units.val.length = scales.length ∧ ∀ (u : Nat) s s', f.units.val[u]? = some s →
        scales[u]? = some s' → TreeScale t.definitions.val F u s s'
  implicits : List.Forall₂ (fun i e =>
    TreeTerm ⟨t.definitions.val, t.definitions.val.length, [], 0⟩ i.root.val e) t.implicits.val
    P.implicits
  definitions : t.definitions.val.length = P.definitions.length ∧
    ∀ (i : Nat) d D, t.definitions.val[i]? = some d → P.definitions[i]? = some D →
      TreeDefinition t.definitions.val i d D

/-! ## Propositions -/

/-- Terms are the trees of one list of terms of the meaning at most. -/
def TreesUnique : Prop := ∀ S ts Ts Ts', TreeTerms S ts Ts → TreeTerms S ts Ts' → Ts = Ts'

/-- Whatever has a meaning is whole. -/
def MeaningWhole : Prop := ∀ t P, TreeProgram t P → Whole t

/-- Whatever is whole has a meaning. -/
def WholeMeans : Prop := ∀ t, Whole t → ∃ P, TreeProgram t P

/-- Numbering writes down what is whole, and refuses what is not. -/
def NumberAnswers : Prop := ∀ t, (Whole t ∧ ∃ p, ir.numbering.number t = ok (some p)) ∨
  (¬ Whole t ∧ ir.numbering.number t = ok none)

/-- What trees are written down as, in a program that is not too large, is the program that they are
of. -/
def NumberWrites : Prop := ∀ t p P, ir.numbering.number t = ok (some p) → TreeProgram t P →
  p.terms.val.length ≤ planning.sizes.SIZE.val → WrittenProgram p P

/-- The meaning of a tree is what is computed of it. -/
def TreeMeans : Prop := ∀ t p rk limits plan request answer P σ,
  ir.numbering.number t = ok (some p) →
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  TreeProgram t P → WrittenRequest p request σ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧
    WrittenOut p request answer.frames.val (out e.analysis.outcome) o ∧
    Meaning.Evaluates P σ (Meaning.Instance.root P.root).frame (.result r) o

/-! ## A tree that plans always runs (12, guarantee 3) -/

/-- A tree that numbering writes down as a program that plans has a meaning, every accepted request has
one, and evaluation answers with the results of that meaning: for each result of the root definition,
in order, the analysis that is derived for it. -/
def TreesRun : Prop := ∀ t p rk limits plan request,
  ir.numbering.number t = ok (some p) → planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ P σ D answer, TreeProgram t P ∧ WrittenRequest p request σ ∧ P.definitions[P.root]? = some D ∧
    evaluation.eval ⟨plan, request⟩ = ok answer ∧
    List.Forall₂ (fun (n : Usize) q => ∃ e a, answer.entries.val[n.val]? = some e ∧
      Meaning.Derives P σ (.term (Meaning.Instance.root P.root).frame q.body) a ∧
      WrittenAnalysis p request answer.frames.val (reading e.analysis) a) answer.outlets.val D.results

/-! ## Acceptance (12, guarantee 2) -/

/-- A tree that plans is of a program that is accepted with the types it is written with. -/
def TreesAccepted : Prop := ∀ t p rk limits plan P S,
  ir.numbering.number t = ok (some p) → planning.plan p rk limits = ok (.Accepted plan) →
  TreeProgram t P → WrittenSignature p S → Meaning.Accepted P S

/-- An accepted request, of a tree that plans, has a meaning with the shapes of its types. -/
def TreesRequested : Prop := ∀ t p rk limits plan request P S,
  ir.numbering.number t = ok (some p) → planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  TreeProgram t P → WrittenSignature p S →
  ∃ σ, WrittenRequest p request σ ∧ Meaning.RequestTyped P S σ

/-! ## A valid program plans (12, guarantee 2)

The converse half: a valid program plans, when its tree is arranged as `core/src/ir/tree.rs` says, and
it is within the limits. -/

/-- A signature as a tree is written with it: what `WrittenSignature` says of a program. -/
structure TreeSignature (t : ir.tree.Program) (S : Meaning.Signature) : Prop where
  kind : ∀ (F : Nat) family, t.families.val[F]? = some family → S.kind F = writtenKind family.kind
  parameter : ∀ (f x : Nat) (d : ir.tree.Definition) (q : ir.tree.Parameter),
    t.definitions.val[f]? = some d → d.parameters.val[x]? = some q →
    S.parameter f x = writtenType d.parameters.val.length q.declared
  result : ∀ (f r : Nat) (d : ir.tree.Definition) (o : ir.tree.Outlet),
    t.definitions.val[f]? = some d → d.outlets.val[r]? = some o →
    S.result f r = writtenType d.parameters.val.length o.declared
  implicit : ∀ (g : Nat) (i : ir.tree.Implicit), t.implicits.val[g]? = some i →
    S.implicit g = writtenType 0 i.declared
  fixed : ∀ (g : Nat) (i : ir.tree.Implicit), t.implicits.val[g]? = some i →
    (S.fixed g ↔ i.fixed = true)

namespace Arranging

/-! ### Annotations

What a tree says that its meaning does not have: the type of every term, the definitions of a
projection, and the types of the variables of a body. -/

/-- The forms are the same, but for the definitions of a projection. -/
inductive SameForm : ir.tree.Form → ir.tree.Form → Prop
  | same {f} : SameForm f f
  | project {label ds ds'} : SameForm (.Project label ds) (.Project label ds')

/-- The terms are the same, but for their annotations. -/
def SameTerms (a b : alloc.vec.Vec ir.tree.Term) : Prop :=
  List.Forall₂ (fun x y => SameForm x.form y.form) a.val b.val

structure SameParameter (a b : ir.tree.Parameter) : Prop where
  label : a.label = b.label
  declared : a.declared = b.declared
  default : Option.Rel SameTerms a.default b.default
  owner : Option.Rel SameTerms a.owner b.owner
  predicates : List.Forall₂ (fun x y => x.message = y.message ∧ SameTerms x.condition y.condition)
    a.predicates.val b.predicates.val

structure SameDefinition (a b : ir.tree.Definition) : Prop where
  bodies : List.Forall₂ (fun x y => SameTerms x.terms y.terms) a.bodies.val b.bodies.val
  parameters : List.Forall₂ SameParameter a.parameters.val b.parameters.val
  outlets : List.Forall₂ (fun x y => x.label = y.label ∧ x.declared = y.declared ∧
    SameTerms x.body y.body) a.outlets.val b.outlets.val
  providers : List.Forall₂ (fun x y => x.implicit = y.implicit ∧ SameTerms x.term y.term)
    a.providers.val b.providers.val
  scales : List.Forall₂ (fun x y => x.family = y.family ∧ x.unit = y.unit ∧
    SameTerms x.term y.term) a.scales.val b.scales.val
  literals : List.Forall₂ (fun x y => SameTerms x.terms y.terms) a.literals.val b.literals.val

/-- The trees are the same, but for their annotations. -/
structure SameTree (a b : ir.tree.Program) : Prop where
  root : a.root = b.root
  families : a.families = b.families
  implicits : List.Forall₂ (fun x y => x.declared = y.declared ∧ x.fixed = y.fixed ∧
    SameTerms x.root y.root) a.implicits.val b.implicits.val
  definitions : List.Forall₂ SameDefinition a.definitions.val b.definitions.val

/-- The name of an application. -/
def nameOf : ir.tree.Form → Option Nat
  | .Apply a => some a.name.val
  | _ => none

/-- The numbers of terms count up from 0. -/
def CountUp (number : ir.tree.Form → Option Nat) (ts : List ir.tree.Term) : Prop :=
  let ns := ts.filterMap fun x => number x.form
  ns = List.range ns.length

/-- The types that a tree declares: those of parameters, of results and of implicit parameters. -/
def declaredTypes (t : ir.tree.Program) : List Ty :=
  (t.definitions.val.flatMap fun d =>
    d.parameters.val.map (·.declared) ++ d.outlets.val.map (·.declared)) ++
  t.implicits.val.map (·.declared)

/-! ### What is arranged -/

def Ascending (ns : List Usize) : Prop := ns.Pairwise fun a b => a.val < b.val

/-- The definitions of instances ascend. The order of units and of the definitions of a path does not
matter. -/
def TypeArranged (T : Ty) : Prop :=
  match T.base with
  | .Instance ds => Ascending ds.val
  | .Index x => Ascending x.definitions.val
  | _ => True

/-- A rational number is written in lowest terms, with no limb for nothing. -/
structure Lowest (r : math.rationals.Rational) : Prop where
  numerator : Trimmed r.numerator
  denominator : Trimmed r.denominator
  nonzero : natural r.denominator ≠ 0
  coprime : (natural r.numerator).Coprime (natural r.denominator)
  sign : natural r.numerator = 0 → r.negative = false

/-- A form is arranged. -/
def FormArranged : ir.tree.Form → Prop
  /- The meaning has the number, and not how it is written. -/
  | .Number r => Lowest r
  | .Ratio r => Lowest r
  | .Quantity q => Lowest q.number
  /- The offset of a date or a time that the request places has no meaning: it is replaced. -/
  | .Date d => d.placed = false → Calendar.ValidOffset (Calendar.offset d.date)
  | .Time x => x.placed = false → Calendar.ValidOffset x.time.offset.val
  /- The meaning asks that an application binds nothing twice, in whatever order. -/
  | .Apply a => Ascending (a.arguments.val.map (·.parameter)) ∧ Ascending a.implicits.val
  | _ => True

end Arranging

open Arranging

/-- How a tree is arranged, for `plan`: what its meaning does not say, and `plan` asks. -/
structure Arranged (t : ir.tree.Program) : Prop where
  /-- The names of the applications of a definition count up. The meaning asks that they are
  distinct. -/
  names : ∀ d ∈ t.definitions.val, CountUp nameOf (definitionTerms d)
  /-- So do those of the applications in the root binding terms. -/
  rootNames : CountUp nameOf (rootTerms t)
  /-- The numbers, the offsets and the applications are arranged. -/
  forms : ∀ x ∈ programTerms t, FormArranged x.form
  /-- The providers of a definition ascend. The meaning asks that they are distinct. -/
  providers : ∀ d ∈ t.definitions.val, Ascending (d.providers.val.map (·.implicit))
  /-- The definitions of a declared type ascend. The meaning has the set of them. -/
  types : ∀ T ∈ declaredTypes t, TypeArranged T
  /-- The literal scales are in lowest terms. -/
  families : ∀ f ∈ t.families.val, ∀ q, ir.tree.Scale.Literal q ∈ f.units.val → Lowest q

/-- The tree, written down as a program, is within the size of programs, but for its annotations: no
count depends on those. And the types that it needs can be written: the sum of so many lengths, and
the length of a path with so many labels more, are numbers. -/
structure Roomy (t : ir.tree.Program) (p : Program) : Prop where
  terms : p.terms.val.length ≤ sizes.SIZE.val
  scopes : p.scopes.val.length ≤ sizes.SIZE.val
  definitions : p.definitions.val.length ≤ sizes.SIZE.val
  implicits : p.implicits.val.length ≤ sizes.SIZE.val
  families : p.families.val.length ≤ sizes.SIZE.val
  lists : ∀ T ∈ declaredTypes t, ∀ n, T.list = some n → (n.val + 1) * sizes.SIZE.val ≤ Usize.max
  paths : ∀ T ∈ declaredTypes t, ∀ m path, measureOf T = some m → m.owned = .By path →
    path.labels.val.length + sizes.SIZE.val ≤ Usize.max

/-- Every premise of section 6 holds, with the ranking. -/
def PremisesHold (p : Program) (rk : Ranking) : Prop := ∀ site, failing p rk site = none

/-- A valid program, of a tree that is arranged, plans with annotations and a ranking: it is accepted,
or rejected for its size or its steps only. Every premise holds. Its size is too large only when it is
so with all annotations with which the premises hold. -/
def TreesValid : Prop := ∀ t P S,
  TreeProgram t P → TreeSignature t S → Meaning.Accepted P S → Arranged t →
  ∃ t' p' rk, SameTree t t' ∧ TreeProgram t' P ∧ ir.numbering.number t' = ok (some p') ∧
    (Roomy t p' → PremisesHold p' rk) ∧
    (∀ t'' p'' rk'', SameTree t t'' → ir.numbering.number t'' = ok (some p'') →
      Sized p'' → PremisesHold p'' rk'' → Sized p') ∧
    ∀ limits, (∃ plan, planning.plan p' rk limits = ok (.Accepted plan)) ∨
      ∃ rs, planning.plan p' rk limits = ok (.Rejected rs) ∧
        (rs.val = [⟨.Program, .Size⟩] ∨ rs.val = [⟨.Program, .Steps⟩])

end Lemma.Specification
