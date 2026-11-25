import Proofs.ValidTrees

/-! What numbering writes a tree down as, in every respect that planning asks about: part 1 of
`TreesValid`. Nothing but the files of part 1 looks at numbering.

`NumberedAs` relates a tree and a program that is written without anything left out: every term of every
spot has a place, where its node has the scope of the spot, its type, and its form with the places of its
parts. The other nodes are the places of parameters, of request values, and of the elements of `find`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

/-! ## Forms -/

/-- The arguments of an application, whose parts are at places, and whose literal arguments are. -/
inductive PutArguments (literal : Nat → Option Usize) :
    List ir.tree.Argument → List Usize → List Argument → Prop
  | nil : PutArguments literal [] [] []
  | part {x : ir.tree.Argument} {xs a ps ys} : x.literal = none → PutArguments literal xs ps ys →
      PutArguments literal (x :: xs) (a :: ps) (⟨x.parameter, a, false⟩ :: ys)
  | literal {x : ir.tree.Argument} {xs k a ps ys} : x.literal = some k → literal k.val = some a →
      PutArguments literal xs ps ys →
      PutArguments literal (x :: xs) ps (⟨x.parameter, a, true⟩ :: ys)

/-- A list operator without terms of its own but the element of a `find`. -/
inductive PutOperator (found : Usize) : ir.tree.ListOperator → ListOperator → Prop
  | map : PutOperator found .Map .Map
  | filter : PutOperator found .Filter .Filter
  | sort {d} : PutOperator found (.Sort d) (.Sort d)
  | find : PutOperator found .Find (.Find found)
  | junction {β} : PutOperator found (.Junction β) (.Junction β)
  | sum {k} : PutOperator found (.Sum k) (.Sum (.Amount k))
  | product {k} : PutOperator found (.Product k) (.Product k)
  | unique : PutOperator found .Unique .Unique
  | index : PutOperator found .Index .Index

/-- A form is written as a term, with the places of its parts, where the bodies and the literal
arguments are, and where the term of its element is. -/
inductive Put (bodies : Nat → Option ir.numbering.Placed) (literal : Nat → Nat → Option Usize)
    (found : Usize) : ir.tree.Form → List Usize → Term → Prop
  | boolean {b} : Put bodies literal found (.Boolean b) [] (.Boolean b)
  | number {q} : Put bodies literal found (.Number q) [] (.Number q)
  | ratio {q} : Put bodies literal found (.Ratio q) [] (.Ratio q)
  | text {s} : Put bodies literal found (.Text s) [] (.Text s)
  | date {d} : Put bodies literal found (.Date d) [] (.Date d)
  | time {x} : Put bodies literal found (.Time x) [] (.Time x)
  | instant : Put bodies literal found .Instant [] .Instant
  | read {l} : Put bodies literal found (.Read l) [] (.Read l)
  | binder {k} : Put bodies literal found (.Binder k) [] (.Binder k)
  | implicit {g} : Put bodies literal found (.Implicit g) [] (.Implicit g)
  | own : Put bodies literal found .Own [] .Own
  | veto {k m} : Put bodies literal found (.Veto k m) [] (.Veto k m)
  | primitive {op n} {es : alloc.vec.Vec Usize} :
      Put bodies literal found (.Primitive op n) es.val (.Primitive op es)
  | junction {β n} {es : alloc.vec.Vec Usize} :
      Put bodies literal found (.Junction β n) es.val (.Junction β es)
  | choose {n d} {bs : alloc.vec.Vec Branch} : Put bodies literal found (.Choose n)
      (d :: bs.val.flatMap fun b => [b.condition, b.body]) (.Choose d bs)
  | probe {a} : Put bodies literal found .Probe [a] (.Probe a)
  | project {label a} {ds ds' : alloc.vec.Vec Usize} : ds'.val = ds.val →
      Put bodies literal found (.Project label ds) [a] (.Project a label ds')
  | list {n} {es : alloc.vec.Vec Usize} : Put bodies literal found (.List n) es.val (.List es)
  | end' {last a} : Put bodies literal found (.End last) [a] (.End last a)
  | each {op op' b a pl} : bodies b.val = some pl → PutOperator found op op' →
      Put bodies literal found (.Each op b) [a] (.Each ⟨op', a, pl.place, pl.scope⟩)
  | quantity {q : ir.tree.Quantity} : q.owned = false →
      Put bodies literal found (.Quantity q) [] (.Quantity ⟨q.number, q.family, q.unit, none⟩)
  | owned {q : ir.tree.Quantity} {a} : q.owned = true →
      Put bodies literal found (.Quantity q) [a] (.Quantity ⟨q.number, q.family, q.unit, some a⟩)
  | magnitude {F u a} :
      Put bodies literal found (.Magnitude F u) [a] (.Magnitude ⟨a, F, u⟩)
  | keep {op n j} {es : alloc.vec.Vec Usize} :
      Put bodies literal found (.Keep op n j) es.val (.Sized op es (.Keep j))
  | fresh {f : ir.tree.Fresh} {es : alloc.vec.Vec Usize} : f.owned = false →
      Put bodies literal found (.Fresh f) es.val (.Sized f.operator es (.Fresh f.family none))
  | freshOwned {f : ir.tree.Fresh} {a} {es : alloc.vec.Vec Usize} : f.owned = true →
      Put bodies literal found (.Fresh f) (a :: es.val)
        (.Sized f.operator es (.Fresh f.family (some a)))
  | sum {s : ir.tree.Sum} {a pl} : s.owned = false → bodies s.body.val = some pl →
      Put bodies literal found (.Sum s) [a] (.Each ⟨.Sum (.Loose s.family), a, pl.place, pl.scope⟩)
  | sumOwned {s : ir.tree.Sum} {a o pl} : s.owned = true → bodies s.body.val = some pl →
      Put bodies literal found (.Sum s) [a, o]
        (.Each ⟨.Sum (.Owned s.family o), a, pl.place, pl.scope⟩)
  | apply {a : ir.tree.Application} {y : Application} {ps qs : List Usize} :
      y.definition = a.definition → y.name = a.name →
      PutArguments (literal a.definition.val) a.arguments.val ps y.arguments.val →
      y.providers.val.map (·.implicit) = a.implicits.val → y.providers.val.map (·.term) = qs →
      Put bodies literal found (.Apply a) (ps ++ qs) (.Apply y)

/-! ## Trees -/

/-- The body of a `find`. -/
def findBody : ir.tree.Form → Option Nat
  | .Each .Find b => some b.val
  | _ => none

/-- Terms in postfix order are written in a scope among nodes, from one node up to another: every term
at a place, and right before the operator of a `find` the term of its element. -/
structure TreeAt (nodes : List Node) (scope : Usize) (bodies : Nat → Option ir.numbering.Placed)
    (literal : Nat → Nat → Option Usize) (ts : List ir.tree.Term) (first last : Nat)
    (place found : Nat → Usize) : Prop where
  node : ∀ (i : Nat) x, ts[i]? = some x → ∃ term, nodes[(place i).val]? = some ⟨scope, x.ty, term⟩ ∧
    Put bodies literal (found i) x.form ((partsOf ts i).map place) term
  elements : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b → ∃ pl, bodies b = some pl ∧
    nodes[(found i).val]? = some ⟨pl.scope, x.ty, .Binder pl.element⟩ ∧ (found i).val + 1 = (place i).val
  /-- The places are in the order of the terms. -/
  order : ∀ i j, i < j → j < ts.length → (place i).val < (place j).val
  foundAfter : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b → ∀ j, j < i →
    (place j).val < (found i).val
  within : ∀ i, i < ts.length → first ≤ (place i).val ∧ (place i).val < last
  foundWithin : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b → first ≤ (found i).val
  /-- There are no other nodes. -/
  all : ∀ e, first ≤ e → e < last → (∃ i, i < ts.length ∧ e = (place i).val) ∨
    ∃ i x b, ts[i]? = some x ∧ findBody x.form = some b ∧ e = (found i).val
  nonempty : ts ≠ []

/-! ## Places -/

/-- Where the spots of a tree are: their scopes, the places of their terms, and of the elements of their
`find` operators, the nodes from which and up to which they are, and which variable the element of a body
is. -/
structure Places where
  scope : Spot → Usize
  term : Spot → Nat → Usize
  found : Spot → Nat → Usize
  first : Spot → Nat
  last : Spot → Nat
  element : Spot → Usize

namespace Places

/-- The place of the last term of a spot. -/
def root (N : Places) (t : ir.tree.Program) (s : Spot) : Usize :=
  N.term s (((s.terms t).getD []).length - 1)

/-- The place of the last term of a spot, when the spot is of the tree. -/
def rootOf (N : Places) (t : ir.tree.Program) (s : Spot) : Option Usize :=
  (s.terms t).map fun _ => N.root t s

/-- The body of a list operator. -/
def body (N : Places) (t : ir.tree.Program) (f : Option Nat) (b : Nat) : Option ir.numbering.Placed := do
  let f ← f
  let place ← N.rootOf t (.body f b)
  some ⟨place, N.scope (.body f b), N.element (.body f b)⟩

def literal (N : Places) (t : ir.tree.Program) (f k : Nat) : Option Usize :=
  N.rootOf t (.literal f k)

end Places

/-! ## Definitions -/

/-- What is written of terms, scopes, the variables of scopes, and of where the literal arguments of
definitions are. -/
structure Stock where
  terms : List Node
  scopes : List Scope
  binders : List (alloc.vec.Vec Variable)
  literals : List (alloc.vec.Vec Usize)

/-- A parameter is written. -/
structure ParameterAt (t : ir.tree.Program) (X : Stock) (N : Places) (f : Usize) (x : Nat)
    (scope : Usize) (z : ir.tree.Parameter) (y : Parameter) : Prop where
  label : y.label = z.label
  declared : y.declared = z.declared
  own : ∃ k : Usize, k.val = x ∧ X.terms[y.term.val]? = some ⟨scope, z.declared, .Parameter k⟩
  given : ∃ k : Usize, k.val = x ∧ X.terms[y.given.val]? = some ⟨scope, z.declared, .Given k⟩
  default : y.default = N.rootOf t (.default f.val x)
  owner : y.owner = N.rootOf t (.owner f.val x)
  predicates : y.predicates.val.length = z.predicates.val.length ∧
    ∀ (c : Nat) a b, z.predicates.val[c]? = some a → y.predicates.val[c]? = some b →
      b.message = a.message ∧ b.condition = N.root t (.predicate f.val x c)
  scope : ∃ k : Usize, k.val = x ∧ X.scopes[y.scope.val]? = some (.Predicate f k)
  binders : ∃ vs, X.binders[y.scope.val]? = some vs ∧ vs.val = [⟨z.declared⟩]
  predicateScopes : ∀ c, N.scope (.predicate f.val x c) = y.scope

/-- A definition is written, with its terms from one node up to another, with the scopes from
one up to another. -/
structure DefinitionAt (t : ir.tree.Program) (X : Stock) (N : Places) (f : Usize)
    (z : ir.tree.Definition) (y : Definition) (first last before after : Nat) : Prop where
  scope : X.scopes[y.scope.val]? = some (.Definition f)
  providerScope : X.scopes[y.provider_scope.val]? = some (.Provider f)
  binders : ∃ vs, X.binders[y.scope.val]? = some vs ∧ vs.val = []
  providerBinders : ∃ vs, X.binders[y.provider_scope.val]? = some vs ∧ vs.val = []
  /-- The scopes of its spots, but for bodies and predicates. -/
  scopes : ∀ s : Spot, s.definition = some f.val → s.isBody = false → (∀ x c, s ≠ .predicate f.val x c) →
    N.scope s = if s.isProvider then y.provider_scope else y.scope
  parameters : y.parameters.val.length = z.parameters.val.length ∧
    ∀ (x : Nat) a b, z.parameters.val[x]? = some a → y.parameters.val[x]? = some b →
      ParameterAt t X N f x y.scope a b
  outlets : y.outlets.val.length = z.outlets.val.length ∧
    ∀ (r : Nat) a b, z.outlets.val[r]? = some a → y.outlets.val[r]? = some b →
      b.label = a.label ∧ b.declared = a.declared ∧ b.body = N.root t (.result f.val r)
  providers : y.providers.val.length = z.providers.val.length ∧
    ∀ (i : Nat) a b, z.providers.val[i]? = some a → y.providers.val[i]? = some b →
      b.implicit = a.implicit ∧ b.term = N.root t (.provider f.val i)
  literals : ∃ ls, X.literals[f.val]? = some ls ∧
    ls.val = (List.range z.literals.val.length).map fun k => N.root t (.literal f.val k)
  /-- The terms of every spot, which are from nodes of their own. -/
  trees : ∀ (s : Spot) ts, s.definition = some f.val → s.terms t = some ts →
    TreeAt X.terms (N.scope s) (N.body t s.definition) (N.literal t) ts (N.first s) (N.last s) (N.term s)
      (N.found s) ∧ first ≤ N.first s ∧ N.last s ≤ last
  apart : ∀ (s s' : Spot) ts ts', s.definition = some f.val → s'.definition = some f.val →
    s.terms t = some ts → s'.terms t = some ts' → s ≠ s' →
    N.last s ≤ N.first s' ∨ N.last s' ≤ N.first s
  /-- There are no other nodes. -/
  all : ∀ e, first ≤ e → e < last → (∃ s : Spot, ∃ ts, s.definition = some f.val ∧
      s.terms t = some ts ∧ N.first s ≤ e ∧ e < N.last s) ∨
    ∃ x : Nat, ∃ b, y.parameters.val[x]? = some b ∧ (e = b.term.val ∨ e = b.given.val)
  /-- A body has a scope of its own, which has its operator, and is after that of its operator. -/
  bodies : ∀ (s : Spot) ts (i : Nat) x b, s.definition = some f.val → s.terms t = some ts →
    ts[i]? = some x → bodyOf x.form = some b →
    X.scopes[(N.scope (.body f.val b)).val]? = some (.Body (N.term s i) f) ∧
    (N.scope s).val < (N.scope (.body f.val b)).val
  bodyBinders : ∀ (b : Nat) body, z.bodies.val[b]? = some body →
    ∃ vs, X.binders[(N.scope (.body f.val b)).val]? = some vs ∧
      vs.val = body.variables.val.map (⟨·⟩) ∧
      (N.element (.body f.val b)).val = body.variables.val.length - 1
  /-- The other scopes are not of bodies. -/
  bodyScopes : ∀ (σ : Nat) e d, before ≤ σ → σ < after → X.scopes[σ]? = some (.Body e d) →
    ∃ b body, z.bodies.val[b]? = some body ∧ σ = (N.scope (.body f.val b)).val
  /-- The applications are listed by their names. -/
  applications : ∀ (s : Spot) ts (i : Nat) x a, s.definition = some f.val → s.terms t = some ts →
    ts[i]? = some x → x.form = .Apply a → y.applications.val[a.name.val]? = some (N.term s i)
  listed : ∀ (n : Nat) e, y.applications.val[n]? = some e → ∃ s : Spot, ∃ ts i x a,
    s.definition = some f.val ∧ s.terms t = some ts ∧ ts[i]? = some x ∧ x.form = .Apply a ∧
    a.name.val = n ∧ e = N.term s i

/-! ## Programs -/

/-- The scales that definitions give, with the spots of their terms, in order. -/
def scaleSpots (t : ir.tree.Program) : List (Nat × Nat × ir.tree.DefinedScale) :=
  t.definitions.val.zipIdx.flatMap fun x => x.1.scales.val.zipIdx.map fun y => (x.2, y.2, y.1)

/-- The scale of a unit is written. -/
inductive ScaleAt (t : ir.tree.Program) (N : Places) (F u : Nat) : ir.tree.Scale → Scale → Prop
  | literal {q} : ScaleAt t N F u (.Literal q) (.Literal q)
  | dynamic {xs : alloc.vec.Vec Declarer} :
      xs.val.map (fun x => (x.definition.val, x.term)) =
        ((scaleSpots t).filter fun a => a.2.2.family.val = F ∧ a.2.2.unit.val = u).map
          (fun a => (a.1, N.root t (.scale a.1 a.2.1))) →
      ScaleAt t N F u .Dynamic (.Dynamic xs)

/-- A tree is written down as a program, with nothing left out. -/
structure NumberedAs (t : ir.tree.Program) (p : Program) (N : Places) : Prop where
  root : p.root = t.root
  top : p.scopes.val[0]? = some .Root ∧ ∃ vs, p.«variables».val[0]? = some vs ∧ vs.val = []
  binders : p.«variables».val.length = p.scopes.val.length
  definitions : p.definitions.val.length = t.definitions.val.length ∧
    ∀ (f : Usize) z y, t.definitions.val[f.val]? = some z → p.definitions.val[f.val]? = some y →
      ∃ literals first last before after, DefinitionAt t
        ⟨p.terms.val, p.scopes.val, p.«variables».val, literals⟩ N f z y first last before after
  implicits : p.implicits.val.length = t.implicits.val.length ∧
    ∀ (g : Nat) z y, t.implicits.val[g]? = some z → p.implicits.val[g]? = some y →
      y.declared = z.declared ∧ y.fixed = z.fixed ∧ y.root = N.root t (.root g)
  families : p.families.val.length = t.families.val.length ∧
    ∀ (F : Nat) z y, t.families.val[F]? = some z → p.families.val[F]? = some y → y.kind = z.kind ∧
      y.units.val.length = z.units.val.length ∧ ∀ (u : Nat) a b, z.units.val[u]? = some a →
        y.units.val[u]? = some b → ScaleAt t N F u a b.scale
  /-- The terms of every spot. -/
  trees : ∀ (s : Spot) ts, s.terms t = some ts →
    TreeAt p.terms.val (N.scope s) (N.body t s.definition) (N.literal t) ts (N.first s) (N.last s)
      (N.term s) (N.found s)
  rootScopes : ∀ g, N.scope (.root g) = 0#usize
  apart : ∀ (s s' : Spot) ts ts', s.terms t = some ts → s'.terms t = some ts' → s ≠ s' →
    N.last s ≤ N.first s' ∨ N.last s' ≤ N.first s
  /-- There are no other nodes. -/
  all : ∀ e, e < p.terms.val.length → (∃ s : Spot, ∃ ts, s.terms t = some ts ∧ N.first s ≤ e ∧
      e < N.last s) ∨
    ∃ f x : Nat, ∃ y b, p.definitions.val[f]? = some y ∧ y.parameters.val[x]? = some b ∧
      (e = b.term.val ∨ e = b.given.val)
  /-- Every scope of a body has its operator. -/
  bodies : ∀ (σ : Nat) e d, p.scopes.val[σ]? = some (.Body e d) → ∃ s : Spot, ∃ ts i x b,
    s.definition = some d.val ∧ s.terms t = some ts ∧ ts[i]? = some x ∧ bodyOf x.form = some b ∧
    σ = (N.scope (.body d.val b)).val ∧ e = N.term s i
  applications : ∀ (s : Spot) ts (i : Nat) x a, s.definition = none → s.terms t = some ts →
    ts[i]? = some x → x.form = .Apply a → p.applications.val[a.name.val]? = some (N.term s i)
  listed : ∀ (n : Nat) e, p.applications.val[n]? = some e → ∃ s : Spot, ∃ ts i x a,
    s.definition = none ∧ s.terms t = some ts ∧ ts[i]? = some x ∧ x.form = .Apply a ∧
    a.name.val = n ∧ e = N.term s i

/-! ## Counts -/

/-- The nodes of a tree: one for a term, two for a `find`, and two for a parameter. -/
def termCount (t : ir.tree.Program) : Nat :=
  (programTerms t).length + ((programTerms t).filterMap fun x => findBody x.form).length +
    2 * (t.definitions.val.map (·.parameters.val.length)).sum

/-- The scopes of a tree: the root scope, and for a definition two, one for a parameter, and one for a
body. -/
def scopeCount (t : ir.tree.Program) : Nat :=
  1 + (t.definitions.val.map fun d => 2 + d.parameters.val.length + d.bodies.val.length).sum

/-- A program that has nothing left out, and is within the size of programs. -/
structure Counted (p : Program) : Prop where
  terms : p.terms.val.length ≤ planning.sizes.SIZE.val
  scopes : p.scopes.val.length ≤ planning.sizes.SIZE.val
  definitions : p.definitions.val.length ≤ planning.sizes.SIZE.val
  implicits : p.implicits.val.length ≤ planning.sizes.SIZE.val
  families : p.families.val.length ≤ planning.sizes.SIZE.val

end Lemma.Proofs.Valid
