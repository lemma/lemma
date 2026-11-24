import Specification.Written

/-! What a tree of the generated types means, and what `number` does with it.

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
  | .Apply a => a.parameters.val.length + a.implicits.val.length
  | _ => 0

/-- A list operator has one of the first bodies. -/
def Refers (bodies : Nat) : ir.tree.Form → Prop
  | .Each _ b => b.val < bodies
  | _ => True

/-- The terms are so many trees, one after another, with the first bodies. -/
inductive Trees (bodies : Nat) : List ir.tree.Term → Nat → Prop
  | nil : Trees bodies [] 0
  | term {ts t k} : Refers bodies t.form → Trees bodies ts (k + partCount t.form) →
      Trees bodies (ts ++ [t]) (k + 1)

/-- The defaults, the conditions of predicates, the bodies and the providers are each one tree. The
body of a list operator has only the bodies before it. -/
structure DefinitionWhole (t : ir.tree.Definition) : Prop where
  operators : ∀ (i : Nat) body, t.bodies.val[i]? = some body → Trees i body.terms.val 1
  defaults : ∀ x ∈ t.parameters.val, ∀ e, x.default = some e →
    Trees t.bodies.val.length e.val 1
  predicates : ∀ x ∈ t.parameters.val, ∀ c ∈ x.predicates.val,
    Trees t.bodies.val.length c.condition.val 1
  bodies : ∀ o ∈ t.outlets.val, Trees t.bodies.val.length o.body.val 1
  providers : ∀ b ∈ t.providers.val, Trees t.bodies.val.length b.term.val 1

/-- The definitions are whole, and the root bindings are each one tree. -/
structure Whole (t : ir.tree.Program) : Prop where
  implicits : ∀ i ∈ t.implicits.val, Trees 0 i.root.val 1
  definitions : ∀ d ∈ t.definitions.val, DefinitionWhole d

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

mutual

/-- A term of a tree, of a definition with these bodies and so many parameters, is with these parts
a term of the meaning. Types have no meaning of their own. -/
inductive Composes (bodies : List ir.tree.Body) (count : Nat) :
    ir.tree.Form → List Meaning.Term → Meaning.Term → Prop
  | boolean {b} : Composes bodies count (.Boolean b) [] (.boolean b)
  | number {r} : Composes bodies count (.Number r) [] (.number (rational r))
  | ratio {r} : Composes bodies count (.Ratio r) [] (.ratio (rational r))
  | parameter {l : Usize} : l.val < count → Composes bodies count (.Read l) [] (.parameter l.val)
  | result {l : Usize} {r : Nat} : l.val = count + r → Composes bodies count (.Read l) [] (.result r)
  | binder {k : Usize} : Composes bodies count (.Binder k) [] (.binder k.val)
  | primitive {op n es} : n.val = es.length →
      Composes bodies count (.Primitive (writtenOperator op) n) es (.primitive op es)
  | junction {β n es} : n.val = es.length → Composes bodies count (.Junction β n) es (.junction β es)
  | choose {n d bs} : n.val = bs.length →
      Composes bodies count (.Choose n) (d :: bs.flatMap fun b => [b.1, b.2]) (.choose d bs)
  | veto {kind} {m : Usize} : Composes bodies count (.Veto (writtenVeto kind) m) [] (.veto kind m.val)
  | isVeto {e} : Composes bodies count .Probe [e] (.isVeto e)
  | self : Composes bodies count .Own [] .self
  | project {label ds e} : Composes bodies count (.Project label ds) [e] (.project e label.val)
  | list {n es} : n.val = es.length → Composes bodies count (.List n) es (.list es)
  | end' {last e} : Composes bodies count (.End last) [e] (.end last e)
  | each {op op' b body e T} : bodies[b.val]? = some body → TreeList op op' →
      TreeTerms bodies count body.terms.val [T] →
      Composes bodies count (.Each op b) [e] (.each op' e T)
  | implicit {g} : Composes bodies count (.Implicit g) [] (.implicit g.val)
  | apply {f n ps gs args providers} : ps.val.map (·.val) = args.map (·.1) →
      gs.val.map (·.val) = providers.map (·.1) →
      Composes bodies count (.Apply ⟨f, n, ps, gs⟩) (args.map (·.2) ++ providers.map (·.2))
        (.apply f.val n.val args providers)

/-- The terms are these trees, one after another. -/
inductive TreeTerms (bodies : List ir.tree.Body) (count : Nat) : List ir.tree.Term → List Meaning.Term → Prop
  | nil : TreeTerms bodies count [] []
  | term {ts t before parts T} : TreeTerms bodies count ts (before ++ parts) →
      Composes bodies count t.form parts T → TreeTerms bodies count (ts ++ [t]) (before ++ [T])

end

/-- The terms are a tree. -/
def TreeTerm (bodies : List ir.tree.Body) (count : Nat) (ts : List ir.tree.Term) (T : Meaning.Term) : Prop :=
  TreeTerms bodies count ts [T]

/-- A parameter of a tree: of a type that has no measures. -/
structure TreeParameter (bodies : List ir.tree.Body) (count : Nat) (x : ir.tree.Parameter) (q : Meaning.Parameter) : Prop where
  label : x.label.val = q.label
  declared : measureOf x.declared = none
  list : x.declared.list.isSome = q.list
  rows : (rowDefinition x.declared).map (·.val) = q.rows
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => TreeTerm bodies count e.val t
    | _, _ => False
  predicates : List.Forall₂ (fun c r => c.message.val = r.message ∧
    TreeTerm bodies count c.condition.val r.condition) x.predicates.val q.predicates

/-- The trees are of a definition. -/
structure TreeDefinition (d : ir.tree.Definition) (D : Meaning.Definition) : Prop where
  operators : ∀ (i : Nat) body, d.bodies.val[i]? = some body → Trees i body.terms.val 1
  parameters : List.Forall₂ (TreeParameter d.bodies.val d.parameters.val.length) d.parameters.val D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    TreeTerm d.bodies.val d.parameters.val.length o.body.val r.body) d.outlets.val D.results
  providers : List.Forall₂ (fun b x => b.implicit.val = x.1 ∧
    TreeTerm d.bodies.val d.parameters.val.length b.term.val x.2) d.providers.val D.providers

/-- The trees are of a program. -/
structure TreeProgram (t : ir.tree.Program) (P : Meaning.Program) : Prop where
  root : t.root.val = P.root
  implicits : List.Forall₂ (fun i e => TreeTerm [] 0 i.root.val e) t.implicits.val P.implicits
  definitions : List.Forall₂ TreeDefinition t.definitions.val P.definitions

/-! ## Propositions -/

/-- Terms are the trees of one list of terms of the meaning at most. -/
def TreesUnique : Prop := ∀ bodies count ts Ts Ts', TreeTerms bodies count ts Ts → TreeTerms bodies count ts Ts' →
  Ts = Ts'

/-- Whatever has a meaning is whole. -/
def MeaningWhole : Prop := ∀ t P, TreeProgram t P → Whole t

/-- `number` writes down what is whole, and refuses what is not. -/
def NumberAnswers : Prop := ∀ t, (Whole t ∧ ∃ p, ir.number.number t = ok (some p)) ∨
  (¬ Whole t ∧ ir.number.number t = ok none)

/-- What trees are written down as, in a program that is not too large, is the program that they are
of. -/
def NumberWrites : Prop := ∀ t p P, ir.number.number t = ok (some p) → TreeProgram t P →
  p.terms.val.length ≤ planning.sizes.SIZE.val → WrittenProgram p P

/-- The meaning of a tree is what is computed of it. -/
def TreeMeans : Prop := ∀ t p rk limits plan request answer P σ,
  ir.number.number t = ok (some p) →
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  TreeProgram t P → WrittenRequest p request σ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧
    WrittenOut p request answer.frames.val (out e.analysis.outcome) o ∧
    Meaning.Evaluates P σ (Meaning.Instance.root P.root).frame (.result r) o

end Lemma.Specification
