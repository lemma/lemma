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
  | _ => 0

/-- The terms are so many trees, one after another. -/
inductive Trees : List ir.tree.Term → Nat → Prop
  | nil : Trees [] 0
  | term {ts t k} : Trees ts (k + partCount t.form) → Trees (ts ++ [t]) (k + 1)

/-- The defaults, the conditions of predicates and the bodies are each one tree. -/
structure Whole (t : ir.tree.Definition) : Prop where
  defaults : ∀ x ∈ t.parameters.val, ∀ e, x.default = some e → Trees e.val 1
  predicates : ∀ x ∈ t.parameters.val, ∀ c ∈ x.predicates.val, Trees c.condition.val 1
  bodies : ∀ o ∈ t.outlets.val, Trees o.body.val 1

/-! ## Meaning -/

/-- A term of a tree, of a definition with so many parameters, is with these parts a term of the
meaning. Types have no meaning of their own. -/
inductive Composes (count : Nat) : ir.tree.Form → List Meaning.Term → Meaning.Term → Prop
  | boolean {b} : Composes count (.Boolean b) [] (.boolean b)
  | number {r} : Composes count (.Number r) [] (.number (rational r))
  | parameter {l : Usize} : l.val < count → Composes count (.Read l) [] (.parameter l.val)
  | result {l : Usize} {r : Nat} : l.val = count + r → Composes count (.Read l) [] (.result r)
  | binder {k : Usize} : Composes count (.Binder k) [] (.binder k.val)
  | primitive {op n es} : n.val = es.length →
      Composes count (.Primitive (writtenOperator op) n) es (.primitive op es)
  | junction {β n es} : n.val = es.length → Composes count (.Junction β n) es (.junction β es)
  | choose {n d bs} : n.val = bs.length →
      Composes count (.Choose n) (d :: bs.flatMap fun b => [b.1, b.2]) (.choose d bs)
  | veto {kind} {m : Usize} : Composes count (.Veto (writtenVeto kind) m) [] (.veto kind m.val)
  | isVeto {e} : Composes count .Probe [e] (.isVeto e)

/-- The terms are these trees, one after another. -/
inductive TreeTerms (count : Nat) : List ir.tree.Term → List Meaning.Term → Prop
  | nil : TreeTerms count [] []
  | term {ts t before parts T} : TreeTerms count ts (before ++ parts) →
      Composes count t.form parts T → TreeTerms count (ts ++ [t]) (before ++ [T])

/-- The terms are a tree. -/
def TreeTerm (count : Nat) (ts : List ir.tree.Term) (T : Meaning.Term) : Prop :=
  TreeTerms count ts [T]

/-- A parameter of a tree: of a boolean or a number. -/
structure TreeParameter (count : Nat) (x : ir.tree.Parameter) (q : Meaning.Parameter) : Prop where
  label : x.label.val = q.label
  declared : x.declared.list = none ∧
    (x.declared.base = .Boolean ∨ x.declared.base = .Number)
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => TreeTerm count e.val t
    | _, _ => False
  predicates : List.Forall₂ (fun c r => c.message.val = r.message ∧
    TreeTerm count c.condition.val r.condition) x.predicates.val q.predicates

/-- A tree is of a definition. -/
structure TreeDefinition (d : ir.tree.Definition) (D : Meaning.Definition) : Prop where
  parameters : List.Forall₂ (TreeParameter d.parameters.val.length) d.parameters.val D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    TreeTerm d.parameters.val.length o.body.val r.body) d.outlets.val D.results

/-! ## Propositions -/

/-- Terms are the trees of one list of terms of the meaning at most. -/
def TreesUnique : Prop := ∀ count ts Ts Ts', TreeTerms count ts Ts → TreeTerms count ts Ts' →
  Ts = Ts'

/-- Whatever has a meaning is whole. -/
def MeaningWhole : Prop := ∀ t D, TreeDefinition t D → Whole t

/-- `number` writes down what is whole, and refuses what is not. -/
def NumberAnswers : Prop := ∀ t, (Whole t ∧ ∃ p, ir.number.number t = ok (some p)) ∨
  (¬ Whole t ∧ ir.number.number t = ok none)

/-- What a tree is written down as, in a program that is not too large, is the definition that the
tree is of. -/
def NumberWrites : Prop := ∀ t p D, ir.number.number t = ok (some p) → TreeDefinition t D →
  p.terms.val.length ≤ planning.sizes.SIZE.val →
  ∃ d, p.definitions.val[p.root.val]? = some d ∧ WrittenDefinition p d D

/-- The meaning of a tree is what is computed of it. -/
def TreeMeans : Prop := ∀ t p rk limits plan request answer d D σ κ,
  ir.number.number t = ok (some p) →
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  TreeDefinition t D → p.definitions.val[p.root.val]? = some d →
  WrittenRequest request d σ → ParameterKeys d κ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧ WrittenOut κ (out e.analysis.outcome) o ∧
    Meaning.Evaluates D σ [] (.result r) o

end Lemma.Specification
