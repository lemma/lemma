import Specification.Written

/-! What a tree of the generated types means, and what `number` does with it.

With `EvalMeans` this says that the Rust computes the meaning of a tree. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open ir.program evaluation.request planning planning.rejections

/-- A tree, of a definition with so many parameters, is of a term. Types have no meaning of their
own. -/
inductive TreeTerm (count : Nat) : ir.tree.Term → Meaning.Term → Prop
  | boolean {ty b} : TreeTerm count (.mk ty (.Boolean b)) (.boolean b)
  | number {ty r} : TreeTerm count (.mk ty (.Number r)) (.number (rational r))
  | parameter {ty} {l : Usize} : l.val < count →
      TreeTerm count (.mk ty (.Read l)) (.parameter l.val)
  | result {ty} {l : Usize} {r : Nat} : l.val = count + r →
      TreeTerm count (.mk ty (.Read l)) (.result r)
  | primitive {ty es op ts} : es.val.length = ts.length →
      (∀ (i : Nat) (a : ir.tree.Term) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
        TreeTerm count a t) →
      TreeTerm count (.mk ty (.Primitive (writtenOperator op) es)) (.primitive op ts)
  | junction {ty β es ts} : es.val.length = ts.length →
      (∀ (i : Nat) (a : ir.tree.Term) (t : Meaning.Term), es.val[i]? = some a → ts[i]? = some t →
        TreeTerm count a t) →
      TreeTerm count (.mk ty (.Junction β es)) (.junction β ts)
  | choose {ty d bs t ts} : TreeTerm count d t → bs.val.length = ts.length →
      (∀ (i : Nat) (b : ir.tree.Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → TreeTerm count b.condition x.1) →
      (∀ (i : Nat) (b : ir.tree.Branch) (x : Meaning.Term × Meaning.Term), bs.val[i]? = some b →
        ts[i]? = some x → TreeTerm count b.body x.2) →
      TreeTerm count (.mk ty (.Choose d bs)) (.choose t ts)
  | veto {ty kind} {m : Usize} :
      TreeTerm count (.mk ty (.Veto (writtenVeto kind) m)) (.veto kind m.val)
  | isVeto {ty a t} : TreeTerm count a t → TreeTerm count (.mk ty (.Probe a)) (.isVeto t)

/-- A parameter of a tree: of a boolean or a number. -/
structure TreeParameter (count : Nat) (x : ir.tree.Parameter) (q : Meaning.Parameter) : Prop where
  label : x.label.val = q.label
  declared : x.declared.list = none ∧
    (x.declared.base = .Boolean ∨ x.declared.base = .Number)
  default : match x.default, q.default with
    | none, none => True
    | some e, some t => TreeTerm count e t
    | _, _ => False

/-- A tree is of a definition. -/
structure TreeDefinition (d : ir.tree.Definition) (D : Meaning.Definition) : Prop where
  parameters : List.Forall₂ (TreeParameter d.parameters.val.length) d.parameters.val D.parameters
  results : List.Forall₂ (fun o r => o.label.val = r.label ∧
    TreeTerm d.parameters.val.length o.body r.body) d.outlets.val D.results

/-- Every tree is written down, whatever it is. -/
def NumberAnswers : Prop := ∀ t, ∃ p, ir.number.number t = ok p

/-- What a tree is written down as, in a program that is not too large, is the definition that the
tree is of. -/
def NumberWrites : Prop := ∀ t p D, ir.number.number t = ok p → TreeDefinition t D →
  p.terms.val.length ≤ planning.sizes.SIZE.val →
  ∃ d, p.definitions.val[p.root.val]? = some d ∧ WrittenDefinition p d D

/-- The meaning of a tree is what is computed of it. -/
def TreeMeans : Prop := ∀ t p rk limits plan request answer d D σ κ,
  ir.number.number t = ok p →
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  TreeDefinition t D → p.definitions.val[p.root.val]? = some d →
  WrittenRequest request d σ → ParameterKeys d κ →
  ∀ (r : Nat) (n : Usize), answer.outlets.val[r]? = some n → ∃ e o,
    answer.entries.val[n.val]? = some e ∧ WrittenOut κ (out e.analysis.outcome) o ∧
    Meaning.Evaluates D σ (.result r) o

end Lemma.Specification
