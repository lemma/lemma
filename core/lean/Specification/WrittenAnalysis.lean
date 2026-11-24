import Specification.Guarantees
import Specification.Theorems
import Specification.Written

/-! The analyses and the reads of the answers are those of `Specification/Analysis.lean`. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- A place as it is written: that of a parameter, that of its request value, or that of another
term. -/
inductive WrittenSite (p : Program) (request : Request) (frames : List Frame) :
    Place → Meaning.Site → Prop
  | term {pl Φ t node} : p.terms.val[pl.term.val]? = some node → (∀ x, node.term ≠ .Parameter x) →
      WrittenFrame p request frames pl.frame Φ →
      WrittenTerm p (countAt p frames pl.frame) pl.term t → WrittenSite p request frames pl (.term Φ t)
  | parameter {pl i definition parameter} {x : Nat} : WrittenInstance p request frames pl.frame i →
      definitionAt p frames pl.frame = some definition →
      definition.parameters.val[x]? = some parameter → pl.term = parameter.term →
      WrittenSite p request frames pl (.parameter i x)
  | given {pl i definition parameter} {x : Nat} : WrittenInstance p request frames pl.frame i →
      definitionAt p frames pl.frame = some definition →
      definition.parameters.val[x]? = some parameter → pl.term = parameter.given →
      WrittenSite p request frames pl (.given i x)

/-- Keys as they are written. -/
def WrittenKeys (p : Program) (request : Request) (frames : List Frame) (K : Set Place)
    (L : Set Meaning.Key) : Prop :=
  (∀ q ∈ K, ∃ k, KeyOf p request frames q k) ∧ L = {k | ∃ q ∈ K, KeyOf p request frames q k}

/-- An analysis as it is written. -/
structure WrittenAnalysis (p : Program) (request : Request) (frames : List Frame) (a : Reading)
    (b : Meaning.Analysis) : Prop where
  outcome : WrittenOut p request frames a.outcome b.outcome
  opened : WrittenKeys p request frames a.openKeys b.opened
  asked : WrittenKeys p request frames a.askedKeys b.asked

/-- The site of a read as it is written: a term that is the own term of a parameter is read at the
place of the parameter. -/
def WrittenReadSite (p : Program) (request : Request) (frames : List Frame) (pl : Place)
    (s : Meaning.Site) : Prop :=
  WrittenSite p request frames pl s ∨ ∃ Φ i x, s = .term Φ (.parameter x) ∧ Φ.inst = some i ∧
    WrittenSite p request frames pl (.parameter i x)

/-- What an entry reads, as it is written. -/
def WrittenRead (p : Program) (request : Request) (answer : Answer) (r : Read) (x : Meaning.Read) :
    Prop :=
  ∃ e, answer.entries.val[r.entry.val]? = some e ∧
    WrittenReadSite p request answer.frames.val e.place x.site ∧
    WrittenAnalysis p request answer.frames.val (reading e.analysis) x.analysis ∧
    (r.demanded = true ↔ x.demanded)

/-- Every entry of an answer has the analysis of its site, and reads what that reads, in order, with
the same demand. -/
def AnalysesMean : Prop := ∀ p limits request answer P σ, Obtained p limits request answer →
  WrittenProgram p P → WrittenRequest p request σ →
  ∀ e ∈ answer.entries.val, ∀ s, WrittenSite p request answer.frames.val e.place s →
    ∃ a rs, Meaning.Reads P σ s a rs ∧
      WrittenAnalysis p request answer.frames.val (reading e.analysis) a ∧
      List.Forall₂ (WrittenRead p request answer) e.reads.val rs

/-- An accepted request has a meaning. -/
def RequestMeans : Prop := ∀ p rk limits plan request,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ σ, WrittenRequest p request σ

/-- The results of an evaluation have analyses, of the results of the root. -/
def ResultsMean : Prop := ∀ p rk limits plan request answer P σ D,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  WrittenProgram p P → WrittenRequest p request σ → P.definitions[P.root]? = some D →
  List.Forall₂ (fun (n : Usize) q => ∃ e a, answer.entries.val[n.val]? = some e ∧
    Meaning.Derives P σ (.term (Meaning.Instance.root P.root).frame q.body) a ∧
    WrittenAnalysis p request answer.frames.val (reading e.analysis) a) answer.outlets.val D.results

end Lemma.Specification
