import Specification.Core

/-! The sweep (`CORE.md` 10.4) as a statement. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## The swept places -/

/-- The entry at an index has the place, and is swept. -/
def SweptAt (answer : Answer) (pl : Place) : Prop :=
  ∃ n ∈ answer.outlets.val, (answer.entries.val[n.val]?).map (·.place) = some pl

/-- The places that a value holds: the elements of a list that are places, and the fields of an
instance. -/
inductive Holds (p : Program) (frames : List Frame) : Val → Place → Prop
  | element {es pl} : Thunk.place pl ∈ es → Holds p frames (.list es) pl
  | item {es v pl} : Thunk.ready v ∈ es → Holds p frames v pl → Holds p frames (.list es) pl
  | field {w definition f} : definitionAt p frames w = some definition → f ∈ fields definition →
      Holds p frames (.instance w) ⟨w, f.2.2⟩

/-- A swept place: of a result of the root definition, or held by the value of an entry swept
before it. -/
def SweptBy (p : Program) (answer : Answer) (k : Nat) (pl : Place) : Prop :=
  (∃ d, p.definitions.val[p.root.val]? = some d ∧ ∃ o ∈ d.outlets.val,
    pl = (⟨2#usize, o.body⟩ : Place)) ∨
  ∃ (j : Nat) (n : Usize) (e : Entry) (v : Val), j < k ∧ answer.outlets.val[j]? = some n ∧
    answer.entries.val[n.val]? = some e ∧ out e.analysis.outcome = .value v ∧
    Holds p answer.frames.val v pl

/-- An entry is read by a later one. -/
def ReadLater (es : List Entry) (i : Nat) : Prop :=
  ∃ j e, i < j ∧ es[j]? = some e ∧ ∃ x ∈ e.reads.val, x.entry.val = i

/-- 10.4: the swept places of an answer, of which the results are the swept entries. No other place
is evaluated but for them. -/
structure IsSwept (p : Program) (answer : Answer) : Prop where
  nodup : answer.outlets.val.Nodup
  roots : ∀ d, p.definitions.val[p.root.val]? = some d → ∀ o ∈ d.outlets.val,
    SweptAt answer ⟨2#usize, o.body⟩
  holds : ∀ n ∈ answer.outlets.val, ∀ e v pl, answer.entries.val[n.val]? = some e →
    out e.analysis.outcome = .value v → Holds p answer.frames.val v pl → SweptAt answer pl
  made : ∀ (k : Nat) (n : Usize), answer.outlets.val[k]? = some n → ∃ e,
    answer.entries.val[n.val]? = some e ∧ SweptBy p answer k e.place
  needed : ∀ i < answer.entries.val.length,
    (∃ n ∈ answer.outlets.val, n.val = i) ∨ ReadLater answer.entries.val i

/-- 10.4: an answer for the swept places. -/
def IsSweep (p : Program) (request : Request) (answer : Answer) : Prop :=
  (∃ outlets, IsAnswer p request { answer with outlets := outlets }) ∧ IsSwept p answer

/-- 10.4: `sweep` always answers a plan and an accepted request, with the answer for the swept
places. -/
def SweepLaw : Prop := ∀ p rk limits plan request,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ answer, evaluation.sweep.sweep ⟨plan, request⟩ = ok answer ∧ IsSweep p request answer

end Lemma.Specification
