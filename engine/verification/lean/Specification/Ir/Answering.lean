module
public import Specification.Ir.LabelFree
public import Specification.Ir.InspectionScan
public import Specification.Ir.ConditionalQuery
public import Specification.Ir.ViableDemand
public import Specification.Ir.Query
public import Specification.Ir.Execution
public import Specification.Ir.RequiredOrder

/-! Theorem 0, answering: the functions of the core (`Functions`) and what they must give
(`Answering`). They are stated after the query (`Query.lean`), whose sets of keys `query` and `required`
give; the propositions that `Answering` uses of the answers are in `Theorems.lean`.

A call of a function is a run (`Execution.Run`): it returns, it stops for a resource of the machine,
or it is broken (a panic, an index outside a vector, no end). No run is broken. No size is a limit of
the functions: a run stops only when the work of its call asks more indices than the machine has
(`Execution.demand`). -/

@[expose] public section

namespace Lemma.Ir

open Execution

/-- What `required` gives: every key, or a finite list of keys. -/
inductive RequiredKeys where
  | all
  | keys (ks : List Key)

/-! ## The functions -/

/-- The functions of the core, as what a program gives of them (12, theorem 0). -/
structure Functions where
  /-- The working precision that the functions decide. -/
  precision : Precision
  /-- The machine that the functions run on. -/
  machine : Machine
  /-- `plan`: accepted, or the reports of the rejection. -/
  plan : Program → Annotations → Run (Except (List Report) Unit)
  /-- Whether no list that a request can supply is missing a fallback (`ListsNeverMissing`). -/
  lists : Program → Annotations → Run Bool
  /-- `intake`: whether a request belongs to a plan. -/
  intake : Ctx → Run Bool
  /-- `eval`: the answer for the root places. -/
  eval : Ctx → Annotations → Run (List Entry)
  /-- `sweep`: the answer for the swept places. -/
  sweep : Ctx → Annotations → Run (List Entry)
  /-- `total`: the answer for every place of the request. -/
  total : Ctx → Annotations → Run (List Entry)
  /-- `explain`: the answer for a place with its reads. -/
  explain : Ctx → Annotations → Place → Run (List Entry)
  /-- `query`: the keys that the answer for a place may still need and those it knows, as key
  graphs (`KeyGraph.Spells`). -/
  query : Ctx → Annotations → Place → Run (KeyGraph × KeyGraph)
  /-- `required`: every key, or keys without which the place never has a value (`Required`). -/
  required : Ctx → Annotations → Place → Run RequiredKeys

/-- The work of the calls, as numbers of the call alone: of `plan` and the list check, by the program and
its evidence; of `intake`, by the context; of a call that
makes an answer, by the
request and the answer, and of `query` and `required`, by the request, the annotations and the place.
They are given with the functions and read with them (`Answering`): the work that the Rust does is
`Link.works`. -/
structure Works where
  plan : Program → Annotations → Nat
  request : Ctx → Nat
  answer : Ctx → List Entry → Nat
  query : Ctx → Annotations → Place → Nat
  required : Ctx → Annotations → Place → Nat

/-- Theorem 0, answering: for the programs that `plan` takes (`Program.Representable`) and the
working precision that the functions decide (`Faithful`), every run meets its contract
(`Run.Meets`): none is broken, and

- `plan` returns, accepted exactly when the program is accepted (`Accepted`), and otherwise each
  report of `Reports` once, in the order of the reports (`Report.Before`), when the machine has the indices that the work of planning asks, and it
  stops only when it does not;
- the list check returns, true exactly when no list is missing (`ListsNeverMissing`), so that the two
  decide `Planned`, when the machine has the indices of that same work, and it stops only when it does
  not;
- `intake` returns true exactly for the requests that belong to the plan (`Ctx.Intake`), when the
  machine has the indices that the work of the request asks, and it stops only when it does not;
- `eval`, `sweep` and `total` return the answers of their laws when the machine has the indices
  that the work of the answer asks (of an answer of the law, which there is), and stop only when it
  does not; `sweep` gives every place that `eval` gives, and `total`
  every place that `sweep` gives, the same outcome and the same reads;
- `explain` returns the explanation of a place that has an entry in the answer of `total`, with the
  outcome that `eval`, `sweep` and `total` give each of its places, and with its entries in the
  order in which the answer of `total` holds them, when the machine has the indices that the work
  of that answer asks;
- `query`, for a place that has an entry in the answer of `total`, returns two key graphs that spell
  exactly `Open` and `Known`. `Open` holds every missing key that can enable a
  value (`SemanticOpen`) and only keys of missing sources (`SourceDemand`); it can hold a key that
  cannot enable a value (`Answering.supplied_zero_query`). `required` returns every key, and then every
  key is in `Required`, or exactly the keys of `Required`, in ascending order
  (`Key.Before`), which determines the list. `Required` holds every key of
  `RequiredByForm` and only keys without which the place never has a value (`SemanticRequired`). The two sets
  equal `SemanticOpen` and `SemanticRequired` on the fragments of `ExactInputsAt` only. Both return
  when the machine has the indices that their work asks, and they stop only when it does not.

The reports are given in the order `Report.Before`: by the spot in the order of `Program.spots`,
then scope, typing, ranking, then by clause, row, path and reason. -/
def Answering (F : Functions) (W : Works) : Prop :=
  Faithful F.precision ∧
  (∀ P A, P.Representable → Annotations.Representable P A →
    (F.plan P A).Meets F.machine (demand (W.plan P A)) (fun r =>
      (r = .ok () ↔ Accepted P A) ∧
      ∀ rs, r = .error rs → rs.Nodup ∧ rs ≠ [] ∧ (∀ x, x ∈ rs ↔ x ∈ Reports P A) ∧
        rs.Pairwise (Report.Before P A))) ∧
  (∀ P A, P.Representable → Annotations.Representable P A → Accepted P A →
    (F.lists P A).Meets F.machine (demand (W.plan P A)) (fun b => b = true ↔ ListsNeverMissing P A)) ∧
  (∀ c, c.Representable → Planned c.prog c.ann →
    (F.intake c).Meets F.machine (demand (W.request c)) (fun b => b = true ↔ c.Intake)) ∧
  (∀ c A, c.δ = F.precision → c.Representable → Setup c A →
    (∃ es, EvalLaw c es ∧ (F.eval c A).Meets F.machine (demand (W.answer c es)) (EvalLaw c)) ∧
    (∃ es, SweepLaw c es ∧ (F.sweep c A).Meets F.machine (demand (W.answer c es)) (SweepLaw c)) ∧
    (∃ es, TotalLaw c es ∧ (F.total c A).Meets F.machine (demand (W.answer c es)) (TotalLaw c)) ∧
    (∀ es ss, F.eval c A = .returned es → F.sweep c A = .returned ss → Entries.Agree ss es) ∧
    (∀ ss ts, F.sweep c A = .returned ss → F.total c A = .returned ts → Entries.Agree ts ss)) ∧
  (∀ c A ts π, c.δ = F.precision → c.Representable → Setup c A →
    F.total c A = .returned ts → HasEntry ts π →
    (F.explain c A π).Meets F.machine (demand (W.answer c ts))
      (fun xs => ExplainLaw c π xs ∧ Entries.Agree xs ts ∧ xs.Sublist ts) ∧
    (F.query c A π).Meets F.machine (demand (W.query c A π)) (fun g =>
      (∀ k, Open c A π k ↔ g.1.Spells k) ∧ (∀ k, Known c A π k ↔ g.2.Spells k)) ∧
    (F.required c A π).Meets F.machine (demand (W.required c A π)) (fun mk =>
      match mk with
      | .all => ∀ k, Required c A π k
      | .keys ks => ks.Pairwise Key.Before ∧ ∀ k, Required c A π k ↔ k ∈ ks))

end Lemma.Ir
