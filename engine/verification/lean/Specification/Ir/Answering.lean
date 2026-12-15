module
public import Specification.Ir.Query

/-! Theorem 0, answering: the functions of the core (`Functions`) and what they must give
(`Answering`). They are stated after the query (`Query.lean`), whose sets of keys `query` and `must`
give; the propositions that `Answering` uses of the answers are in `Theorems.lean`. -/

@[expose] public section

namespace Lemma.Ir

/-- What `must` gives: every key, or a finite list of keys. -/
inductive MustKeys where
  | all
  | keys (ks : List Key)

/-! ## The functions -/

/-- The functions of the core, as what a program gives of them (12, theorem 0). -/
structure Functions where
  /-- The working precision that the functions decide. -/
  precision : Precision
  /-- `plan`: a plan, or the reports of the rejection. -/
  plan : Program → Annotations → Limits → Except (List Report) Unit
  /-- `intake`: whether a request is accepted by a plan. -/
  intake : Ctx → Limits → Bool
  /-- `eval`: the answer for the root places. -/
  eval : Ctx → Annotations → Limits → List Entry
  /-- `sweep`: the answer for the swept places. -/
  sweep : Ctx → Annotations → Limits → List Entry
  /-- `total`: the answer for every place of the request. -/
  total : Ctx → Annotations → Limits → List Entry
  /-- `explain`: the answer for a place with its reads. -/
  explain : Ctx → Annotations → Limits → Place → List Entry
  /-- `query`: the keys that the answer for a place may still need and those it knows, as key
  graphs (`KeyGraph.Spells`). -/
  query : Ctx → Annotations → Limits → Place → KeyGraph × KeyGraph
  /-- `must`: every key, or the keys without which the place never has a value. -/
  must : Ctx → Annotations → Limits → Place → MustKeys

/-- Theorem 0, answering: for the programs that `plan` takes (`Program.Representable`) and the working precision that the functions
decide (`Faithful`), `plan` gives a plan exactly when the program is planned, and otherwise each
report of `Reports` once, and none when the program is planned; `intake` accepts exactly the accepted requests;
`eval`, `sweep` and `total` give the answers of their laws, within the bound, and `sweep` gives
every place that `eval` gives, and `total` every place that `sweep` gives, the same outcome and the
same reads; and `explain` gives the explanation of every place that has an entry in the answer of
`total` (every place of the request and every place that one reads, directly or not, which holds
every place that has an entry in the answer of `sweep`), with the outcome that `eval`, `sweep` and
`total` give each of its places; and, for every place that has an entry in the answer of `total`,
`query` gives two key graphs that spell exactly the keys that the answer for the place may still need
(`Needed`) and those it knows (`Known`), and `must` gives either every key, and then every key is one
without which the place never has a value (`Must`), or exactly the keys that are.
The reports are given in one order, which the statement leaves open. -/
def Answering (F : Functions) : Prop :=
  Faithful F.precision ∧
  (∀ P A L, P.Representable → Annotations.Representable P A → L.Representable →
    (F.plan P A L = .ok () ↔ Planned P A L) ∧
    ∀ rs, F.plan P A L = .error rs →
      rs.Nodup ∧ rs ≠ [] ∧ ∀ r, r ∈ rs ↔ r ∈ Reports P A L) ∧
  (∀ c L, c.Representable → L.Representable → Planned c.prog c.ann L →
    (F.intake c L = true ↔ c.Intake L.rows)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    EvalLaw c (c.prog.bound A L.rows) (F.eval c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    SweepLaw c (c.prog.bound A L.rows) (F.sweep c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    Entries.Agree (F.sweep c A L) (F.eval c A L)) ∧
  (∀ c A L π, c.δ = F.precision → c.Representable → Setup c A L →
    HasEntry (F.sweep c A L) π →
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    TotalLaw c (c.prog.bound A L.rows) (F.total c A L)) ∧
  (∀ c A L, c.δ = F.precision → c.Representable → Setup c A L →
    Entries.Agree (F.total c A L) (F.sweep c A L)) ∧
  (∀ c A L π, c.δ = F.precision → c.Representable → Setup c A L →
    HasEntry (F.total c A L) π →
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.total c A L) ∧
      Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L)) ∧
  (∀ c A L π, c.δ = F.precision → c.Representable → L.Representable → Setup c A L →
    HasEntry (F.total c A L) π →
    (∀ k, Needed c A L π k ↔ (F.query c A L π).1.Spells k) ∧
    (∀ k, Known c A L π k ↔ (F.query c A L π).2.Spells k)) ∧
  (∀ c A L π, c.δ = F.precision → c.Representable → L.Representable → Setup c A L →
    HasEntry (F.total c A L) π →
    match F.must c A L π with
    | .all => ∀ k, Must c A L π k
    | .keys ks => ∀ k, Must c A L π k ↔ k ∈ ks)

end Lemma.Ir
