module
public import Specification.Link.Plan
public import Specification.Link.ReasonsShared

/-! The reasons of the kinds size and steps: `plan::size_reasons::size_reports` and
`plan::reasons::steps_reasons` against `Reports` (`Specification/Ir/Reports.lean`).

For the plan data, the spot and any incoming vector of reports, the function ends and its result is
the incoming reports and then `new`, which stands for exactly the reports of `Reports P A L` of its
kind at the spot: every report of `new` stands for one of them, every one of them is stood for by one
of `new`, and no two of `new` stand for the same. A `Vec` of the Rust holds at most `Usize.max`
items, so the incoming reports and those of the kind at the spot are no more than that. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `size_reasons` gives the reports of the kind size at the spot, and no others. -/
def Decide.reasonsSize : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), SharedOccsFrames d.program d.annotations P A L sh →
    ∀ (s : plan.reports.Spot) (x : Spot), SpotRep s x →
    ∀ out : alloc.vec.Vec plan.reports.Report,
      (∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = .size ∧ y.spot = x) →
        out.val.length + ys.length ≤ Usize.max) →
      ∃ out' new, plan.reasons.size_reasons d.program d.annotations sh s out = .ok out' ∧
        out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .size ∧ y.spot = x ∧ ReportRep r y) ∧
        (∀ y ∈ Reports P A L, y.kind = .size → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
        new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

/-- `steps_reasons` gives the reports of the kind steps at the spot, and no others. -/
def Decide.reasonsSteps : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), SharedOccsFrames d.program d.annotations P A L sh →
    ∀ (s : plan.reports.Spot) (x : Spot), SpotRep s x →
    ∀ out : alloc.vec.Vec plan.reports.Report,
      (∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = .steps ∧ y.spot = x) →
        out.val.length + ys.length ≤ Usize.max) →
      ∃ out' new, plan.reasons.steps_reasons d.program d.annotations d.limits sh s out = .ok out' ∧
        out'.val = out.val ++ new ∧
        (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .steps ∧ y.spot = x ∧ ReportRep r y) ∧
        (∀ y ∈ Reports P A L, y.kind = .steps → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
        new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

/-- `holds_program` decides the premises of the kind steps at the program (`Spot.Holds`): the bound
within the limits, the room of the query within `roomCap` when the evidence is a ranking, and the
room of the Hermite normal form of the query (`Program.HnfRoom`). Whether the evidence is a ranking
reads `A.member` and `A.unitRank` where `AnnRep` says nothing (`AnnRepAll`, as `Decide.ranked`). -/
def Decide.holdsSteps : Prop :=
  ∀ rp ra (P : Program) (A : Annotations) (L : Limits) (rl : plan.reports.Limits)
    (sh : plan.Shared), PlanInputs rp ra P A → AnnRepAll ra A → LimitsRep rl L →
    SharedOccsFrames rp ra P A L sh →
    ∃ b, plan.holds_program rp ra rl sh plan.reports.Rejection.Steps = .ok b ∧
      (b = true ↔ Spot.Holds P A L .steps .program)

/-- `query_room` is the room of the query (`Program.queryRoom`) saturated at `planCap`, for the
occurrences and the frames that `program_bound` reads (`Decide.programBound`) and `N` the rows, of
evidence that is a ranking (the planner counts the room of no other). -/
def Decide.queryRoom : Prop :=
  ∀ rp ra P A (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (frames : Slice U128) (rows : Usize),
    PlanInputs rp ra P A → RankedProgram P A →
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx →
    List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A rows.val d) planCap)
      frames.val (List.range P.definitions.length) →
    ∃ r, plan.room.query_room rp ra occs frames rows = .ok r ∧
      r.val = Nat.min (P.queryRoom A rows.val) planCap

/-- `unit_span_failures` lists each member, by definition and label, whose unit vectors fail the
room of the Hermite normal form (`Program.HnfRoom`), once, and no other. -/
def Decide.unitSpan : Prop :=
  ∀ rp ra (P : Program) (A : Annotations), PlanInputs rp ra P A →
    ∃ out, plan.room.unit_span_failures rp ra = .ok out ∧
      (out.val.map fun p => (p.1.val, p.2.val)).Nodup ∧
      ∀ d l, (d, l) ∈ out.val.map (fun p => (p.1.val, p.2.val)) ↔
        ∃ D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧
          Hnf.amountDim m.ty = some dim ∧
          ¬ Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)

/-- The Rust decides and reports the room of the query (`queryRoom ≤ roomCap`, `Program.HnfRoom`):
the premises and the reasons of the kind steps (`plan::room`). That it does is not proven yet, so
this is a hypothesis of `planRefines`. -/
def Decide.room : Prop := Decide.holdsSteps ∧ Decide.reasonsSteps

end Lemma.Link
