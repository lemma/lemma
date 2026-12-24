module
public import Proofs.Reasons.AssembleLoop
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reasons.Scope
public import Proofs.Reasons.Typing
public import Proofs.Reasons.Ranking
public import Proofs.Plan.DecisionsOnly
public import Proofs.Plan.OccurrenceStorage
public import Proofs.ExecutionWrites

/-! `Decide.reports`: the reports of `plan::reports` are exactly those of `Reports`, each once, in
the order of the reports. From
the reasons of the three kinds at a spot, the decisions of the Rust, and the capacity of the
reports. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem reports_checked : ReportsChecked :=
  reports_of_steps (hyps_of decisions) (fun P A hP hA => reports_capacity P A hP hA)
    reasonsScope_proof reasonsTyping_proof reasonsRanking_proof

theorem reports_proof : Decide.reports := by
  intro d P A rep fits annotations room
  obtain ⟨v,run,sound,complete,distinct,_⟩ := reports_checked d P A rep fits annotations room
  exact ⟨v,run,sound,complete,distinct⟩

/-- Each prefix of the actual report vector fits the signed byte limit on
64 bits, including the output of a rejected program. -/
theorem report_prefix_layout64 {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (program : P.Representable) (annotations : Annotations.Representable P A)
    (fits : P.Fits) (fitsAnn : Annotations.Fits P A) (room : DataRoom d.program d.annotations)
    {stride : Nat} (size : stride ≤ 128)
    {out : alloc.vec.Vec plan.reports.Report}
    (run : plan.reports d.program d.annotations = .ok out)
    {written : List plan.reports.Report} (before : List.IsPrefix written out.val) :
    written.length * stride < 2 ^ 63 := by
  obtain ⟨rs,call,sound,_,distinct⟩ := reports_proof d P A rep fits fitsAnn room
  rw [run] at call
  have same := Aeneas.Std.Result.ok_injective call
  subst rs
  obtain ⟨ys,rel⟩ := forall₂_choose (R := ReportRep) out.val (fun r hr => by
    obtain ⟨x,_,hx⟩ := sound r hr
    exact ⟨x,hx⟩)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right stride before.length_le)
  rw [rel.length_eq]
  apply reports_layout64 program annotations size ys (nodup_of_before (forall₂_before rel distinct))
  intro x hx
  obtain ⟨r,hr,rx⟩ := forall₂_mem_right rel hx
  obtain ⟨y,hy,ry⟩ := sound r hr
  rwa [ReportRep.unique rx ry]

open Lemma.Ir.Execution

/-- Only the output slot can exhaust the layout of a scope diagnostic.
The path fits on both widths, even for an invalid annotation. -/
theorem diagnostic_layout {path : List Usize} (short : path.length < nodeLimit)
    (g : Growth) (holds repeated : Bool) {word stride written : Nat}
    (small : word ≤ 8) (slot : (written + 1) * stride < 2 ^ (Usize.numBits - 1)) :
    Addressable Usize.numBits (diagnosticEvents g word stride written holds repeated path) := by
  have payload : path.length * word < 2 ^ (Usize.numBits - 1) :=
    layout_of_room (by have := nodeLimit_room.1; omega) (by omega)
  by_cases needed : (holds && !repeated) = true
  · simp only [diagnosticEvents,diagnosticPath,needed,ite_true]
    refine Addressable.append ?_ (g.push_layout slot)
    unfold freshEvents
    split <;> simp [Addressable,payload]
  · simp [diagnosticEvents,diagnosticPath,needed,Addressable]

end Lemma.Link
