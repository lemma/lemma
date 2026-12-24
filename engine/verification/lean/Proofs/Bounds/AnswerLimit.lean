module
public import Proofs.Bounds.ListWidth
public import Proofs.TotalExists

/-! Program and request bounds for evaluation and the total answer used
in a dependency traversal. No concrete answer, trace, heap or proof of a
width cap occurs in the allowances. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Ir.BoundProof Lemma.Link.QueryContract

variable {c : Ctx} {es : List Entry}

/-- Work of the answer alone. Only its heap carries over to a query. -/
noncomputable def answerBound (c : Ctx) : Nat :=
  answerLimit c c.ann (listLimit c c.ann) (readLimit c (listLimit c c.ann))

/-- The same allowance covers evaluation, sweep and total preparation. -/
noncomputable def machineBound (c : Ctx) : Nat :=
  max (planWork c.prog c.ann) (answerBound c)

theorem entries_bound (setup : Setup c c.ann) (law : TotalLaw c es) :
    es.length ≤ placeCount c c.ann (listLimit c c.ann) :=
  answer_count setup law.1 law.placedIn (widths setup law).memo

theorem eval_bound (setup : Setup c c.ann) (law : EvalLaw c es) :
    machineWork c es ≤ machineBound c := by
  obtain ⟨_,total⟩ := setup.structural.total
  exact evalWork_le setup total (widths setup total) law

theorem sweep_bound (setup : Setup c c.ann) (law : SweepLaw c es) :
    machineWork c es ≤ machineBound c := by
  obtain ⟨_,total⟩ := setup.structural.total
  exact sweepWork_le setup total (widths setup total) law

theorem total_bound (setup : Setup c c.ann) (law : TotalLaw c es) :
    machineWork c es ≤ machineBound c :=
  totalMachineWork_le setup law (widths setup law)

theorem inherited_bound (setup : Setup c c.ann) : totalWork c ≤ answerBound c := by
  obtain ⟨_,total⟩ := setup.structural.total
  exact totalWork_le setup total (widths setup total)

end Lemma.Machine

namespace Lemma.Ir.Execution

open Lemma.Machine Lemma.Link Lemma.Link.QueryContract Lemma.Size

variable {c : Ctx} {es : List Entry}

theorem total_bytes_bound (setup : Setup c c.ann) (law : TotalLaw c es) :
    stepBytes es (machineBound c) ≤ programStepBytes c.prog (machineBound c) :=
  programStepBytes_sufficient setup law (total_bound setup law)

end Lemma.Ir.Execution
