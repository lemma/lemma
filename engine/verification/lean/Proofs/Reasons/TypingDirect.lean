module
public import Proofs.Plan.TypingMachineBase
public import Proofs.Reasons.ScopeSequence

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.SC

/-- Require successful delivery in proofs about the direct writer. In particular
a storage stop cannot satisfy any postcondition asserting delivery. -/
def delivered (run : Emission Unit) : Result ReportsVec := do
  let (result,()) ← run
  match result with
  | .Ok v => ok v
  | .Err _ => fail Error.assertionFailure

theorem delivered_ok {run : Emission Unit} {out : ReportsVec} :
    delivered run = ok out ↔ run = ok (.Ok out,()) := by
  constructor
  · intro step
    obtain ⟨⟨r,⟨⟩⟩,eq,rest⟩ := (HeapSpec.bind_eq_ok ..).mp step
    cases r <;> simp at rest
    subst out
    exact eq
  · rintro rfl
    simp [delivered]

theorem delivered_bind {α : Type} (x : Result α) (next : α → Emission Unit) :
    delivered (Std.bind x next) = Std.bind x (fun y => delivered (next y)) := by
  unfold delivered
  rw [Std.bind_assoc]

theorem delivered_if (p : Prop) [Decidable p] (x y : Emission Unit) :
    delivered (if p then x else y) = if p then delivered x else delivered y := by
  split <;> rfl

theorem delivered_value (x : ReportsVec) : delivered (ok (.Ok x,())) = ok x := delivered_ok.mpr rfl

def Delivered (post : ReportsVec → Prop)
    (pair : core.result.Result ReportsVec eval.storage.Stop × Unit) : Prop :=
  match pair.1 with
  | .Ok v => post v
  | .Err _ => False

theorem delivered_spec {run : Emission Unit} {post : ReportsVec → Prop} :
    Spec' (delivered run) post ↔ Spec' run (Delivered post) := by
  constructor
  · rintro ⟨v,call,proof⟩
    exact ⟨(.Ok v,()),delivered_ok.mp call,proof⟩
  · rintro ⟨⟨result,⟨⟩⟩,call,proof⟩
    cases result with
    | Err => exact False.elim proof
    | Ok v => exact ⟨v,delivered_ok.mpr call,proof⟩

theorem report_then {α : Type} (out : ReportsVec) (r : Result plan.reports.Report)
    (b : Prop) [Decidable b] (next : ReportsVec → Result α) :
    (if b then Std.bind r (fun x => Std.bind (out.push x) next) else next out) =
      Std.bind (if b then Std.bind r (fun x => out.push x) else ok out) next := by
  split <;> simp [Std.bind_assoc]

theorem report_else {α : Type} (out : ReportsVec) (r : Result plan.reports.Report)
    (b : Prop) [Decidable b] (next : ReportsVec → Result α) :
    (if b then next out else Std.bind r (fun x => Std.bind (out.push x) next)) =
      Std.bind (if b then ok out else Std.bind r (fun x => out.push x)) next := by
  split <;> simp [Std.bind_assoc]

theorem report_else_eq {α : Type} (out : ReportsVec) (r : Result plan.reports.Report)
    (b : Prop) [Decidable b] (yes : Result α) (next : ReportsVec → Result α)
    (same : yes = next out) :
    (if b then yes else Std.bind r (fun x => Std.bind (out.push x) next)) =
      Std.bind (if b then ok out else Std.bind r (fun x => out.push x)) next := by
  rw [same, report_else]

end Lemma.Link.SC
