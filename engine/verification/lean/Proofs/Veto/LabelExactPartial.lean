module
public import Proofs.Veto.LabelExact
public import Proofs.Veto.ScalarPartialExact
public import Proofs.Veto.WideScheduleGraph

@[expose] public section

namespace Lemma.Ir

open ScalarRoutes

variable {c : Ctx} {D : Definition} {owner l : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {guards : Set Place} {k : Key} {r : Set Key}
  {ranges : Bool → Set Value} {routes : Bool → Paths}

/-- A partial request needs one compatible successful route per
remaining candidate. No comparison to an empty request is needed,
including for independent fallback overrides elsewhere. -/
theorem GuardedDemand.partial_exact (setup : Setup c A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (supported : ScalarRoutes.Covered c D x routes r)
    (active : guardPlace c l ∈ guards) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (GuardedDemand c A π guards k ↔ SemanticNeeded c A π k) ∧
    (SemanticNeeded c A π k ↔ Candidate c routes r k) := by
  intro π
  have candidate : GuardedDemand c A π guards k → Candidate c routes r k := by
    intro need
    obtain ⟨_,_,_,_,_,missing,_⟩ := need.1.1
    exact ⟨missing,residual.bound setup root.definition need.1.1,need.read root regions active⟩
  have relevant : Candidate c routes r k → SemanticNeeded c A π k :=
    fun h => (supported k h).relevant setup root.definition target h.1
  exact ⟨⟨relevant ∘ candidate,cover setup⟩,⟨candidate ∘ cover setup,relevant⟩⟩

namespace WideSchedule

open Execution.Conditions ScalarSchedule PatternWitness PatternWitness.Work

variable {es : List Entry} {π : Place} {d : Execution.Conditions.Region c}
  {ids : Indices} {chosen : List Place}

theorem labels (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    GuardedDemand c A π guards k ↔ GuardedDemand c A π Set.univ k := by
  simp only [GuardedDemand,LabelPass,pass law inside entry cover]

theorem selected_labels (law : TotalLaw c es) (inside : d.active π) (entry : HasEntry es π)
    (scan : Execution.Conditions.Selected d es ids)
    (mapped : Row (es.map Entry.place) ids.val chosen) :
    GuardedDemand c A π {g | g ∈ chosen} k ↔ GuardedDemand c A π Set.univ k :=
  labels law inside entry (scan_cover law scan mapped)

/-- The actual repeated-guard IDs suffice even when the designated
structural guard occurs just once and is absent from the schedule. -/
theorem selected_exact (setup : Setup c A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ b, ScalarRoutes.Region c D l b x (ranges b) (routes b))
    (residual : Remaining c D x r) (supported : ScalarRoutes.Covered c D x routes r)
    (law : TotalLaw c es) (inside : d.active ⟨c.rootInstance.frame owner,x⟩)
    (scan : Execution.Conditions.Selected d es ids)
    (mapped : Row (es.map Entry.place) ids.val chosen) :
    let place : Place := ⟨c.rootInstance.frame owner,x⟩
    GuardedDemand c A place {g | g ∈ chosen} k ↔ SemanticNeeded c A place k := by
  intro place
  exact (selected_labels law inside (law.2.1 place (.root target)) scan mapped).trans
    (GuardedDemand.partial_exact setup root target regions residual supported (Set.mem_univ _)).1

end WideSchedule
end Lemma.Ir
