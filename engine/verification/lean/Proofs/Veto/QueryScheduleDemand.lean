module
public import Proofs.Veto.QuerySchedule

@[expose] public section

namespace Lemma.Ir.QuerySchedule

open Execution.Conditions ScalarSchedule

variable {c t : Ctx} {A : Annotations} {π : Place} {p k : Key}
  {es ts : List Entry} {d : Region c} {later : Region t} {guards next : Set Place}

theorem active (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    PathActive c A π guards p ↔ PathActive c A π Set.univ p := by
  unfold PathActive
  refine and_congr_right (fun _ => ?_)
  simpa only [cut_iff setup] using cut_complete (src := PathSource c A p)
    (seed := fun y => ReportedRequired c A y []) law inside entry cover

theorem demand (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    PathDemand c A π guards k ↔ PathDemand c A π Set.univ k := by
  simp only [PathDemand,active setup law inside entry cover]

/-- Selection may change after a request extension. Completeness of the
later schedule alone suffices. The earlier guard set may be arbitrary. -/
theorem shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (law : TotalLaw t ts) (inside : later.active π) (entry : HasEntry ts π)
    (cover : Covers later ts π next)
    (hit : PathDemand t A π next k) : PathDemand c A π guards k := by
  apply PathDemand.shrinks setup valid ext
  obtain ⟨Φ,l,pend,free,matched,missing,sited,viable,all⟩ :=
    (demand valid law inside entry cover).mp hit
  exact ⟨Φ,l,pend,free,matched,missing,sited,viable,
    fun g _ => all g (Set.mem_insert_of_mem _ (Set.mem_univ _))⟩

theorem shrinking (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (law : TotalLaw t ts) (inside : later.active π) (entry : HasEntry ts π)
    (cover : Covers later ts π next)
    (need : PathDemand t A π next k ∨ Known t A π k) :
    PathDemand c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) := by
  exact need.imp (shrinks setup valid ext law inside entry cover) (Known.earlier setup valid ext)

end Lemma.Ir.QuerySchedule
