module
public import Proofs.Veto.QuerySchedule
public import Proofs.Query.WidePathsShrink
public import Proofs.Veto.ScalarScheduleLogResult
public import Proofs.Query.ConditionGuardLoop

@[expose] public section

namespace Lemma.Ir.WideSchedule

open Execution.Conditions ScalarSchedule PatternWitness PatternWitness.Work

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {src : Place → Prop}
  {es ts : List Entry} {d : Region c} {later : Region t} {guards next : Set Place}
  {ids : Indices}

theorem pass (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    WidePass c A π guards src ↔ WidePass c A π Set.univ src :=
  QuerySchedule.cut_complete (seed := fun y => ¬ WideCan c A y) law inside entry cover

theorem paths (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    WidePaths c A π guards k ↔ WidePaths c A π Set.univ k := by
  simp only [WidePaths,pass law inside entry cover]

theorem key (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    WideKey c A π guards k ↔ WideKey c A π Set.univ k := by
  simp only [WideKey,pass law inside entry cover]

/-- Guard lists can change under extensions. Only the later scan
needs to cover the repeated places in its own region. -/
theorem shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (law : TotalLaw t ts) (inside : later.active π) (entry : HasEntry ts π)
    (cover : Covers later ts π next)
    (hit : WidePaths t A π next k) : WidePaths c A π guards k := by
  apply WidePaths.shrinks setup valid ext
  obtain ⟨Φ,l,visit,free,matched,missing,sited,all⟩ :=
    (paths law inside entry cover).mp hit
  exact ⟨Φ,l,visit,free,matched,missing,sited,
    fun g _ => all g (Set.mem_insert_of_mem _ (Set.mem_univ _))⟩

theorem shrinking (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (law : TotalLaw t ts) (inside : later.active π) (entry : HasEntry ts π)
    (cover : Covers later ts π next)
    (need : WidePaths t A π next k ∨ Known t A π k) :
    WidePaths c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  need.imp (shrinks setup valid ext law inside entry cover) (Known.earlier setup valid ext)

/-- The scan's actual indices cover every repeated terminal, without
duplicates. One list therefore suffices for all source predicates. -/
theorem scan_complete (law : TotalLaw c es) (inside : d.active π) (entry : HasEntry es π)
    (scan : Execution.Conditions.Selected d es ids) :
    ∃ guards : List Place, Row (es.map Entry.place) ids.val guards ∧ guards.Nodup ∧
      2 * guards.length ≤ es.length ∧ Covers d es π {g | g ∈ guards} ∧
      (∀ src, WidePass c A π {g | g ∈ guards} src ↔ WidePass c A π Set.univ src) ∧
      (∀ k, WidePaths c A π {g | g ∈ guards} k ↔ WidePaths c A π Set.univ k) := by
  obtain ⟨v,log,rfl,recorded,auth,tracks⟩ := scan
  obtain ⟨guards,mapped⟩ := recorded.row tracks
  obtain ⟨nd,_,terminal,bound⟩ := auth.schedule law recorded tracks mapped
  have cover := covers_terminal (π := π) (guards := {g | g ∈ guards}) law terminal
  exact ⟨guards,mapped,nd,(bound π).1,cover,fun _ => pass law inside entry cover,
    fun _ => paths law inside entry cover⟩

end Lemma.Ir.WideSchedule
