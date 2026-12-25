module
public import Proofs.Query.PathDemand
public import Proofs.Veto.ScalarScheduleTerminal
public import Proofs.Query.ConditionContext

/-! A decision can exclude a path through the absence of a matching source
or through impossibility of a successful result. Both derivations use the
same choice places, even though the seeds for the second depend on the receiver analysis. -/

@[expose] public section

namespace Lemma.Ir.QuerySchedule

open Execution.Conditions PatternWitness PatternWitness.Work ScalarSchedule

variable {c : Ctx} {A : Annotations} {π g h : Place} {src : Place → Prop}
  {es : List Entry} {b : Bool} {r : GuardResult} {d : Region c}

variable {seed : Place → Prop}

theorem source_rebase {old next : Place → Prop} (same : ConditionAt c.prog h g)
    (move : ∀ q, old q → next q) (excluded : SourceExclusion c old g r src π) :
    SourceExclusion c next h r src π := by
  induction excluded with
  | absent miss => exact .absent miss
  | blocked block => exact .blocked (move _ block)
  | prim _ ih => exact .prim ih
  | «name» defn member _ ih => exact .name defn member ih
  | branch guard _ _ yes no =>
    exact .branch guard (fun hit => yes (fun condition => hit (forward same condition)))
      (fun hit => no (fun condition => hit (forward same condition)))

theorem rebase (same : ConditionAt c.prog h g) (excluded : ExcludesSources c A g r src π) :
    ExcludesSources c A h r src π :=
  source_rebase same (fun _ => ScalarSchedule.rebase same) excluded

abbrev Cut (c : Ctx) (seed : Place → Prop) (g : Place) (r : GuardResult) :=
  SourceExclusion c (SplitBlocked c.prog seed g r) g r

theorem cut_rebase (same : ConditionAt c.prog h g) (excluded : Cut c seed g r src π) :
    Cut c seed h r src π := by
  apply source_rebase same _ excluded
  intro q block
  induction block with
  | base old => exact .base old
  | strict part _ ih => exact .strict part ih
  | «name» defn member _ ih => exact .name defn member ih
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch aligned _ _ yes no => exact .branch (forward same aligned) yes no

private def Always (c : Ctx) (seed : Place → Prop) (src : Place → Prop) (π : Place) : Prop :=
  ∀ h r, Cut c seed h r src π

/-- At the first choice that needs the decision, the chosen arm already
excludes the source unconditionally. Keep the stronger impossibility
witness when the choice is part of a blocking derivation. -/
private def Change (d : Region c) (es : List Entry) (seed : Place → Prop)
    (src : Place → Prop) (g : Place) (b : Bool) : Prop :=
  ∃ Φ x test y ty, let p : Place := ⟨Φ,.choose x [(test,y)] ty⟩
    let child : Place := ⟨Φ,if b then y else x⟩
    d.active p ∧ HasEntry es p ∧ ConditionAt c.prog g ⟨Φ,test⟩ ∧ Always c seed src child ∧
      ((¬ src ⟨Φ,test⟩ ∧ ¬ Always c seed src p) ∨
       (¬ NeutralBlock c seed p ∧ NeutralBlock c seed child))

private theorem change {base aligned : Place → Bool}
    (input : BlockedInputs c es g seed base aligned) (inside : d.active π) (entry : HasEntry es π)
    (excluded : Cut c seed g (.decision b) src π) :
    Always c seed src π ∨ Change d es seed src g b := by
  induction excluded with
  | absent miss => exact .inl fun _ _ => .absent miss
  | blocked block =>
    rcases block_boundary input inside entry block with plain | hit
    · exact .inl fun h r => .blocked (plain h r)
    obtain ⟨Φ,x,test,y,ty,active,mem,same,notBoth,arm⟩ := hit
    exact .inr ⟨Φ,x,test,y,ty,active,mem,same,
      fun h r => .blocked (arm h r),.inr ⟨notBoth,arm⟩⟩
  | prim _ ih =>
    by_cases hit : Change d es seed src g b
    · exact .inr hit
    exact .inl fun h r => .prim fun p hp =>
      ((ih p hp (d.closed inside (.strict hp)) (part_entry input.law entry hp)).resolve_right hit) h r
  | «name» defn member _ ih =>
    exact (ih (d.closed inside (.name defn member))
      (name_entry input.law entry defn member)).imp_left
      (fun child h r => .name defn member (child h r))
  | @branch Φ test x y ty guard _ _ yes no =>
    have left := fun compat => no compat (d.closed inside (.choose (.inl rfl)))
      (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
    have right := fun compat => yes compat (d.closed inside (.choose (by simp)))
      (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
    by_cases same : ConditionAt c.prog g ⟨Φ,test⟩
    · by_cases plain : Always c seed src ⟨Φ,.choose x [(test,y)] ty⟩
      · exact .inl plain
      right
      cases b
      · exact (left (fun _ => rfl)).elim (fun arm =>
          ⟨Φ,x,test,y,ty,inside,entry,same,arm,.inl ⟨guard,plain⟩⟩) id
      · exact (right (fun _ => rfl)).elim (fun arm =>
          ⟨Φ,x,test,y,ty,inside,entry,same,arm,.inl ⟨guard,plain⟩⟩) id
    rcases left (fun hit => absurd hit same) with lhs | hit
    · exact (right (fun hit => absurd hit same)).imp_left fun rhs h r =>
        .branch guard (fun _ => rhs h r) (fun _ => lhs h r)
    · exact .inr hit

private theorem distinct (no : Change d es seed src g false) (yes : Change d es seed src g true) :
    Repeated d es g := by
  obtain ⟨Φ,x,test,y,ty,active,entry,same,left,why⟩ := no
  obtain ⟨Ψ,x',test',y',ty',active',entry',same',right,why'⟩ := yes
  refine ⟨_,_,?_,active,entry,⟨Φ,x,test,y,ty,rfl,same⟩,
    active',entry',⟨Ψ,x',test',y',ty',rfl,same'⟩⟩
  intro eq
  cases eq
  rcases why with ⟨guard,needed⟩ | ⟨needed,blocked⟩
  · exact needed (fun h r => .branch guard (fun _ => right h r) (fun _ => left h r))
  rcases why' with ⟨guard,needed'⟩ | ⟨_,blocked'⟩
  · exact needed' (fun h r => .branch guard (fun _ => right h r) (fun _ => left h r))
  exact needed (fun h r => .ways (blocked' h r) (blocked h r))

/-- The two exclusion proofs may use different rules at the same choice.
If either uses source exclusion, both arms exclude and its guard has no
source. Otherwise both arms are blocked. Either contradicts dependence
on that decision, leaving only distinct choice places. -/
theorem cut_repeated_or_unconditional (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π)
    (no : Cut c seed g (.decision false) src π)
    (yes : Cut c seed g (.decision true) src π) :
    Repeated d es g ∨ ∀ h r, Cut c seed h r src π := by
  classical
  have input : BlockedInputs c es g seed (fun y => decide (seed y))
      (fun y => decide (ConditionAt c.prog g y)) :=
    ⟨law,fun _ _ => decide_eq_true_iff,fun _ _ => decide_eq_true_iff⟩
  rcases change input inside entry no with plain | left
  · exact .inr plain
  rcases change input inside entry yes with plain | right
  · exact .inr plain
  exact .inl (distinct left right)

theorem cut_iff (setup : Setup c A) :
    Cut c (fun y => ReportedRequired c A y []) g r src π ↔ ExcludesSources c A g r src π :=
  ⟨fun h => SourceExclusion.pull h rfl
    (fun _ block => SplitRequired.accepting.mpr block.to_required) (fun _ eq => eq) (fun _ need => need),
   fun h => SourceExclusion.pull h rfl
    (fun _ block => .of_required setup (SplitRequired.accepting.mp block)) (fun _ eq => eq)
    (fun _ need => need)⟩

theorem repeated_or_unconditional (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π)
    (no : ExcludesSources c A g (.decision false) src π)
    (yes : ExcludesSources c A g (.decision true) src π) :
    Repeated d es g ∨ ∀ h r, ExcludesSources c A h r src π := by
  exact (cut_repeated_or_unconditional law inside entry ((cut_iff setup).mpr no)
    ((cut_iff setup).mpr yes)).imp_right fun plain h r => (cut_iff setup).mp (plain h r)

/-- A schedule covering repeated terminal conditions is complete
for any source and any guard-independent initial blockage. -/
theorem cut_complete {guards : Set Place} (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    (∀ g ∈ insert π guards, ∃ b, ¬ Cut c seed g (.decision b) src π) ↔
    (∀ g ∈ insert π Set.univ, ∃ b, ¬ Cut c seed g (.decision b) src π) := by
  constructor
  · intro retained g _
    by_contra impossible
    have drop : ∀ b, Cut c seed g (.decision b) src π := by
      intro b
      by_contra keep
      exact impossible ⟨b,keep⟩
    rcases cut_repeated_or_unconditional law inside entry (drop false) (drop true) with rep | plain
    · obtain ⟨h,mem,same⟩ := cover g rep
      obtain ⟨b,keep⟩ := retained h mem
      exact keep (cut_rebase same (drop b))
    · obtain ⟨b,keep⟩ := retained π (Set.mem_insert _ _)
      exact keep (plain π (.decision b))
  · exact fun retained g _ => retained g (Set.mem_insert_of_mem _ (Set.mem_univ _))

end Lemma.Ir.QuerySchedule
