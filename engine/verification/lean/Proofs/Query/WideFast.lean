module
public import Proofs.Query.LabelFree
public import Proofs.Query.ConditionFastPlain
public import Proofs.Query.ViableRegressions
public import Proofs.Query.StableRowSelection

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

variable {c : Ctx} {A : Annotations} {π g : Place} {r : GuardResult}
    {guards : Set Place} {k : Key} {src : Place → Prop}

private theorem strict_can {Φ : Frame} {e p : Expr}
    (can : WideCan c A ⟨Φ,e⟩) (part : p ∈ e.strictParts) :
    WideCan c A ⟨Φ,p⟩ := by
  cases can with
  | strict _ all => exact all p part
  | _ => simp [Expr.strictParts,Expr.bodyOp?] at part

/-- Without an active singleton choice, a fixed guard result cannot
    block any viable place in the region. -/
theorem Region.blocked_iff (d : Region c) (inside : d.active π)
    (plain : ∀ {y}, d.active y → singleChoice y.expr = false) :
    WideSplit c A g r π ↔ ¬ WideCan c A π := by
  refine ⟨fun block => ?_,fun h => .base h⟩
  induction block with
  | base h => exact h
  | strict part _ ih =>
    exact fun can => ih (d.closed inside (.strict part)) (strict_can can part)
  | «name» defn member _ ih =>
    exact fun can => ih (d.closed inside (.name defn member)) (can.named_member defn member)
  | guard | ways | branch => exact Bool.noConfusion (plain inside)

/-- An actual source below a primitive or a name reaches a viable child.
    The original key is retained while moving to the first read. -/
theorem Region.source_live (d : Region c) (inside : d.active π)
    (plain : ∀ {y}, d.active y → singleChoice y.expr = false)
    (includeSource : ∀ y, SourceDemand c A y k → src y)
    (can : WideCan c A π) (source : SourceDemand c A π k) :
    ¬ SourceExclusion c (WideSplit c A g r) g r src π := by
  intro cut
  induction cut with
  | absent h => exact h (includeSource _ source)
  | blocked h => exact (d.blocked_iff inside plain).mp h can
  | branch => exact Bool.noConfusion (plain inside)
  | prim _ ih =>
    obtain ⟨Φ,j,path,rest⟩ := source
    rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
    · cases eq
    cases edge with
    | step step _ mem =>
      cases step with
      | step s =>
        cases s
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
        exact ih p hp (d.closed inside (.strict hp)) (can.prim_arg hp) ⟨Φ,j,tail,rest⟩
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h
  | «name» defn member _ ih =>
    obtain ⟨Φ,j,path,rest⟩ := source
    rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
    · cases eq
    cases edge with
    | step step _ mem =>
      cases step with
      | step s =>
        cases s with
        | «name» hd hm =>
          change c.prog.definitions[_]? = _ at hd
          rw [defn] at hd
          cases hd
          rw [member] at hm
          cases hm
          cases List.mem_singleton.mp mem
          exact ih (d.closed inside (.name defn member)) (can.named_member defn member)
            ⟨Φ,j,tail,rest⟩
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h

theorem Region.guarded_iff (d : Region c) (inside : d.active π)
    (plain : ∀ {y}, d.active y → singleChoice y.expr = false) :
    GuardedDemand c A π guards k ↔ WideDemand c A π k := by
  refine ⟨fun h => h.1,fun wide => ⟨wide,?_⟩⟩
  intro l last g _
  exact ⟨false,d.source_live inside plain (fun _ src free => free.absent last src) wide.2.1 wide.1⟩

end Lemma.Ir.Execution.Conditions
