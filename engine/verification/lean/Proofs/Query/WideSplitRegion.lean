module
public import Proofs.Query.WideSplitRun
public import Proofs.QueryRequired

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {π g : Place} {seed target F : Place → Prop}
  {R : Place → Instance → Prop} {r : GuardResult}

/-- Propagation uses only direct dependencies. For a fixed decision
the unselected arm need not be blocked. -/
theorem SplitBlocked.transport (block : SplitBlocked c.prog seed g r π)
    (inside : F π) (closed : ∀ {p q}, F p → RequiredRule.Needs c R p q → F q)
    (move : ∀ y, F y → seed y → target y) :
    SplitBlocked c.prog target g r π := by
  induction block with
  | base h => exact .base (move _ inside h)
  | strict part _ ih => exact .strict part (ih (closed inside (.strict part)))
  | «name» hd hm _ ih => exact .name hd hm (ih (closed inside (.name hd hm)))
  | guard _ ih => exact .guard (ih (closed inside (.choose (by simp))))
  | ways _ _ yes no =>
    exact .ways (yes (closed inside (.choose (by simp))))
      (no (closed inside (.choose (.inl rfl))))
  | branch same _ _ yes no =>
    exact .branch same (fun eq => yes eq (closed inside (.choose (by simp))))
      (fun eq => no eq (closed inside (.choose (.inl rfl))))

theorem SplitBlocked.active_iff (inside : F π)
    (closed : ∀ {p q}, F p → RequiredRule.Needs c R p q → F q) :
    SplitBlocked c.prog (fun y => ¬ F y ∨ seed y) g r π ↔ SplitBlocked c.prog seed g r π :=
  ⟨fun h => h.transport inside closed (fun _ active first => first.resolve_left (not_not.mpr active)),
   fun h => h.transport inside closed (fun _ _ first => .inr first)⟩

theorem SplitBlocked.map (block : SplitBlocked c.prog seed g r π)
    (move : ∀ y, seed y → target y) :
    SplitBlocked c.prog target g r π :=
  block.transport (R := fun _ _ => False) (F := fun _ => True) trivial
    (fun _ _ => trivial) (fun y _ => move y)

namespace PatternWitness.Work

theorem restrict_blocked_region [DecidableEq Place] {es : List Entry} {base : Place → Bool}
    {b : Bool} (law : TotalLaw c es)
    (seeds : ∀ y, HasEntry es y → (base y = true ↔ ¬ F y ∨ seed y))
    (entry : HasEntry es π) (inside : F π)
    (closed : ∀ {p q}, F p → RequiredRule.Needs c R p q → F q) :
    π ∈ restrict c.prog es base g b ↔ SplitBlocked c.prog seed g (.decision b) π :=
  (restrict_blocked (seed := fun y => ¬ F y ∨ seed y) law seeds entry).trans
    (SplitBlocked.active_iff inside closed)

end PatternWitness.Work
end Lemma.Ir
