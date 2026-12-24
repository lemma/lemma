module
public import Proofs.Veto.LabelExactRegion

@[expose] public section

namespace Lemma.Ir

variable {c w : Ctx} {D : Definition} {owner l : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {guards : Set Place} {k : Key}

/-- The root flag distinguishes a nested occurrence of the same label,
even if it came from a branch unconstrained on this decision. -/
theorem GuardedDemand.survives
    (need : GuardedDemand c A ⟨c.rootInstance.frame owner,x⟩ guards k)
    (active : guardPlace c l ∈ guards) :
    ∃ b field, (∀ i, (i,true) = field → k = [.label i]) ∧ ¬ LabelCut c A l b field owner x := by
  obtain ⟨Φ,j,_,_,matched,_⟩ := need.1.1
  have last : k.getLast? = some (.label j) := Key.Matches.last_label matched
  obtain ⟨b,keep⟩ := need.2 j last _ (Set.mem_insert_of_mem _ active)
  refine ⟨b,(j,k.tail.isEmpty),?_,keep⟩
  intro i eq
  cases k with
  | nil => cases last
  | cons a rest =>
    cases rest with
    | nil => simp at last eq; simp [last,eq]
    | cons => simp at eq

theorem GuardedDemand.tree_exact {plan : Bool → Option (List Nat)}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩) (force : ForcesGuard D l x)
    (arms : ∀ b, GuardedArm c D l b x (plan b)) (active : guardPlace c l ∈ guards) :
    GuardedDemand c.empty A ⟨c.rootInstance.frame owner,x⟩ guards k ↔
      SemanticNeeded c.empty A ⟨c.rootInstance.frame owner,x⟩ k := by
  refine ⟨fun need => ?_,cover setup⟩
  obtain ⟨b,field,unique,keep⟩ := need.survives active
  have guard : RootGuard c.empty D l m := ⟨root.definition,root.member,root.input,root.boolean⟩
  apply (arms b).relevant setup root target force
  have arm := arms b
  generalize plan b = keys at arm ⊢
  cases arm with
  | failure blocked => exact (keep (.blocked (blocked.wide guard))).elim
  | @success a xs v _ tree =>
    refine ⟨xs,rfl,?_⟩
    by_contra absent
    exact keep (tree.label_cut guard fun i hi eq =>
      absent ⟨i,List.mem_cons_of_mem _ hi,unique i eq⟩)

open ScalarRoutes

variable {ranges : Bool → Set Value} {routes : Bool → Paths}

theorem GuardedDemand.read (root : RootGuard w D l m)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (active : guardPlace w l ∈ guards)
    (need : GuardedDemand w A ⟨w.rootInstance.frame owner,x⟩ guards k) :
    ∃ d xs, xs ∈ routes d ∧ Reads xs k := by
  obtain ⟨b,field,unique,keep⟩ := need.survives active
  refine ⟨b,?_⟩
  by_contra absent
  exact keep ((regions b).label_cut root fun xs mem i hi eq =>
    absent ⟨xs,mem,i,hi,unique i eq⟩)

/-- Includes independent scalar forks, strict operands, names, repeated
conditions and probes of strict inspection trees. -/
theorem GuardedDemand.scalar_exact (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (active : guardPlace c l ∈ guards) :
    GuardedDemand c.empty A ⟨c.rootInstance.frame owner,x⟩ guards k ↔
      SemanticNeeded c.empty A ⟨c.rootInstance.frame owner,x⟩ k := by
  refine ⟨fun need => ?_,cover setup⟩
  have guard : RootGuard c.empty D l m := ⟨root.definition,root.member,root.input,root.boolean⟩
  exact (exact_inputs setup root target regions active k).2.2.2.2.1.mpr
    (read guard regions active need)

end Lemma.Ir
