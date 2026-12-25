module
public import Proofs.Query.GuardedRelevance

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {D : Definition} {l out : Nat} {m : MemberDecl}
  {expr : Expr} {plan : Bool → Option (List Nat)} {A : Annotations}
  {b : Bool} {k : Key} {guards : Set Place}

/-- Used labels on one successful decision, including the guard.
A failed decision contributes nothing to relevance. -/
def ArmReads (l : Nat) (keys : Option (List Nat)) (k : Key) : Prop :=
  ∃ uses, keys = some uses ∧ ∃ i ∈ l :: uses, k = [.label i]

/-- Every key is required on a decision with no possible success. -/
def ArmRequires (l : Nat) (keys : Option (List Nat)) (k : Key) : Prop :=
  ∀ uses, keys = some uses → ∃ i ∈ l :: uses, k = [.label i]

theorem GuardedArm.retained {keys : Option (List Nat)} {p : Key}
    (arm : GuardedArm c D l b expr keys) (root : RootGuard c D l m)
    (matched : Key.Matches p k)
    (keep : ¬ ExcludesSources c.empty A (guardPlace c l) (.decision b) (PathSource c.empty A p)
      ⟨c.rootInstance.frame out,expr⟩) : ArmReads l keys k := by
  cases arm with
  | failure blocked => exact (keep (.blocked (blocked.required (c := c) (A := A) (out := out) (k := []) root))).elim
  | @success assign uses v assigned tree =>
    refine ⟨uses,rfl,?_⟩
    by_contra absent
    exact keep (tree.exclude root matched fun i hi eq =>
      absent ⟨i,List.mem_cons_of_mem _ hi,eq⟩)

theorem GuardedArm.mandatory {keys : Option (List Nat)}
    (arm : GuardedArm c D l b expr keys) (root : RootGuard c D l m)
    (force : ForcesGuard D l expr) (required : ArmRequires l keys k) :
    SplitRequired c.empty A (guardPlace c l) (.decision b) ⟨c.rootInstance.frame out,expr⟩ k := by
  cases arm with
  | failure blocked => exact blocked.required root
  | success _ tree =>
    obtain ⟨i,hi,rfl⟩ := required _ rfl
    rcases List.mem_cons.mp hi with rfl | mem
    · exact .base (force.required root)
    · exact tree.required root mem

theorem GuardedArm.relevant {keys : Option (List Nat)}
    (arm : GuardedArm c D l b expr keys) (setup : Setup c.empty A)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (force : ForcesGuard D l expr) (read : ArmReads l keys k) :
    SemanticOpen c.empty A ⟨c.rootInstance.frame out,expr⟩ k := by
  obtain ⟨uses,rfl,i,hi,rfl⟩ := read
  cases arm with
  | success assigned tree => exact tree.relevance setup root assigned target force hi

theorem GuardedArm.necessary {keys : Option (List Nat)}
    (arm : GuardedArm c D l b expr keys) (setup : Setup c.empty A)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (required : SemanticRequired c.empty A ⟨c.rootInstance.frame out,expr⟩ k) :
    ArmRequires l keys k := by
  rintro uses rfl
  cases arm with
  | @success assign uses v assigned tree =>
    obtain ⟨t,approved,ext,values,keys⟩ :=
      supply_inputs setup root.definition (tree.inputs root) assign
    exact keys _ (required t (tree.success root assigned target approved ext
      (fun i hi => values i (List.mem_cons_of_mem _ hi))))

/-- With one shared condition, relevance is the union of the reads
on successful decisions and necessity is their intersection. The
condition may occur arbitrarily often in the selected expressions.
The path analysis may inspect additional guards independently. -/
theorem guarded_exact (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (force : ForcesGuard D l expr) (arms : ∀ b, GuardedArm c D l b expr (plan b))
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,expr⟩
    (PathDemand c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RegionOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedRequired c.empty A π guards k ↔ SemanticRequired c.empty A π k) ∧
    (SemanticOpen c.empty A π k ↔ ∃ b, ArmReads l (plan b) k) ∧
    (SemanticRequired c.empty A π k ↔ ∀ b, ArmRequires l (plan b) k) := by
  intro π
  have member := Set.mem_insert_of_mem π active
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  have retained : PathDemand c.empty A π guards k → ∃ b, ArmReads l (plan b) k := by
    rintro ⟨Φ,j,_,_,matched,_,_,keep⟩
    obtain ⟨b,pass⟩ := keep.2 (guardPlace c l) member
    exact ⟨b,(arms b).retained root matched pass⟩
  have relevant : (∃ b, ArmReads l (plan b) k) → SemanticOpen c.empty A π k := by
    rintro ⟨b,read⟩
    exact (arms b).relevant setup root target force read
  have needed := relevant ∘ retained
  have necessary : SemanticRequired c.empty A π k → ∀ b, ArmRequires l (plan b) k :=
    fun h b => (arms b).necessary setup root target h
  have mandatory : (∀ b, ArmRequires l (plan b) k) → RefinedRequired c.empty A π guards k := by
    intro all
    exact RefinedRequired.decisions.mpr (.inr ⟨_,member,
      (arms false).mandatory root force (all false),(arms true).mandatory root force (all true)⟩)
  exact ⟨⟨needed,PathDemand.cover setup⟩,⟨fun h => needed h.path,RegionOpen.cover setup⟩,
    ⟨fun h => needed h.region.path,bounds.1⟩,⟨bounds.2.2.2,mandatory ∘ necessary⟩,
    ⟨fun h => retained (PathDemand.cover setup h),relevant⟩,⟨necessary,bounds.2.2.2 ∘ mandatory⟩⟩

end Lemma.Ir
