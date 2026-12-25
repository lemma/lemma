module
public import Proofs.Query.PublicLaws
public import Proofs.Query.ConditionSummary
public import Proofs.Veto.LabelExactPartial

/-! Connect the independent successful-path witnesses to both public
    dependency calls. A missing input occurs on some successful route.
    A globally mandatory input occurs on every successful route. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π : Place} {pending mandatory : Key → Prop}
    {D : Definition} {m : MemberDecl} {l out : Nat} {x : Expr}

def ExactInputsAt (c : Ctx) (A : Annotations) (π : Place) (pending mandatory : Key → Prop) : Prop :=
  ∀ k, (Open c A π k ↔ pending k) ∧ (SemanticOpen c A π k ↔ pending k) ∧
    (Required c A π k ↔ mandatory k) ∧ (SemanticRequired c A π k ↔ mandatory k)

theorem Answering.exact_dependencies_at {F : Functions} {W : Works} {es : List Entry}
    {graphs : KeyGraph × KeyGraph} {keys : RequiredKeys}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (root : c.RootPlace π) (query : F.query c A π = .returned graphs)
    (req : F.required c A π = .returned keys) (shape : ExactInputsAt c A π pending mandatory) (k : Key) :
    (graphs.1.Spells k ↔ pending k) ∧ (graphs.1.Spells k ↔ SemanticOpen c A π k) ∧
    (graphs.2.Spells k ↔ Known c A π k) ∧
    (keys.test k = true ↔ mandatory k) ∧ (keys.test k = true ↔ SemanticRequired c A π k) := by
  obtain ⟨_,_,contract⟩ := (answers.2.2.2.2.1 c A precision fits setup).2.2.1
  have entry := (contract.sound es total).2.1 π (.root root)
  obtain ⟨paths,known⟩ := (answers.2.2.2.2.2 c A es π precision fits setup total entry).2.1.sound graphs query
  have test := answers.required_test precision fits setup total entry req k
  obtain ⟨selected,relevant,reported,necessary⟩ := shape k
  have pendingGraph := (paths k).symm.trans selected
  have required := test.trans reported
  exact ⟨pendingGraph,pendingGraph.trans relevant.symm,(known k).symm,required,required.trans necessary.symm⟩

theorem ExactInputsAt.guarded_tree {plan : Bool → Option (List Nat)}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame out,x⟩)
    (force : ForcesGuard D l x) (arms : ∀ b, GuardedArm c D l b x (plan b)) :
    ExactInputsAt c.empty A ⟨c.rootInstance.frame out,x⟩
      (fun k => ∃ b, ArmReads l (plan b) k) (fun k => ∀ b, ArmRequires l (plan b) k) := by
  intro k
  obtain ⟨_,_,_,req,needed,required⟩ :=
    guarded_exact setup root target force arms (Set.mem_univ _) k
  exact ⟨(GuardedDemand.tree_exact setup root target force arms (Set.mem_univ _)).trans needed,
    needed,req.trans required,required⟩

open ScalarRoutes

theorem ExactInputsAt.routes {ranges : Bool → Set Value} {routes : Bool → Paths}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame out,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d)) :
    ExactInputsAt c.empty A ⟨c.rootInstance.frame out,x⟩
      (fun k => ∃ d xs, xs ∈ routes d ∧ Reads xs k)
      (fun k => ∀ d xs, xs ∈ routes d → Reads xs k) := by
  intro k
  obtain ⟨_,_,_,req,needed,required⟩ := exact_inputs setup root target regions (Set.mem_univ _) k
  exact ⟨(GuardedDemand.scalar_exact setup root target regions (Set.mem_univ _)).trans needed,
    needed,req.trans required,required⟩

/-- Partial requests constrain relevant witnesses. The mandatory test
    still quantifies over *all* successful paths, including paths no
    longer selected by the current request. -/
theorem ExactInputsAt.partial_routes {ranges : Bool → Set Value} {routes : Bool → Paths}
    {r : Set Key} (setup : Setup c A) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame out,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (support : ScalarRoutes.Covered c D x routes r) :
    ExactInputsAt c A ⟨c.rootInstance.frame out,x⟩
      (Candidate c routes r) (fun k => ∀ d xs, xs ∈ routes d → Reads xs k) := by
  intro k
  obtain ⟨needed,reads⟩ := GuardedDemand.partial_exact (k := k) setup root target regions
    residual support (Set.mem_univ _)
  have empty := EmptyQuery.setup setup.planned setup.ann
  have required := (ExactInputsAt.routes empty root target regions k).2.2.2
  refine ⟨needed.trans reads,reads,⟨fun h => required.mp (h.required setup),?_⟩,required⟩
  intro all
  have split : ∀ d, SplitRequired c A (guardPlace c l) (.decision d)
      ⟨c.rootInstance.frame out,x⟩ k :=
    fun d => SplitRequired.accepting.mp ((regions d).requires root (all d))
  exact RefinedRequired.decisions.mpr (.inr ⟨_,Set.mem_insert_of_mem _ (Set.mem_univ _),
    split false,split true⟩)

end Lemma.Ir
