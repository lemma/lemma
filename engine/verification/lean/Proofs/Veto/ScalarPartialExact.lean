module
public import Proofs.Veto.ScalarRemaining
public import Proofs.Query.ConditionContext

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c : Ctx} {D : Definition} {owner l : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {k p : Key} {r : Set Key} {guards : Set Place}
  {ranges : Bool → Set Value} {routes : Bool → Paths}

/-- A missing label survives both bounds if it occurs on some successful
path at empty input and remains in the syntax after fixing known guards. -/
def Candidate (c : Ctx) (routes : Bool → Paths) (r : Set Key) (k : Key) : Prop :=
  c.req k = none ∧ k ∈ r ∧ ∃ d xs, xs ∈ routes d ∧ Reads xs k

/-- Only one compatible path is needed per surviving missing label.
The witnesses for different labels can use different assignments. -/
def Covered (c : Ctx) (D : Definition) (x : Expr) (routes : Bool → Paths) (r : Set Key) : Prop :=
  ∀ k, Candidate c routes r k → Supported c D x k

/-- Reachability can be transported from empty input when every supply
respects no-fallback extension. Otherwise syntax can establish the same
bound directly, even with independent overrides elsewhere in the request. -/
def Bounded (c : Ctx) (routes : Bool → Paths) (r : Set Key) : Prop :=
  Extends c.empty c ∨ ∀ k ∈ r, ∃ d xs, xs ∈ routes d ∧ Reads xs k

theorem candidate_of_selected (empty : Setup c.empty A) (setup : Setup c A)
    (bound : Bounded c routes r) (root : RootGuard c D l m)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (active : guardPlace c l ∈ guards)
    (source : SourceDemand c A ⟨c.rootInstance.frame owner,x⟩ k)
    (matched : Key.Matches p k)
    (selected : PathActive c A ⟨c.rootInstance.frame owner,x⟩ guards p) :
    Candidate c routes r k := by
  have retained := residual.bound setup root.definition source
  rcases bound with ext | all
  case inr =>
    obtain ⟨_,_,_,_,_,missing,_⟩ := source
    exact ⟨missing,retained,all k retained⟩
  obtain ⟨d,pass⟩ := selected.2 _ (Set.mem_insert_of_mem _ active)
  have move : ∀ ρ, PathSource c A p ρ → PathSource c.empty A p ρ := by
    rintro ρ ⟨j,hit,need⟩
    exact ⟨j,hit,QueryTheorems.demand_shrinks empty setup ext ρ j need⟩
  refine ⟨?_,residual.bound setup root.definition source,d,(regions d).retained (A := A) (owner := owner) root matched ?_⟩
  · obtain ⟨_,_,_,_,_,missing,_⟩ := source
    exact missing
  · exact fun excluded => pass (excluded.pull rfl rfl move)

/-- A partial request fixes the choices used for relevance, while the
definition of mandatory quantifies over all admissible requests. -/
theorem partial_inputs (empty : Setup c.empty A) (setup : Setup c A)
    (bound : Bounded c routes r) (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (cover : Covered c D x routes r)
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    (PathDemand c A π guards k ↔ SemanticOpen c A π k) ∧
    (RegionOpen c A π guards k ↔ SemanticOpen c A π k) ∧
    (RefinedOpen c A π guards k ↔ SemanticOpen c A π k) ∧
    (RefinedRequired c A π guards k ↔ SemanticRequired c A π k) ∧
    (SemanticOpen c A π k ↔ Candidate c routes r k) ∧
    (SemanticRequired c A π k ↔ ∀ d xs, xs ∈ routes d → Reads xs k) := by
  intro π
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  have retained : PathDemand c A π guards k → Candidate c routes r k := by
    rintro ⟨Φ,j,pend,free,hit,missing,sited,keep⟩
    exact candidate_of_selected empty setup bound root regions residual active
      ⟨Φ,j,pend,free,hit,missing,sited⟩ hit keep
  have relevant : Candidate c routes r k → SemanticOpen c A π k :=
    fun h => (cover k h).relevant setup root.definition target h.1
  have needed := relevant ∘ retained
  have all : SemanticRequired c A π k ↔ ∀ d xs, xs ∈ routes d → Reads xs k :=
    (exact_inputs empty root target regions active k).2.2.2.2.2
  have mandatory : SemanticRequired c A π k → RefinedRequired c A π guards k := by
    intro required
    have split : ∀ d, SplitRequired c A (guardPlace c l) (.decision d) π k :=
      fun d => SplitRequired.accepting.mp ((regions d).requires root (all.mp required d))
    exact RefinedRequired.decisions.mpr (.inr ⟨_,Set.mem_insert_of_mem π active,split false,split true⟩)
  exact ⟨⟨needed,PathDemand.cover setup⟩,⟨fun h => needed h.path,RegionOpen.cover setup⟩,
    ⟨fun h => needed h.region.path,bounds.1⟩,⟨bounds.2.2.2,mandatory⟩,
    ⟨fun h => retained (PathDemand.cover setup h),relevant⟩,all⟩

end Lemma.Ir.ScalarRoutes
