module
public import Proofs.Query.GuardedLaws
public import Proofs.Veto.RecoveryExact
public import Proofs.Query.ConditionRequired
public import Specification.Ir.Answering

/-! Inspect the actual keys spelled by the two public calls. All results
are consequences of the answering contract on a returned total. -/

@[expose] public section

namespace Lemma.Ir

variable {F : Functions} {W : Works} {c : Ctx} {A : Annotations} {entries : List Entry}
  {D : Definition} {out p l goal : Nat} {ty : Ty} {g : KeyGraph × KeyGraph} {mk : RequiredKeys}

private theorem root_entry (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    {π : Place} (root : c.RootPlace π) : HasEntry entries π := by
  obtain ⟨_,_,contract⟩ := (answers.2.2.2.2.1 c A precision fits setup).2.2.1
  exact (contract.sound entries total).2.1 π (.root root)

/-- On every scalar probe in the proved fragment, query returns exactly
the unsupplied leaves and `required` returns exactly the mandatory leaves,
including those already supplied. -/
theorem Answering.inspection_dependencies {expr : Expr} {uses : List Nat}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (tree : InspectionTree D expr uses)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (query : F.query c A ⟨c.rootInstance.frame out,.isVeto expr⟩ = .returned g)
    (req : F.required c A ⟨c.rootInstance.frame out,.isVeto expr⟩ = .returned mk) :
    let π : Place := ⟨c.rootInstance.frame out,.isVeto expr⟩
    (∃ ks, mk = .keys ks ∧ ∀ k, k ∈ ks ↔ ∃ i ∈ uses, k = [.label i]) ∧
    (∀ k, g.1.Spells k ↔ (∃ i ∈ uses, k = [.label i]) ∧ c.req k = none) ∧
    (∀ k, g.2.Spells k ↔ Known c A π k) ∧
    (∀ k, SemanticRequired c A π k ↔ ∃ i ∈ uses, k = [.label i]) := by
  intro π
  obtain ⟨_,need,required⟩ := answers.2.2.2.2.2 c A entries π precision fits setup total
    (root_entry answers precision fits setup total root)
  obtain ⟨paths,known⟩ := need.sound g query
  have shape := tree.exact_wide setup definition root ∅
  refine ⟨?_,fun k => (paths k).symm.trans (GuardedDemand.preserves setup (shape k).2.1 (tree.exact_inputs setup definition root ∅ k).2.1),fun k => (known k).symm,
    fun k => (shape k).2.2.2.2.2⟩
  have result := required.sound mk req
  have reported : ∀ k, Required c A π k ↔ ∃ i ∈ uses, k = [.label i] := fun k =>
    (InspectionScan.refined_iff (c := c) (A := A) (guards := Set.univ)).trans
      ((InspectionScan.refined_iff (c := c) (A := A) (guards := ∅)).symm.trans (shape k).2.2.2.2.1)
  cases mk with
  | all => cases (reported []).mp (result []) with
    | intro i used => cases used.2
  | keys ks => exact ⟨ks,rfl,fun k => (result.2 k).symm.trans (reported k)⟩

/-- The keys spelled by the public calls agree with independent evaluation
witnesses on every accepted partial request in the inspection fragment.
No additional guard choice improves either result on this fragment. -/
theorem Answering.inspection_complete {expr : Expr} {uses : List Nat}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (tree : InspectionTree D expr uses)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (query : F.query c A ⟨c.rootInstance.frame out,.isVeto expr⟩ = .returned g)
    (req : F.required c A ⟨c.rootInstance.frame out,.isVeto expr⟩ = .returned mk)
    (guards : Set Place) :
    let π : Place := ⟨c.rootInstance.frame out,.isVeto expr⟩
    ∃ ks, mk = .keys ks ∧ ∀ k,
      (g.1.Spells k ↔ SemanticOpen c A π k) ∧
      (k ∈ ks ↔ SemanticRequired c A π k) ∧
      (g.1.Spells k ↔ RefinedOpen c A π guards k) ∧
      (k ∈ ks ↔ RefinedRequired c A π guards k) := by
  obtain ⟨⟨ks,returned,required⟩,missing,_,necessary⟩ :=
    answers.inspection_dependencies precision fits setup total definition tree root query req
  refine ⟨ks,returned,fun k => ?_⟩
  have semantic := tree.exact_inputs setup definition root guards k
  have wide := tree.exact_wide setup definition root guards k
  exact ⟨(missing k).trans semantic.2.1.symm,
    (required k).trans (necessary k).symm,
    (missing k).trans wide.2.2.2.1.symm,
    (required k).trans semantic.2.2.1.symm⟩

/-- At a negated probe the public graph and key list are exact even
when the positive inspection is only an internal subexpression. -/
theorem Answering.negative_inspection_complete {expr : Expr} {uses : List Nat}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (tree : InspectionTree D expr uses)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩)
    (query : F.query c A ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩ = .returned g)
    (req : F.required c A ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩ = .returned mk)
    (guards : Set Place) :
    let π : Place := ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩
    ∃ ks, mk = .keys ks ∧ ∀ k,
      (g.1.Spells k ↔ SemanticOpen c A π k) ∧
      (k ∈ ks ↔ SemanticRequired c A π k) ∧
      (g.1.Spells k ↔ k ∈ ks ∧ c.req k = none) ∧
      (k ∈ ks ↔ ∃ i ∈ uses, k = [.label i]) ∧
      (g.1.Spells k ↔ RefinedOpen c A π guards k) ∧
      (k ∈ ks ↔ RefinedRequired c A π guards k) := by
  intro π
  obtain ⟨_,need,required⟩ := answers.2.2.2.2.2 c A entries π precision fits setup total
    (root_entry answers precision fits setup total root)
  have shape := tree.negative_inputs setup definition root
  have reported : ∀ k, Required c A π k ↔ ∃ i ∈ uses, k = [.label i] := by
    intro k
    refine ⟨fun h => (shape k).2.mp (h.required setup),?_⟩
    rintro ⟨j,hj,rfl⟩
    exact ReportedRequired.refined (π := π) (tree.negative.required definition hj)
  have result := required.sound mk req
  cases mk with
  | all => cases (reported []).mp (result []) with
    | intro i used => cases used.2
  | keys ks =>
    refine ⟨ks,rfl,fun k => ?_⟩
    have keys := (result.2 k).symm.trans (reported k)
    have paths := (need.sound g query).1 k
    have exactness : g.1.Spells k ↔ SemanticOpen c A π k := by
      refine paths.symm.trans ⟨fun h => (shape k).1.mpr ?_, fun h => GuardedDemand.cover setup h⟩
      refine ⟨tree.negative.source definition h.source,?_⟩
      obtain ⟨_,_,_,_,_,absent,_⟩ := h.source
      exact absent
    have bounds := conditional_bounds (π := π) (k := k) setup guards
    refine ⟨exactness,keys.trans (shape k).2.symm,
      exactness.trans ((shape k).1.trans (and_congr_left' keys.symm)),keys,
      ⟨bounds.1 ∘ exactness.mp,?_⟩,⟨fun h => by
        obtain ⟨i,hi,rfl⟩ := keys.mp h
        exact ReportedRequired.refined (π := π) (tree.negative.required definition hi),
        keys.mpr ∘ (shape k).2.mp ∘ bounds.2.2.2⟩⟩
    intro refined
    have src := bounds.2.1 refined
    refine exactness.mpr ((shape k).1.mpr ⟨tree.negative.source definition src,?_⟩)
    obtain ⟨_,_,_,_,_,absent,_⟩ := src
    exact absent

/-- The selected alternative is the whole public mandatory set, even
after supply. The missing graph contains it precisely before supply. -/
theorem Answering.secondary_price_dependencies {price replacement : MemberDecl}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (member : D.member l = some replacement) (input : replacement.expr = .given l none)
    (number : replacement.ty = .elem .number)
    {π : Place} (root : c.RootPlace π)
    (place : π = ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩)
    (query : F.query c A π = .returned g) (req : F.required c A π = .returned mk) :
    (∀ k, g.1.Spells k ↔ k = [.label l] ∧ c.req k = none) ∧
    (∀ k, g.2.Spells k ↔ Known c A π k) ∧
    ∃ keys, mk = .keys keys ∧ (∀ k, k ∈ keys ↔ k = [.label l]) ∧
      ∀ k, k ∈ keys ↔ SemanticRequired c A π k := by
  obtain ⟨_,need,required⟩ := answers.2.2.2.2.2 c A entries π precision fits setup total
    (root_entry answers precision fits setup total root)
  obtain ⟨paths,known⟩ := need.sound g query
  have result := required.sound mk req
  subst π
  have shape := secondary_price_exact setup definition named stop member input number root Set.univ
  refine ⟨fun k => (paths k).symm.trans (GuardedDemand.preserves setup (shape k).1 (shape k).2.2.2.1),fun k => (known k).symm,?_⟩
  cases mk with
  | all => cases (shape []).2.2.2.2.2.1.mp (result [])
  | keys ks =>
    have exactKeys := fun k => (result.2 k).symm.trans (shape k).2.2.2.2.2.1
    exact ⟨ks,rfl,exactKeys,fun k => (exactKeys k).trans (shape k).2.2.2.2.2.2.symm⟩

/-- If no receiver selection can give the root a value, its query is
empty and the public mandatory result is the vacuous universal case. -/
theorem Answering.blocked_dependencies {π : Place}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (root : c.RootPlace π) (blocked : ∀ R, ¬ CanValueFor c R π)
    (query : F.query c A π = .returned g) (req : F.required c A π = .returned mk) :
    (∀ k, ¬ g.1.Spells k) ∧ mk = .all := by
  obtain ⟨_,need,required⟩ := answers.2.2.2.2.2 c A entries π precision fits setup total
    (root_entry answers precision fits setup total root)
  have paths := (need.sound g query).1
  refine ⟨fun k hit => blocked _ ((paths k).mpr hit).1.2.1,?_⟩
  have result := required.sound mk req
  cases mk with
  | all => rfl
  | keys ks =>
    let inhabited : Nonempty Segment := ⟨.position 0⟩
    obtain ⟨k,missing⟩ := (List.finite_toSet ks).exists_notMem
    exact (missing ((result.2 k).mp ((Required.bounds setup).1 (.never (blocked _))))).elim

/-- The three public queries for a discontinued product on any accepted
partial request. The product and price cannot succeed. Their probe can
succeed and requires exactly the quantity on every request. -/
theorem Answering.discontinued_product {quantity price product : MemberDecl}
    {sum : Nat} {pg tg : KeyGraph × KeyGraph} {pm tm : RequiredKeys}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned entries)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some quantity) (input : quantity.expr = .given l none)
    (number : quantity.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (rule : D.member sum = some product)
    (mul : product.expr = .prim .mul [.name l,.name p])
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto (.name sum)⟩)
    (priceQuery : F.query c A ⟨c.rootInstance.frame p,price.expr⟩ = .returned pg)
    (priceRequired : F.required c A ⟨c.rootInstance.frame p,price.expr⟩ = .returned pm)
    (totalQuery : F.query c A ⟨c.rootInstance.frame sum,product.expr⟩ = .returned tg)
    (totalRequired : F.required c A ⟨c.rootInstance.frame sum,product.expr⟩ = .returned tm)
    (query : F.query c A ⟨c.rootInstance.frame out,.isVeto (.name sum)⟩ = .returned g)
    (req : F.required c A ⟨c.rootInstance.frame out,.isVeto (.name sum)⟩ = .returned mk) :
    (∀ k, ¬ pg.1.Spells k) ∧ pm = .all ∧
    (∀ k, ¬ tg.1.Spells k) ∧ tm = .all ∧
    (∀ k, g.1.Spells k ↔ k = [.label l] ∧ c.req k = none) ∧
    (∃ ks, mk = .keys ks ∧ ∀ k, k ∈ ks ↔ k = [.label l]) ∧
    ∀ k, SemanticRequired c A ⟨c.rootInstance.frame out,.isVeto (.name sum)⟩ k ↔ k = [.label l] := by
  have rootPrice : c.RootPlace ⟨c.rootInstance.frame p,price.expr⟩ :=
    ⟨D,price,definition,(member_mem_label named).1,by rw [(member_mem_label named).2]⟩
  have rootTotal : c.RootPlace ⟨c.rootInstance.frame sum,product.expr⟩ :=
    ⟨D,product,definition,(member_mem_label rule).1,by rw [(member_mem_label rule).2]⟩
  obtain ⟨noPrice,allPrice⟩ := answers.blocked_dependencies precision fits setup total rootPrice
    (by
      rw [stop]
      intro R possible
      cases possible with
      | strict form => cases form) priceQuery priceRequired
  obtain ⟨noTotal,allTotal⟩ := answers.blocked_dependencies precision fits setup total rootTotal
    (by
      rw [mul]
      intro R possible
      exact stated_not_viable (c := c) (Φ := c.rootInstance.frame sum) definition named stop
        (possible.prim_arg (p := .name p) (by simp))) totalQuery totalRequired
  have different : p ≠ l := by
    rintro rfl
    cases named.symm.trans member
    cases input.symm.trans stop
  have tree : InspectionTree D (.name sum) [l] := by
    refine .reference rule ?_
    rw [mul]
    classical
    let leaves := fun x : Expr => if x = .name l then [l] else []
    have labels : [Expr.name l,.name p].flatMap leaves = [l] := by simp [leaves,different]
    rw [← labels]
    apply InspectionTree.primitive
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · simp [leaves]
      exact .reference member (by rw [input]; exact .input member input (.inr number))
    · simp [leaves,different]
      refine .reference named ?_
      rw [stop]
      exact .stated (parts := fun _ => []) (by simp)
  obtain ⟨reported,paths,_,mandatory⟩ := answers.inspection_dependencies precision fits setup total
    definition tree target query req
  exact ⟨noPrice,allPrice,noTotal,allTotal,by simpa using paths,by simpa using reported,by simpa using mandatory⟩

end Lemma.Ir
