module
public import Proofs.Veto.RecoveryTrace
public import Proofs.Query.InspectionExact
public import Proofs.Query.StableWidening

/-! A stated primary failure and a numeric alternative. The alternative
is indispensable globally, but only missing inputs can be relevant to
a particular request. A successful request witnesses non-vacuity. -/

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {D : Definition} {price replacement : MemberDecl}
  {p l goal out : Nat} {ty : Ty} {es : List Entry} {e : Entry}

/-- A stated failure with no arguments always selects the alternative.
The answer stores the complete primary outcome below its inspection. -/
theorem IsAnswer.stated_replacement (answer : IsAnswer c es)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (entry : e ∈ es)
    (place : e.place = ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩) :
    Memo.ofEntries es ⟨c.rootInstance.frame out,.name p⟩ =
      some (c.raise (c.rootInstance.frame p) (.stated goal [])) ∧
    Memo.ofEntries es ⟨c.rootInstance.frame out,.name l⟩ = some e.outcome := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp entry
  obtain ⟨_,_,_,a,_,_,found,_,loc,_⟩ := answer.recovery get place
  have mem := List.mem_of_getElem? found
  have read := Memo.ofEntries_of_mem answer.1 mem
  rw [loc] at read
  have rule : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame p,price.expr⟩ []
      (c.raise (c.rootInstance.frame p) (.stated goal [])) := by
    rw [stop]
    exact .violate .nil rfl
  have primary := read_root_rule answer definition named rule read
  obtain ⟨_,_,b,hit,atName,value⟩ := answer.recovery_chosen entry place mem loc
    (by rw [primary]; rfl)
  have alternative := Memo.ofEntries_of_mem answer.1 hit
  rw [atName,value] at alternative
  exact ⟨read.trans (congrArg some primary),alternative⟩

/-- A concrete completion remains a witness for an arbitrary surrounding
request. The caller chooses which other keys, if any, were supplied. -/
theorem secondary_price_success (valid : Setup t A)
    (prog : t.prog = c.prog) (prec : t.δ = c.δ) (ann : t.ann = c.ann)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (member : D.member l = some replacement) (input : replacement.expr = .given l none)
    (number : replacement.ty = .elem .number)
    (target : c.RootPlace ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩)
    (supplied : t.req [.label l] = some (.num 1)) :
    SuccessfulInput c A ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩ t := by
  obtain ⟨entries,law⟩ := valid.structural.total
  have same : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [prog]
  rw [same]
  rw [same] at target
  have here : t.RootPlace ⟨t.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [prog]; exact definition
  have read := (law.1.stated_replacement defn named stop he loc).2
  refine ⟨valid,prog,prec,ann,entries,law,e,he,loc,.num 1,?_⟩
  apply read_root_rule law.1 defn member (rs := []) _ read
  rw [input]
  exact .givenSupplied rfl defn member supplied (by rw [number]; exact .num Hnf.fits_one)

/-- For a permanently failed primary and an open numeric alternative,
the immediate-read and conditional analyses agree exactly with relevance
and necessity. The witness for necessity supplies just the alternative. -/
theorem secondary_price_exact (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (member : D.member l = some replacement) (input : replacement.expr = .given l none)
    (number : replacement.ty = .elem .number)
    (target : c.RootPlace ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩)
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,
      .choose (.name p) [(.isVeto (.name p),.name l)] ty⟩
    let missing := k = [.label l] ∧ c.req k = none
    (WideDemand c A π k ↔ missing) ∧
    (SelectedDemand c A π k ↔ missing) ∧
    (PathDemand c A π guards k ↔ missing) ∧
    (SemanticOpen c A π k ↔ missing) ∧
    (RequiredByForm c A π k ↔ k = [.label l]) ∧
    (RefinedRequired c A π guards k ↔ k = [.label l]) ∧
    (SemanticRequired c A π k ↔ k = [.label l]) := by
  intro π missing
  have scalar : replacement.ty.Suppliable := by rw [number]; trivial
  have alternative : InspectionTree D (.name l) [l] :=
    .reference member (by rw [input]; exact .input member input (.inr number))
  have primary : InspectionTree D (.name p) [] := by
    refine .reference named ?_
    rw [stop]
    exact .stated (parts := fun _ => []) (by simp)
  have unique : ∀ {ρ j}, MayRead' (c.widening A) π ρ → SourceDemand c A ρ j →
      j = [.label l] := by
    intro ρ j read src
    rcases singleton_choice_read read with rfl | rfl | rfl
    · obtain ⟨_,bad,_⟩ := (InspectionTree.probe primary).source definition src
      cases bad
    · simpa only [List.mem_singleton,exists_eq_left] using alternative.source definition src
    · obtain ⟨_,bad,_⟩ := primary.source definition src
      cases bad
  have wide : WideDemand c A π k → missing := by
    rintro ⟨⟨_,_,_,_,_,absent,_⟩,_,reads⟩
    obtain ⟨_,read,_,src⟩ := reads ⟨_,_,_,_,_,rfl⟩
    exact ⟨unique read src,absent⟩
  have selected : SelectedDemand c A π k → missing := by
    intro need
    obtain ⟨_,_,_,read,_,src⟩ := SelectedDemand.choice_seeds.mp need
    obtain ⟨_,_,_,_,_,absent,_⟩ := need.1.1
    exact ⟨unique read src,absent⟩
  have path : PathDemand c A π guards k → missing := by
    rintro ⟨_,_,_,_,matchKey,absent,_,active⟩
    refine ⟨?_,absent⟩
    rcases active.1.2.2 _ _ _ _ _ rfl with ⟨j,_,src⟩ | ⟨⟨j,hit,src⟩,_⟩ | ⟨⟨j,_,src⟩,_⟩
    · obtain ⟨_,bad,_⟩ := (InspectionTree.probe primary).source definition src
      cases bad
    · have eq : j = [.label l] := by
        simpa only [List.mem_singleton,exists_eq_left] using alternative.source definition src
      exact (eq ▸ hit : Key.Matches _ [.label l]).same_label matchKey
    · obtain ⟨_,bad,_⟩ := primary.source definition src
      cases bad
  have req : RequiredByForm c A π [.label l] := by
    refine .choose (.ways (.name definition member ?_) (.default (.never ?_)))
    · rw [input]
      exact .given rfl (by change Segment.position 0 ∉ ([] : Key); simp)
    · exact stated_not_viable definition named stop
  have lower : missing → SemanticOpen c A π k := by
    rintro ⟨rfl,absent⟩
    obtain ⟨w,valid,ext,supplied,_⟩ := supply_root setup definition member input scalar absent (.num 1)
    have success := secondary_price_success valid ext.1 ext.2.1 ext.2.2.1 definition
      named stop member input number target supplied
    obtain ⟨entries,law⟩ := setup.structural.total
    obtain ⟨e,he,loc⟩ := law.2.1 π (.root target)
    have read := (law.1.stated_replacement definition named stop he loc).2
    have rule : Step c (Memo.ofEntries entries) ⟨c.rootInstance.frame l,replacement.expr⟩ []
        (c.raise (c.rootInstance.frame l) .present) := by
      rw [input]
      exact .givenPresent rfl absent
    have value := read_root_rule law.1 definition member rule read
    let s : Source := ⟨c.subject (c.rootInstance.frame l),.present⟩
    have source : s ∈ e.outcome.sources := by rw [value]; exact List.mem_cons_self
    obtain ⟨i,a,get,place,outcome⟩ := QueryDepthW.Rank.RKA.entry_of_memo read
    obtain ⟨j,key,demand⟩ := source_coverage c c A entries setup setup law
      (QueryTheorems.extends_refl c) a (List.mem_of_getElem? get) s
      (by rw [outcome]; exact source) rfl
    rw [place] at demand
    have same : j = [.label l] := by
      simpa only [List.mem_singleton,exists_eq_left] using alternative.source definition demand
    rw [same] at key
    change SuccessfulInput c A π w at success
    rw [← loc] at req success ⊢
    exact req.required.needed setup law he absent source rfl key ext success
  have upper : SemanticRequired c A π k → k = [.label l] := by
    obtain ⟨w,valid,ext,supplied,sole⟩ := single_root_request
      (EmptyQuery.setup setup.planned setup.ann) definition member input scalar (.num 1)
    have success := secondary_price_success valid ext.1 ext.2.1 ext.2.2.1 definition
      named stop member input number target supplied
    exact fun h => sole k (h w success)
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  have mandatory : k = [.label l] → RequiredByForm c A π k := fun eq => eq.symm ▸ req
  exact ⟨⟨wide,fun h => (lower h).wide setup⟩,
    ⟨selected,fun h => (lower h).selected setup⟩,
    ⟨path,fun h => PathDemand.cover setup (lower h)⟩,
    ⟨fun h => wide (h.wide setup),lower⟩,
    ⟨fun h => upper h.required,mandatory⟩,
    ⟨upper ∘ bounds.2.2.2,bounds.2.2.1 ∘ mandatory⟩,
    ⟨upper,fun h => (mandatory h).required⟩⟩

/-- The base analysis never demands the value of the inspected operand.
In particular its ordinary mandatory set cannot express the keys needed
to turn a mixed violation into a settled failure. -/
theorem inspection_base_analysis (w : Ctx) (receivers : Place → Instance → Prop)
    (Φ : Frame) (x : Expr) :
    CanValueFor w receivers ⟨Φ,.isVeto x⟩ ∧
    ∀ k, ¬ RequiredByFormFor w receivers ⟨Φ,.isVeto x⟩ k := by
  have can : CanValueFor w receivers ⟨Φ,.isVeto x⟩ :=
    .strict trivial (by simp [Expr.strictParts,Expr.bodyOp?])
  refine ⟨can,?_⟩
  intro k required
  cases required with
  | strict part _ => simp [Expr.strictParts,Expr.bodyOp?] at part
  | never impossible => exact impossible can

/-- On scalar inspection trees, all source keys can actually enable the
probe, including those which cannot help its operand produce a value. -/
theorem InspectionTree.exact_wide {expr : Expr} {uses : List Nat}
    (tree : InspectionTree D expr uses) (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.isVeto expr⟩
    let used := ∃ i ∈ uses, k = [.label i]
    (SourceDemand c A π k ↔ used ∧ c.req k = none) ∧
    (WideDemand c A π k ↔ used ∧ c.req k = none) ∧
    (SelectedDemand c A π k ↔ used ∧ c.req k = none) ∧
    (RefinedOpen c A π guards k ↔ used ∧ c.req k = none) ∧
    (RefinedRequired c A π guards k ↔ used) ∧
    (SemanticRequired c A π k ↔ used) := by
  intro π used
  obtain ⟨_,needed,refined,mandatory⟩ := tree.exact_inputs setup definition target guards k
  have upper : SourceDemand c A π k → used ∧ c.req k = none := by
    intro src
    refine ⟨(InspectionTree.probe tree).source definition src,?_⟩
    obtain ⟨_,_,_,_,_,absent,_⟩ := src
    exact absent
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  exact ⟨⟨upper,fun h => (needed.mpr h).wide setup |>.1⟩,
    ⟨fun h => upper h.1,fun h => (needed.mpr h).wide setup⟩,
    ⟨fun h => upper h.1.1,fun h => (needed.mpr h).selected setup⟩,
    ⟨upper ∘ bounds.2.1,bounds.1 ∘ needed.mpr⟩,refined,mandatory⟩

/-- The distinction is observable on a named discontinued price and total.
The quantity enables only the inspection. In contrast with the base
mandatory set, refinement records that every successful probe requires it. -/
theorem discontinued_quantity_demand {total : Nat} {quantity product : MemberDecl}
    (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some quantity) (input : quantity.expr = .given l none)
    (number : quantity.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (sum : D.member total = some product)
    (mul : product.expr = .prim .mul [.name l,.name p])
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto (.name total)⟩)
    (guards : Set Place) :
    let Φ := c.rootInstance.frame out
    let π : Place := ⟨Φ,.isVeto (.name total)⟩
    (∀ k, ¬ WideDemand c A ⟨Φ,.name p⟩ k) ∧
    (∀ k, ¬ WideDemand c A ⟨Φ,.name total⟩ k) ∧
    (WideDemand c A π [.label l] ↔ c.req [.label l] = none) ∧
    (SelectedDemand c A π [.label l] ↔ c.req [.label l] = none) ∧
    ¬ RequiredByForm c A π [.label l] ∧ RefinedRequired c A π guards [.label l] ∧
    SemanticRequired c A π [.label l] := by
  intro Φ π
  obtain ⟨_,_,_,needed,refined,mandatory⟩ := discontinued_named_exact setup
    definition member input number named stop sum mul target guards [.label l]
  have absent : SourceDemand c A π [.label l] → c.req [.label l] = none := by
    rintro ⟨_,_,_,_,_,missing,_⟩
    exact missing
  refine ⟨?_,?_,⟨fun h => absent h.1,fun h => (needed.mpr ⟨rfl,h⟩).wide setup⟩,
    ⟨fun h => absent h.1.1,fun h => (needed.mpr ⟨rfl,h⟩).selected setup⟩,
    (inspection_base_analysis _ _ _ _).2 _,refined.mpr rfl,mandatory.mpr rfl⟩
  · intro k need
    exact stated_not_viable (c := c) (Φ := Φ) definition named stop need.2.1
  · intro k need
    have can := need.2.1.named_member definition sum
    rw [mul] at can
    exact stated_not_viable (c := c) (Φ := c.rootInstance.frame total)
      definition named stop (can.prim_arg (p := .name p) (by simp))

end Lemma.Ir
