module
public import Proofs.Query.InspectionTree

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {D : Definition} {out i : Nat} {expr : Expr}
  {uses : List Nat} {A : Annotations} {k : Key}

/-- Extend an arbitrary partial request by supplying the remaining
scalar inputs of the probe. No value already supplied is changed. -/
private theorem supply_missing (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (legal : ∀ i ∈ uses, RootInput D i) :
    ∃ t, Setup t A ∧ Extends c t ∧ (∀ i ∈ uses, t.req [.label i] ≠ none) ∧
      ∀ k, t.req k ≠ none → c.req k ≠ none ∨ ∃ i ∈ uses, k = [.label i] := by
  induction uses with
  | nil => exact ⟨c,setup,QueryTheorems.extends_refl _,by simp,fun _ h => .inl h⟩
  | cons j js ih =>
    obtain ⟨w,valid,ext,values,keys⟩ := ih (fun i hi => legal i (List.mem_cons_of_mem _ hi))
    have previous : ∀ k, w.req k ≠ none → c.req k ≠ none ∨ ∃ i ∈ j :: js, k = [.label i] :=
      fun k h => (keys k h).imp_right fun old =>
        old.imp fun _ hit => ⟨List.mem_cons_of_mem _ hit.1,hit.2⟩
    by_cases missing : w.req [.label j] = none
    · obtain ⟨n,member,input,scalar⟩ := legal j List.mem_cons_self
      let value := if n.ty = .elem .boolean then ReqVal.bool true else .num 1
      obtain ⟨t,approved,later,assigned,added⟩ := supply_root valid
        (by rw [ext.1]; exact definition) member input scalar missing value
      refine ⟨t,approved,ext.trans later,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · rw [assigned]; simp
        · obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (values i mem)
          rw [later.2.2.2.1 _ _ hx]
          simp
      · intro k h
        exact (added k h).elim (previous k) (fun eq => .inr ⟨j,List.mem_cons_self,eq⟩)
    · refine ⟨w,valid,ext,?_,previous⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact missing
      · exact values i mem

private theorem InspectionTree.decided {es : List Entry} {e : Entry} {n : Nat}
    (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (valid : Setup t A) (prog : t.prog = c.prog)
    (filled : ∀ i ∈ uses, t.req [.label i] ≠ none) (law : TotalLaw t es)
    (hn : es[n]? = some e) (loc : e.place = ⟨c.rootInstance.frame out,.isVeto expr⟩) :
    ∃ b, e.outcome = .val (.bool b) := by
  obtain ⟨_,operand,_,hit,pos,_,decision⟩ := law.1.inspection hn loc
  have empty : ∀ j, ¬ SourceDemand t A operand.place j := by
    intro j h
    have missing : t.req j = none := by obtain ⟨_,_,_,_,_,absent,_⟩ := h; exact absent
    have same : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [prog]
    rw [pos,same] at h
    obtain ⟨i,hi,rfl⟩ := tree.source (by rw [prog]; exact definition) h
    exact filled i hi missing
  obtain ⟨b,decided⟩ := (inspection_decided valid law (List.mem_of_getElem? hit)).mp empty
  exact ⟨b,decision.trans decided⟩

/-- All supplied inputs suffice for the probe, independently of
whether its operand succeeds or contains only final causes. -/
theorem InspectionTree.success (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (valid : Setup t A) (prog : t.prog = c.prog) (prec : t.δ = c.δ) (ann : t.ann = c.ann)
    (filled : ∀ i ∈ uses, t.req [.label i] ≠ none) :
    SuccessfulInput c A ⟨c.rootInstance.frame out,.isVeto expr⟩ t := by
  obtain ⟨es,law⟩ := valid.structural.total
  have here : t.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨b,decision⟩ := tree.decided definition valid prog filled law hn loc
  exact ⟨valid,prog,prec,ann,es,law,e,he,loc,.bool b,decision⟩

theorem InspectionTree.negative (tree : InspectionTree D expr uses) :
    InspectionTree D (.prim .not [.isVeto expr]) uses := by
  have child : ∀ a ∈ [Expr.isVeto expr], InspectionTree D a uses := by
    intro x h
    cases List.mem_singleton.mp h
    exact .probe tree
  simpa using (InspectionTree.primitive (op := .not) (parts := fun _ => uses) child)

theorem InspectionTree.negative_success (tree : InspectionTree D expr uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩)
    (valid : Setup t A) (prog : t.prog = c.prog) (prec : t.δ = c.δ) (ann : t.ann = c.ann)
    (filled : ∀ i ∈ uses, t.req [.label i] ≠ none) :
    SuccessfulInput c A ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩ t := by
  obtain ⟨es,law⟩ := valid.structural.total
  have here : t.RootPlace ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,prog] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp he
  have step := law.1.2 n e hn
  rw [loc] at step
  generalize e.reads = rs at step
  generalize result : e.outcome = o at step
  cases step with
  | prim gets applied =>
    cases gets with
    | cons read tail =>
      cases tail
      obtain ⟨j,a,_,hit,probe,value⟩ := Memo.ofEntries_take read
      obtain ⟨b,decided⟩ := tree.decided definition valid prog filled law hit probe
      rw [← value,decided] at applied
      have eq : some (Outcome.val (.bool (!b))) = some o := applied
      exact ⟨valid,prog,prec,ann,es,law,e,he,loc,.bool (!b),result.trans (Option.some.inj eq).symm⟩

theorem InspectionRequired.mandatory {π : Place} (required : InspectionRequired c.prog π k) :
    SemanticRequired c A π k := by
  rintro w ⟨_,prog,_,_,entries,total,a,mem,place,v,value⟩ absent
  have found := Memo.ofEntries_of_mem total.1.1 mem
  rw [place] at found
  have present := required.present total prog absent _ found
  change a.outcome = .val v at value
  rw [value] at present
  simp [Outcome.HasPresent,Outcome.sources] at present

private theorem InspectionTree.relevance_of_success (tree : InspectionTree D expr uses)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (success_of : ∀ t : Ctx, Setup t A → t.prog = c.prog → t.δ = c.δ → t.ann = c.ann →
      (∀ j ∈ uses, t.req [.label j] ≠ none) → SuccessfulInput c A ⟨c.rootInstance.frame out,expr⟩ t)
    (used : i ∈ uses) (missing : c.req [.label i] = none) :
    SemanticOpen c A ⟨c.rootInstance.frame out,expr⟩ [.label i] := by
  let rest := uses.filter fun j => j != i
  obtain ⟨w,valid,ext,values,keys⟩ := supply_missing (uses := rest) setup definition
    (fun j hj => tree.inputs j (List.mem_filter.mp hj).1)
  have absent : w.req [.label i] = none := by
    by_contra present
    obtain ⟨j,hj,eq⟩ := (keys _ present).resolve_left (not_not.mpr missing)
    cases eq
    simpa using (List.mem_filter.mp hj).2
  obtain ⟨t,approved,later,filled,_⟩ := supply_missing valid
    (by rw [ext.1]; exact definition) tree.inputs
  have ct := ext.trans later
  have success := success_of t approved ct.1 ct.2.1 ct.2.2.1 filled
  obtain ⟨es,law⟩ := valid.structural.total
  have here : w.RootPlace ⟨c.rootInstance.frame out,expr⟩ := by
    simpa only [Ctx.RootPlace,Ctx.rootInstance,ext.1] using target
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root here)
  have read := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at read
  have req := tree.required (out := out) definition used
  obtain ⟨s,source,present⟩ := req.present law ext.1 absent _ read
  obtain ⟨k,key,demand⟩ := source_coverage w w A es valid valid law
    (QueryTheorems.extends_refl _) e he s source present
  have unfilled : w.req k = none := by obtain ⟨_,_,_,_,_,no,_⟩ := demand; exact no
  have same : c.rootInstance = w.rootInstance := by unfold Ctx.rootInstance; rw [ext.1]
  rw [loc,same] at demand
  obtain ⟨j,hj,rfl⟩ := tree.source (by rw [ext.1]; exact definition) demand
  have eq : j = i := by
    by_contra ne
    exact values j (List.mem_filter.mpr ⟨hj,by simp [ne]⟩) unfilled
  subst j
  refine ⟨w,es,ext,valid,law,absent,⟨e,he,loc,s,source,present,key⟩,t,later,
    ⟨approved,later.1,later.2.1,later.2.2.1,success.2.2.2.2⟩,?_⟩
  intro u wu ut ok
  have cu := ext.trans wu
  exact req.mandatory (A := A) u ⟨ok.1,cu.1,cu.2.1,cu.2.2.1,ok.2.2.2.2⟩

theorem InspectionTree.relevance (tree : InspectionTree D expr uses)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (used : i ∈ uses) (missing : c.req [.label i] = none) :
    SemanticOpen c A ⟨c.rootInstance.frame out,.isVeto expr⟩ [.label i] := by
  exact tree.probe.relevance_of_success setup definition target
    (fun _ => tree.success definition target) used missing

/-- A negated probe has its own root. Neither its positive child nor
the inspected operand needs to be a separately exported rule. -/
theorem InspectionTree.negative_inputs (tree : InspectionTree D expr uses)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.prim .not [.isVeto expr]⟩
    let used := ∃ i ∈ uses, k = [.label i]
    (SemanticOpen c A π k ↔ used ∧ c.req k = none) ∧
    (SemanticRequired c A π k ↔ used) := by
  intro π used
  constructor
  · constructor
    · intro needed
      have src := (PathDemand.cover (guards := ∅) setup needed).source
      have inputs := tree.negative.source definition src
      obtain ⟨_,_,_,_,_,absent,_⟩ := src
      exact ⟨inputs,absent⟩
    · rintro ⟨⟨j,hj,rfl⟩,absent⟩
      exact tree.negative.relevance_of_success setup definition target
        (fun _ => tree.negative_success definition target) hj absent
  · constructor
    · intro required
      obtain ⟨t,approved,ext,filled,keys⟩ := supply_missing (EmptyQuery.setup setup.planned setup.ann)
        definition tree.inputs
      have success := tree.negative_success definition target approved ext.1 ext.2.1 ext.2.2.1 filled
      exact (keys k (required t success)).resolve_left (fun h => h rfl)
    · rintro ⟨j,hj,rfl⟩
      exact (tree.negative.required definition hj).mandatory

/-- Exact probe queries at every accepted partial request. Relevance
tracks exactly the unsupplied scalar leaves. Global necessity includes
all leaves, regardless of the current request or the operand's viability. -/
theorem InspectionTree.exact_inputs (tree : InspectionTree D expr uses)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.isVeto expr⟩
    let used := ∃ i ∈ uses, k = [.label i]
    (PathDemand c A π guards k ↔ used ∧ c.req k = none) ∧
    (SemanticOpen c A π k ↔ used ∧ c.req k = none) ∧
    (RefinedRequired c A π guards k ↔ used) ∧
    (SemanticRequired c A π k ↔ used) := by
  intro π used
  have upper : PathDemand c A π guards k → used ∧ c.req k = none := by
    intro keep
    obtain ⟨_,_,_,_,_,missing,_⟩ := keep.source
    exact ⟨(InspectionTree.probe tree).source definition keep.source,missing⟩
  have lower : used ∧ c.req k = none → SemanticOpen c A π k := by
    rintro ⟨⟨j,hj,rfl⟩,missing⟩
    exact tree.relevance setup definition target hj missing
  have necessary : SemanticRequired c A π k → used := by
    intro required
    obtain ⟨t,approved,ext,filled,keys⟩ := supply_missing (EmptyQuery.setup setup.planned setup.ann)
      definition tree.inputs
    have success := tree.success definition target approved ext.1 ext.2.1 ext.2.2.1 filled
    exact (keys k (required t success)).resolve_left (fun h => h rfl)
  have mandatory : used → RefinedRequired c A π guards k := by
    rintro ⟨j,hj,rfl⟩
    exact (tree.required definition hj).refined
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  exact ⟨⟨upper,fun h => PathDemand.cover setup (lower h)⟩,
    ⟨fun h => upper (PathDemand.cover setup h),lower⟩,
    ⟨necessary ∘ bounds.2.2.2,mandatory⟩,
    ⟨necessary,bounds.2.2.2 ∘ mandatory⟩⟩

/-- The discontinued product through the named total. Neither the
named price nor the total has an input enabling a value. The probe
needs exactly the missing quantity and always requires it globally. -/
theorem discontinued_named_exact {l p total goal : Nat} {ty : Ty}
    {quantity price product : MemberDecl} (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some quantity) (input : quantity.expr = .given l none)
    (number : quantity.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (sum : D.member total = some product)
    (mul : product.expr = .prim .mul [.name l,.name p])
    (target : c.RootPlace ⟨c.rootInstance.frame out,.isVeto (.name total)⟩)
    (guards : Set Place) (k : Key) :
    let Φ := c.rootInstance.frame out
    let π : Place := ⟨Φ,.isVeto (.name total)⟩
    (¬ PathDemand c A ⟨Φ,.name p⟩ guards k) ∧
    (¬ PathDemand c A ⟨Φ,.name total⟩ guards k) ∧
    (PathDemand c A π guards k ↔ k = [.label l] ∧ c.req k = none) ∧
    (SemanticOpen c A π k ↔ k = [.label l] ∧ c.req k = none) ∧
    (RefinedRequired c A π guards k ↔ k = [.label l]) ∧
    (SemanticRequired c A π k ↔ k = [.label l]) := by
  intro Φ π
  have blocked : ∀ owner, ¬ CanValue (c.accepting A).ctx A
      ⟨c.rootInstance.frame owner,.name p⟩ := fun _ => stated_not_viable definition named stop
  have distinct : p ≠ l := by
    rintro rfl
    cases named.symm.trans member
    cases input.symm.trans stop
  let parts : Expr → List Nat
    | .name i => if i = l then [l] else []
    | _ => []
  have tree : InspectionTree D (.name total) [l] := by
    refine .reference sum ?_
    rw [mul]
    have labels : [l] = ([Expr.name l,.name p]).flatMap parts := by simp [parts,distinct]
    rw [labels]
    apply InspectionTree.primitive
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · simp [parts]
      exact .reference member (by rw [input]; exact .input member input (.inr number))
    · simp [parts,distinct]
      refine .reference named ?_
      rw [stop]
      exact .stated (parts := fun _ => []) (by simp)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,_,_,_,_,_,_,keep⟩
    exact blocked out keep.1.2.1
  · rintro ⟨_,_,_,_,_,_,_,keep⟩
    have can := keep.1.2.1.named_member definition sum
    rw [mul] at can
    exact blocked total (can.prim_arg (p := .name p) (by simp))
  · simpa only [List.mem_singleton,exists_eq_left] using
      tree.exact_inputs setup definition target guards k

end Lemma.Ir
