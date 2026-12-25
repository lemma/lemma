module
public import Proofs.Query.ConditionalRegions
public import Proofs.Query.PathDemand
public import Specification.Ir.ScalarTree
public import Proofs.Query.SplitIrrelevance
public import Proofs.Query.ViableWitness

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {D : Definition} {l out : Nat} {m : MemberDecl}
  {rv : ReqVal} {expr : Expr} {uses : Bool} {v : Value} {A : Annotations}
  {es : List Entry} {g : Place} {r : GuardResult} {k : Key}

theorem ScalarTree.evaluation (tree : ScalarTree c D l m rv expr uses v)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (law : TotalLaw t es) (hp : t.prog = c.prog) (hd : t.δ = c.δ)
    (supplied : uses = true → t.req [.label l] = some rv) :
    ∀ owner o, Memo.ofEntries es ⟨t.rootInstance.frame owner,expr⟩ = some o → o = .val v := by
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [hp]; exact definition
  induction tree with
  | number q =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    exact (step.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) .number).2
  | boolean ty assigned =>
    intro owner o read
    exact read_root_boolean law.1 defn member input ty ((supplied rfl).trans
      (congrArg some assigned)) read
  | numeric ty assigned fits =>
    intro owner o read
    apply read_root_rule law.1 defn member (rs := []) _ read
    rw [input]
    exact .givenSupplied rfl defn member ((supplied rfl).trans (congrArg some assigned))
      (by rw [ty]; exact .num fits)
  | reference named _ ih =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | «name» d hm lookup =>
      change t.prog.definitions[t.prog.root]? = _ at d
      rw [defn] at d
      cases d
      rw [named] at hm
      cases hm
      exact ih supplied _ _ lookup
  | choice guard assigned _ _ left right =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    have test := fun u (h : Memo.ofEntries es ⟨t.rootInstance.frame owner,.name l⟩ = some u) =>
      read_root_boolean law.1 defn member input guard
        ((supplied rfl).trans (congrArg some assigned)) h
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue cond arm =>
        cases test _ cond
        exact right (fun _ => supplied rfl) _ _ arm
      | isFalse cond rest =>
        cases test _ cond
        cases rest with
        | default arm => exact left (fun _ => supplied rfl) _ _ arm
      | other cond no => exact absurd (test _ cond) (no _)
  | binary _ _ total left right =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | prim gets applied =>
      cases gets with
      | cons a rest =>
        cases rest with
        | cons b tail =>
          cases tail
          rw [left (fun h => supplied (by simp [h])) _ _ a,
            right (fun h => supplied (by simp [h])) _ _ b] at applied
          simp [strict,Outcome.IsVal,Outcome.value?,primOut,hd,total] at applied
          exact applied.symm

theorem ScalarTree.required (tree : ScalarTree c D l m rv expr uses v)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (used : uses = true) : RequiredByForm c.empty A ⟨c.rootInstance.frame out,expr⟩ [.label l] := by
  have guard : ∀ out, RequiredByForm c.empty A ⟨c.rootInstance.frame out,.name l⟩ [.label l] := by
    intro out
    refine .name definition member ?_
    rw [input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  induction tree generalizing out with
  | number => cases used
  | boolean | numeric => exact guard out
  | reference named _ ih =>
    exact .name definition named (ih used)
  | choice => exact .choose (.cond (guard out))
  | @binary op a b _ _ _ _ _ _ _ _ left right =>
    rcases Bool.or_eq_true_iff.mp used with h | h
    · exact .strict (p := a) (by simp [Expr.strictParts]) (left h)
    · exact .strict (p := b) (by simp [Expr.strictParts]) (right h)

theorem ScalarTree.excludes_sources {src : Place → Prop} (tree : ScalarTree c D l m rv expr uses v)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (absent : ∀ owner n, ¬ src ⟨c.rootInstance.frame owner,.number n⟩)
    (different : uses = true → ∀ owner, (m.ty = .elem .boolean ∨ m.ty = .elem .number) →
      ¬ src ⟨c.rootInstance.frame owner,.name l⟩) :
    ExcludesSources c.empty A g r src ⟨c.rootInstance.frame out,expr⟩ := by
  induction tree generalizing out with
  | number => exact .absent (absent out _)
  | boolean ty => exact .absent (different rfl out (.inl ty))
  | numeric ty => exact .absent (different rfl out (.inr ty))
  | reference named _ ih => exact .name definition named (ih different)
  | choice ty _ _ _ left right =>
    exact .branch (different rfl out (.inl ty))
      (fun _ => right (fun _ => different rfl)) (fun _ => left (fun _ => different rfl))
  | binary _ _ _ left right =>
    apply SourceExclusion.prim
    intro p part
    simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl
    · exact left (fun h => different (by simp [h]))
    · exact right (fun h => different (by simp [h]))

theorem ScalarTree.excludes (tree : ScalarTree c D l m rv expr uses v)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (different : uses = true → k ≠ [.label l]) :
    SplitExclusion c.empty A g r k ⟨c.rootInstance.frame out,expr⟩ := by
  have guard : ∀ owner, (m.ty = .elem .boolean ∨ m.ty = .elem .number) →
      k ≠ [.label l] → ¬ SourceDemand c.empty A ⟨c.rootInstance.frame owner,.name l⟩ k := by
    intro owner scalar ne h
    exact ne (h.concrete_scalar definition member input scalar rfl (by
      simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl)
  exact tree.excludes_sources definition (fun _ _ => SourceDemand.not_number)
    (fun used owner scalar => guard owner scalar (different used))

theorem ScalarTree.witness (tree : ScalarTree c D l m rv expr uses v)
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (legal : m.ty.Suppliable)
    (root : c.RootPlace ⟨c.rootInstance.frame out,expr⟩) :
    ∃ t, Extends c.empty t ∧ SuccessfulInput c.empty A ⟨c.rootInstance.frame out,expr⟩ t ∧
      ∀ key, t.req key ≠ none → uses = true ∧ key = [.label l] := by
  obtain ⟨t,valid,ext,supplied,unique⟩ :
      ∃ t, Setup t A ∧ Extends c.empty t ∧
        (uses = true → t.req [.label l] = some rv) ∧
        ∀ key, t.req key ≠ none → uses = true ∧ key = [.label l] := by
    cases uses with
    | false =>
      exact ⟨c.empty,setup,QueryTheorems.extends_refl _,by simp,fun _ h => absurd rfl h⟩
    | true =>
      obtain ⟨w,valid,ext,supplied,unique⟩ := single_root_request setup definition member
        input legal rv
      exact ⟨w,valid,ext,fun _ => supplied,fun key h => ⟨rfl,unique key h⟩⟩
  have hp : t.prog = c.prog := ext.1
  have frame : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [hp]
  have target : t.RootPlace ⟨c.rootInstance.frame out,expr⟩ := by
    unfold Ctx.RootPlace Ctx.rootInstance
    rw [hp]
    exact root
  obtain ⟨entries,law⟩ := valid.structural.total
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root target)
  have read := Memo.ofEntries_of_mem law.1.1 he
  rw [loc,frame] at read
  exact ⟨t,ext,⟨valid,ext.1,ext.2.1,ext.2.2.1,entries,law,e,he,loc,v,
    tree.evaluation definition member input law hp ext.2.1 supplied out _ read⟩,unique⟩

/-- A root with a singleton completion and an exclusion proof for
every other key has exact dependency sets. The unused case requires
a completion with no supplied keys. -/
theorem single_input_exact {π : Place} {guards : Set Place} {w : Ctx}
    (setup : Setup c.empty A) (root : c.RootPlace π)
    (ext : Extends c.empty w) (success : SuccessfulInput c.empty A π w)
    (unique : ∀ key, w.req key ≠ none → uses = true ∧ key = [.label l])
    (requiredInput : uses = true → RequiredByForm c.empty A π [.label l])
    (active : g ∈ guards)
    (exclude : ∀ key result, (uses = true → key ≠ [.label l]) →
      SplitExclusion c.empty A g result key π) :
    let split := splitQuery c.empty A π guards
    let demanded := uses = true ∧ k = [.label l]
    (split.needs (ViableDemand c.empty A π) k ↔ demanded) ∧
    (SemanticOpen c.empty A π k ↔ demanded) ∧
    (split.requires (RequiredByForm c.empty A π) k ↔ demanded) ∧
    (SemanticRequired c.empty A π k ↔ demanded) ∧
    (RegionOpen c.empty A π guards k ↔ demanded) ∧
    (RefinedRequired c.empty A π guards k ↔ demanded) := by
  intro split demanded
  have pass : ∀ key, (∃ result, ¬ SplitExclusion c.empty A g result key π) →
      uses = true ∧ key = [.label l] := by
    rintro key ⟨result,keep⟩
    by_contra absent
    exact keep (exclude key result fun used eq => absent ⟨used,eq⟩)
  have upper : ∀ key, split.needs (ViableDemand c.empty A π) key →
      uses = true ∧ key = [.label l] := fun j h => pass j (h.2 g active)
  have visited := Set.mem_insert_of_mem π active
  have region : RegionOpen c.empty A π guards k → demanded := by
    intro kept
    have exactKey := RegionOpen.labels (k := k) (c := c.empty) (A := A) visited
      (fun j h => ⟨l,(pass j (h.2 g (Set.mem_singleton g))).2⟩)
    exact pass k ((exactKey.mp kept).2 g visited)
  have final := conditional_bounds (π := π) (k := k) setup guards
  have bounds := splitQuery_bounds (π := π) (k := k) setup guards
  have req : demanded → RequiredByForm c.empty A π k := by
    rintro ⟨used,rfl⟩
    exact requiredInput used
  have required : SemanticRequired c.empty A π k → demanded :=
    fun h => unique k (h w success)
  have needed : demanded → SemanticOpen c.empty A π k := by
    intro demand
    obtain ⟨es,law⟩ := setup.structural.total
    obtain ⟨e,he,loc⟩ := law.2.1 π (.root root)
    have no := unavoidable c.empty c.empty A es setup law rfl rfl rfl e he k
      (by rw [loc]; exact req demand) rfl
    have pending : e.outcome.HasPresent := by
      obtain ⟨valid,_,_,_,after,total,x,hx,pos,v,value⟩ := success
      exact e.outcome.hasPresent_iff_not_allFinal.mpr fun final =>
        no v ((stabilityTotalExact c.empty w A es after setup valid law total ext e he x hx
          (loc.trans pos.symm) final).symm.trans value)
    obtain ⟨s,source,present⟩ := pending
    obtain ⟨j,key,_⟩ := source_coverage c.empty c.empty A es setup setup law
      (QueryTheorems.extends_refl _) e he s source present
    have same : j = k := by
      by_contra ne
      obtain ⟨valid,_,_,_,after,total,x,hx,pos,v,value⟩ := success
      have reject := exclude j (GuardResult.classify (Memo.ofEntries after g))
        (fun _ eq => ne (eq.trans demand.2.symm))
      have before := Memo.ofEntries_of_mem law.1.1 he
      have later := Memo.ofEntries_of_mem total.1.1 hx
      change x.outcome = .val v at value
      rw [loc] at before
      rw [pos,value] at later
      exact reject.reject setup setup valid law total (QueryTheorems.extends_refl _)
        ext rfl present key _ _ before source later
    rw [same] at key
    rw [← loc] at success ⊢
    exact SemanticRequired.needed (by rw [loc]; exact (req demand).required)
      setup law he rfl source present key ext success
  exact ⟨⟨upper k,fun h => bounds.1 (needed h)⟩,⟨fun h => upper k (bounds.1 h),needed⟩,
    ⟨fun h => required (bounds.2.2.2 h),fun h => bounds.2.2.1 (req h)⟩,
    ⟨required,fun h => (req h).required⟩,
    ⟨region,fun h => RegionOpen.cover setup (needed h)⟩,
    ⟨fun h => required (final.2.2.2 h),fun h => final.2.2.1 (req h)⟩⟩

/-- On this fragment the joined analyses and both semantic definitions
give exactly the syntactically used input. Even a constant result can
require a supplied operand. -/
theorem ScalarTree.exact_inputs (tree : ScalarTree c D l m rv expr uses v)
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (legal : m.ty.Suppliable) (root : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    {guards : Set Place} (active : guards.Nonempty) :
    let π : Place := ⟨c.rootInstance.frame out,expr⟩
    let split := splitQuery c.empty A π guards
    let demanded := uses = true ∧ k = [.label l]
    (split.needs (ViableDemand c.empty A π) k ↔ demanded) ∧
    (SemanticOpen c.empty A π k ↔ demanded) ∧
    (split.requires (RequiredByForm c.empty A π) k ↔ demanded) ∧
    (SemanticRequired c.empty A π k ↔ demanded) ∧
    (RegionOpen c.empty A π guards k ↔ demanded) ∧
    (RefinedRequired c.empty A π guards k ↔ demanded) := by
  intro π split demanded
  obtain ⟨w,ext,success,unique⟩ := tree.witness setup definition member input legal root
  obtain ⟨guard,hg⟩ := active
  exact single_input_exact setup root ext success unique (tree.required definition member input)
    hg (fun _ _ => tree.excludes definition member input)

/-- The arithmetic regression needs x although the successful result
of subtracting it from itself is always zero. -/
theorem ScalarTree.self_subtraction (ty : m.ty = .elem .number) :
    ScalarTree c D l m (.num 1) (.prim .sub [.name l,.name l]) true (.num 0) := by
  refine ScalarTree.binary (.numeric ty rfl Hnf.fits_one)
    (.numeric ty rfl Hnf.fits_one) ?_
  have fits : Fits 0 := ⟨by simp, by simpa using Hnf.fits_one.2⟩
  simp [Op.apply,view,exact,make,fits]

/-- A repeated guard can make an otherwise viable branch unreachable.
For 1 unless b then (x unless b then 2), no property of x is needed.
The inner default requires b to have both decisions in the same frame. -/
theorem repeated_choice_exact {x : Expr} {ty : Ty}
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (root : c.RootPlace ⟨c.rootInstance.frame out,
      .choose (.number 1) [(.name l,.choose x [(.name l,.number 2)] ty)] ty⟩) :
    let π : Place := ⟨c.rootInstance.frame out,
      .choose (.number 1) [(.name l,.choose x [(.name l,.number 2)] ty)] ty⟩
    let guard : Place := ⟨c.rootInstance.frame out,.name l⟩
    let split := splitQuery c.empty A π {guard}
    (split.needs (ViableDemand c.empty A π) k ↔ k = [.label l]) ∧
    (SemanticOpen c.empty A π k ↔ k = [.label l]) ∧
    (split.requires (RequiredByForm c.empty A π) k ↔ k = [.label l]) ∧
    (SemanticRequired c.empty A π k ↔ k = [.label l]) ∧
    (RegionOpen c.empty A π {guard} k ↔ k = [.label l]) ∧
    (RefinedRequired c.empty A π {guard} k ↔ k = [.label l]) := by
  intro π guard split
  obtain ⟨w,valid,ext,supplied,unique⟩ := single_root_request setup definition member
    input (by rw [boolean]; trivial) (.bool false)
  have success : SuccessfulInput c.empty A π w :=
    literal_choice_success valid ext definition member input boolean supplied root rfl
  have req : RequiredByForm c.empty A π [.label l] := by
    refine .choose (.cond (.name definition member ?_))
    rw [input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  have excluded : ∀ key result, (true = true → key ≠ [.label l]) →
      SplitExclusion c.empty A guard result key π := by
    intro key result diff
    have absent : ¬ SourceDemand c.empty A guard key := fun h =>
      diff rfl (h.concrete_scalar definition member input (.inl boolean) rfl (by
        simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl)
    refine .branch absent (fun yes => .branch absent
      (fun _ => .absent SourceDemand.not_number) ?_) (fun _ => .absent SourceDemand.not_number)
    intro no
    cases (yes .here).symm.trans (no .here)
  simpa only [true_and] using single_input_exact (k := k) (guards := {guard})
    (uses := true) setup root ext success (fun key h => ⟨rfl,unique key h⟩)
    (fun _ => req) (Set.mem_singleton guard) excluded

theorem ScalarTree.path_exact (tree : ScalarTree c D l m rv expr uses v)
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (legal : m.ty.Suppliable) (root : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    {guards : Set Place} (active : guards.Nonempty) :
    let π : Place := ⟨c.rootInstance.frame out,expr⟩
    PathDemand c.empty A π guards k ↔ uses = true ∧ k = [.label l] := by
  intro π
  have results := tree.exact_inputs (k := k) setup definition member input legal root active
  refine ⟨?_,fun h => (results.2.2.2.2.1.mpr h).path⟩
  rintro ⟨Φ,j,_,_,matched,_,_,keep⟩
  obtain ⟨b,hb⟩ := keep.2 π (Set.mem_insert _ _)
  by_contra diff
  apply hb
  apply tree.excludes_sources definition
  · rintro owner n ⟨i,_,source⟩
    exact SourceDemand.not_number source
  · rintro used owner scalar ⟨i,hit,source⟩
    have eq : i = [.label l] := source.concrete_scalar definition member input scalar rfl (by
      simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
    subst i
    exact diff ⟨used,hit.same_label matched⟩

end Lemma.Ir
