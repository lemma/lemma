module
public import Proofs.Query.ViableRegressions
public import Proofs.Query.ViableCompletion
public import Proofs.TotalExists
public import Proofs.QueryRankWorldAnswer

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {D : Definition} {m : MemberDecl}
  {l out : Nat} {b : Bool} {es : List Entry} {d body : Expr} {ty : Ty}

/-- Supply a missing scalar at the root and preserve all previous
keys, including the row counts that justify existing row paths. -/
theorem supply_root (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (legal : m.ty.Suppliable) (absent : c.req [.label l] = none) (value : ReqVal) :
    ∃ t, Setup t A ∧ Extends c t ∧ t.req [.label l] = some value ∧
      ∀ k, t.req k ≠ none → c.req k ≠ none ∨ k = [.label l] := by
  let t := c.withReq (fun k => if k = [.label l] then some value else c.req k)
  have keep : ∀ k v, c.req k = some v → t.req k = some v := by
    intro k v h
    have ne : k ≠ [.label l] := by rintro rfl; cases absent.symm.trans h
    simpa [t,ne] using h
  have keys : ∀ k, t.req k ≠ none → c.req k ≠ none ∨ k = [.label l] := by
    intro k present
    by_cases h : k = [.label l]
    · exact .inr h
    · exact .inl (by simpa [t,h] using present)
  have intake : t.Intake := by
    constructor
    · intro k present
      rcases keys k present with old | rfl
      · exact setup.intake.legal k old
      refine ⟨[],l,c.prog.root,D,m,rfl,(Ctx.sitesRight t _ _).mpr .root,
        definition,member,by rw [input]; trivial,legal,?_⟩
      rintro (⟨q,d,n,f,args,eq,_⟩ | ⟨q,d,list,j,eq,_⟩) <;> simp at eq
    · intro k present
      rcases keys k present with old | rfl
      · exact (setup.intake.made k old).ext keep
      intro q a i rest eq
      have len := congrArg List.length eq
      simp at len
      omega
    · exact (setup.intake.finite.union (Set.finite_singleton ([.label l] : Key))).subset keys
  refine ⟨t,⟨setup.planned,setup.ann,intake⟩,⟨rfl,rfl,rfl,keep,?_⟩,by simp [t],keys⟩
  intro key missing supplied
  rw [(keys key supplied).resolve_left (not_not.mpr missing)]
  exact ⟨[],l,c.prog.root,D,m,rfl,(Ctx.sitesRight c _ _).mpr .root,definition,member,input⟩

/-- Supply just one unbound root member, leaving every other key absent. -/
theorem single_root_request (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (legal : m.ty.Suppliable) (value : ReqVal) :
    ∃ t, Setup t A ∧ Extends c.empty t ∧ t.req [.label l] = some value ∧
      ∀ k, t.req k ≠ none → k = [.label l] := by
  obtain ⟨w,valid,ext,supplied,keys⟩ := supply_root setup definition member input legal rfl value
  exact ⟨w,valid,ext,supplied,fun k h => (keys k h).resolve_left (fun ne => ne rfl)⟩

theorem read_root_rule (answer : IsAnswer c es)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) {expected : Outcome} {rs : List Place}
    (rule : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame l,m.expr⟩ rs expected)
    {o : Outcome} (read : Memo.ofEntries es ⟨c.rootInstance.frame out,.name l⟩ = some o) :
    o = expected := by
  obtain ⟨i,e,hi,loc,value⟩ := RKA.entry_of_memo read
  have step := step_full answer hi
  rw [loc,value] at step
  generalize e.reads = rs at step
  cases step with
  | «name» hd hm lookup =>
    change c.prog.definitions[c.prog.root]? = _ at hd
    rw [definition] at hd
    cases hd
    rw [member] at hm
    cases hm
    obtain ⟨j,a,hj,place,result⟩ := RKA.entry_of_memo lookup
    have givenStep := step_full answer hj
    rw [place,result] at givenStep
    exact (givenStep.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) rule).2

theorem read_root_boolean (answer : IsAnswer c es)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean) (supplied : c.req [.label l] = some (.bool b))
    {o : Outcome} (read : Memo.ofEntries es ⟨c.rootInstance.frame out,.name l⟩ = some o) :
    o = .val (.bool b) := by
  apply read_root_rule answer definition member (rs := []) _ read
  rw [input]
  exact .givenSupplied rfl definition member supplied (by rw [boolean]; exact .bool)

theorem read_root_choice {e : Entry} (law : TotalLaw t es)
    (hp : t.prog = c.prog) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean) (supplied : t.req [.label l] = some (.bool b))
    (entry : e ∈ es)
    (place : e.place = ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩) :
    Memo.ofEntries es ⟨c.rootInstance.frame out,if b then body else d⟩ = some e.outcome := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp entry
  have step := step_full law.1 hi
  rw [place] at step
  generalize e.reads = rs at step
  have same : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [hp]
  have guard : ∀ o, Memo.ofEntries es ⟨c.rootInstance.frame out,.name l⟩ = some o →
      o = .val (.bool b) := by
    rw [same]
    exact fun _ => read_root_boolean law.1 (by rw [hp]; exact definition)
      member input boolean supplied
  cases step with
  | choose h =>
    rw [List.reverse_singleton] at h
    cases h with
    | isTrue read arm =>
      cases guard _ read
      exact arm
    | isFalse read rest =>
      cases guard _ read
      cases rest with
      | default arm => exact arm
    | other read no => exact absurd (guard _ read) (no _)

theorem literal_choice_success (setup : Setup t A) (ext : Extends c t)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean) (supplied : t.req [.label l] = some (.bool b))
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (literal : (if b then body else d) = .number 1) :
    SuccessfulInput c A ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩ t := by
  have target : t.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩ := by
    unfold Ctx.RootPlace Ctx.rootInstance
    rw [ext.1]
    exact root
  obtain ⟨entries,total⟩ := setup.structural.total
  obtain ⟨e,he,loc⟩ := total.2.1 _ (.root target)
  refine ⟨setup,ext.1,ext.2.1,ext.2.2.1,entries,total,e,he,loc,.num 1,?_⟩
  have read := read_root_choice total ext.1 definition member input boolean supplied he loc
  rw [literal] at read
  obtain ⟨i,a,hi,p,v⟩ := RKA.entry_of_memo read
  have step := step_full total.1 hi
  rw [p,v] at step
  exact (step.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) .number).2

/-- For either orientation the query and the mandatory set at empty
are both exactly the guard. The singleton witness also rules out every
other key from semantic necessity. -/
theorem literal_choice_exact (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (arms : (d = .number 1 ∧ ¬ CanValue c.empty A ⟨c.rootInstance.frame out,body⟩) ∨
      (body = .number 1 ∧ ¬ CanValue c.empty A ⟨c.rootInstance.frame out,d⟩)) :
    let π : Place := ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
    ∀ k, (ViableDemand c.empty A π k ↔ k = [.label l]) ∧
      (SemanticOpen c.empty A π k ↔ k = [.label l]) ∧
      (RequiredByForm c.empty A π k ↔ k = [.label l]) ∧
      (SemanticRequired c.empty A π k ↔ k = [.label l]) := by
  intro π k
  obtain ⟨b,lit⟩ : ∃ b : Bool, (if b then body else d) = .number 1 := by
    rcases arms with h | h
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.1⟩
  obtain ⟨w,valid,ext,supplied,unique⟩ := single_root_request setup definition
    member input (by rw [boolean]; trivial) (.bool b)
  have success : SuccessfulInput c.empty A π w :=
    literal_choice_success valid ext definition member input boolean supplied root lit
  obtain ⟨entries,law⟩ := setup.structural.total
  obtain ⟨e,he,loc⟩ := law.2.1 π (.root root)
  obtain ⟨_,req,exactness⟩ := viable_literal_choice (c := c.empty) (A := A)
    (Φ := c.rootInstance.frame out) (ty := ty) (k := k) (d := d) (body := body)
    definition member input boolean rfl (by simp [Ctx.rootInstance,Instance.frame,
      Frame.instance,Instance.path]) rfl arms
  obtain ⟨viable,needed⟩ := exactness entries e w setup law he loc ext success
  have lower : k = [.label l] → RequiredByForm c.empty A π k := by
    rintro rfl
    exact req
  have upper : SemanticRequired c.empty A π k → k = [.label l] :=
    fun required => unique k (required w success)
  exact ⟨viable,needed,⟨fun h => upper h.required,lower⟩,
    ⟨upper,fun eq => (lower eq).required⟩⟩

end Lemma.Ir
