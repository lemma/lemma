module
public import Proofs.Query.ScalarTree
public import Proofs.Query.ConditionalRegions

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {D : Definition} {m n : MemberDecl}
  {l out j : Nat} {b : Bool} {d body : Expr} {ty : Ty}

/-- Supply the decision first and its chosen input second. Every
intermediate successful request must still supply the selected input. -/
theorem independent_arm (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (named : D.member j = some n) (data : n.expr = .given j none)
    (number : n.ty = .elem .number) (different : j ≠ l)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (selected : (if b then body else d) = .name j) :
    let π : Place := ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
    SemanticOpen c.empty A π [.label j] ∧
    ∃ t, Extends c.empty t ∧ SuccessfulInput c.empty A π t ∧
      ∀ key, t.req key ≠ none → key = [.label l] ∨ key = [.label j] := by
  intro π
  obtain ⟨w,valid,ext,supplied,unique⟩ := single_root_request setup definition member
    input (by rw [boolean]; trivial) (.bool b)
  have wp : w.prog = c.prog := ext.1
  have absent : w.req [.label j] = none := by
    by_contra h
    exact different (by simpa using unique _ h)
  obtain ⟨t,approved,later,provided,keys⟩ := supply_root valid
    (by rw [wp]; exact definition) named data (by rw [number]; trivial) absent (.num 1)
  have choose : ∀ u, Extends w u → ∀ es e, TotalLaw u es → e ∈ es → e.place = π →
      Memo.ofEntries es ⟨u.rootInstance.frame out,.name j⟩ = some e.outcome := by
    intro u wu es e law he loc
    have read := read_root_choice (c := c) (d := d) (body := body) (ty := ty)
      (out := out) law (ext.trans wu).1 definition member input boolean
      (wu.2.2.2.1 _ _ supplied) he loc
    have same : c.rootInstance = u.rootInstance := by
      unfold Ctx.rootInstance
      rw [show u.prog = c.prog from (ext.trans wu).1]
    rwa [selected,same] at read
  have target : ∀ u, Extends w u → u.RootPlace π := by
    intro u wu
    unfold Ctx.RootPlace Ctx.rootInstance
    rw [show u.prog = c.prog from (ext.trans wu).1]
    exact root
  obtain ⟨ts,total⟩ := approved.structural.total
  obtain ⟨f,hf,pos⟩ := total.2.1 _ (.root (target t later))
  have tree : ScalarTree c D j n (.num 1) (.name j) true (.num 1) :=
    .numeric number rfl Hnf.fits_one
  have value := tree.evaluation definition named data total (ext.trans later).1
    (ext.trans later).2.1 (fun _ => provided) out _ (choose t later ts f total hf pos)
  have success : SuccessfulInput w A π t :=
    ⟨approved,later.1,later.2.1,later.2.2.1,ts,total,f,hf,pos,_,value⟩
  have ct := ext.trans later
  refine ⟨?_,t,ct,⟨approved,ct.1,ct.2.1,ct.2.2.1,ts,total,f,hf,pos,_,value⟩,
    fun key h => (keys key h).imp_left (unique key)⟩
  obtain ⟨es,law⟩ := valid.structural.total
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root (target w (QueryTheorems.extends_refl _)))
  have read := choose w (QueryTheorems.extends_refl _) es e law he loc
  have rule : Step w (Memo.ofEntries es) ⟨w.rootInstance.frame j,n.expr⟩ []
      (w.raise (w.rootInstance.frame j) .present) := by
    rw [data]
    exact .givenPresent rfl absent
  have failed := read_root_rule law.1 (by rw [wp]; exact definition) named rule read
  have pending : e.outcome.HasPresent := failed.symm ▸ Outcome.raise_present_hasPresent w (w.rootInstance.frame j)
  obtain ⟨s,source,present⟩ := pending
  obtain ⟨i,a,hi,place,result⟩ := RKA.entry_of_memo read
  have src : s ∈ a.outcome.sources := result.symm ▸ source
  obtain ⟨key,keyEq,need⟩ := source_coverage w w A es valid valid law
    (QueryTheorems.extends_refl _) a (List.mem_of_getElem? hi) s src present
  rw [place] at need
  have eq := need.concrete_scalar (D := D) (by change w.prog.definitions[w.prog.root]? = _; rw [wp]; exact definition)
    named data (.inr number) rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) absent
  rw [eq] at keyEq
  refine ⟨w,es,ext,valid,law,absent,⟨e,he,loc,s,source,present,keyEq⟩,t,later,success,?_⟩
  rintro u wu ut ⟨ok,prog,precision,ann,entries,run,x,hx,atChoice,v,hv⟩ missing
  have rd := choose u wu entries x run hx atChoice
  have givenStep : Step u (Memo.ofEntries entries) ⟨u.rootInstance.frame j,n.expr⟩ []
      (u.raise (u.rootInstance.frame j) .present) := by
    rw [data]
    exact .givenPresent rfl missing
  have reject := read_root_rule run.1 (by rw [prog,wp]; exact definition) named givenStep rd
  change x.outcome = .val v at hv
  cases reject.symm.trans hv

/-- For x unless b then y the independent branches can both succeed.
Only the guard is necessary for every success. -/
theorem independent_choice_exact {x y : Nat} {left right : MemberDecl}
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (hx : D.member x = some left) (gx : left.expr = .given x none)
    (tx : left.ty = .elem .number) (xl : x ≠ l)
    (hy : D.member y = some right) (gy : right.expr = .given y none)
    (tyy : right.ty = .elem .number) (yl : y ≠ l) (xy : x ≠ y)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩)
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩
    let split := splitQuery c.empty A π guards
    let inputs := k = [.label l] ∨ k = [.label x] ∨ k = [.label y]
    (split.needs (ViableDemand c.empty A π) k ↔ inputs) ∧
    (SemanticOpen c.empty A π k ↔ inputs) ∧
    (split.requires (RequiredByForm c.empty A π) k ↔ k = [.label l]) ∧
    (SemanticRequired c.empty A π k ↔ k = [.label l]) ∧
    (RegionOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedRequired c.empty A π guards k ↔ SemanticRequired c.empty A π k) := by
  intro π split inputs
  obtain ⟨needX,w,ext,success,keysX⟩ := independent_arm (b := false) setup definition
    member input boolean hx gx tx xl root rfl
  obtain ⟨needY,t,_,other,keysY⟩ := independent_arm (b := true) setup definition
    member input boolean hy gy tyy yl root rfl
  have required : RequiredByForm c.empty A ⟨c.rootInstance.frame out,.name l⟩ [.label l] := by
    refine .name definition member ?_
    rw [input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  have req : RequiredByForm c.empty A π [.label l] := .choose (.cond required)
  have scalar : ∀ i decl, D.member i = some decl → decl.expr = .given i none →
      (decl.ty = .elem .boolean ∨ decl.ty = .elem .number) →
      ∀ key, SourceDemand c.empty A ⟨c.rootInstance.frame out,.name i⟩ key → key = [.label i] := by
    intro i decl named data kind key need
    exact need.concrete_scalar definition named data kind rfl (by
      simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
  have guard := scalar l m member input (.inl boolean)
  have needGuard : SemanticOpen c.empty A π [.label l] := by
    obtain ⟨es,law⟩ := setup.structural.total
    obtain ⟨e,he,loc⟩ := law.2.1 π (.root root)
    rw [← loc]
    exact SemanticOpen.required_guard (d := .name x) (body := .name y) (ty := ty)
      setup law he loc required rfl guard ext (by rw [loc]; exact success)
  have lower : inputs → SemanticOpen c.empty A π k := by
    rintro (rfl | rfl | rfl)
    · exact needGuard
    · exact needX
    · exact needY
  have upper : ∀ j, ViableDemand c.empty A π j →
      j = [.label l] ∨ j = [.label x] ∨ j = [.label y] := by
    intro k need
    rcases need.2.2 _ _ _ _ _ rfl with cond | yes | no
    · exact .inl (guard k cond)
    · exact .inr (.inr (scalar y right hy gy (.inr tyy) k yes.1))
    · exact .inr (.inl (scalar x left hx gx (.inr tx) k no.1))
  have unavoidableKey : SemanticRequired c.empty A π k → k = [.label l] := by
    intro h
    rcases keysX k (h w success) with hit | first
    · exact hit
    rcases keysY k (h t other) with hit | second
    · exact hit
    exact absurd (by simpa using first.symm.trans second) xy
  have requiredKey : k = [.label l] → RequiredByForm c.empty A π k := fun eq => eq.symm ▸ req
  have bounds := splitQuery_bounds (π := π) (k := k) setup guards
  have labels : ∀ j, ViableDemand c.empty A π j → ∃ l, j = [.label l] := by
    intro j h
    rcases upper j h with rfl | rfl | rfl <;> exact ⟨_,rfl⟩
  have final := conditional_bounds (π := π) (k := k) setup guards
  exact ⟨⟨fun h => upper k h.1,fun h => bounds.1 (lower h)⟩,
    ⟨fun h => upper k (h.viable setup),lower⟩,
    ⟨fun h => unavoidableKey (bounds.2.2.2 h),fun eq => bounds.2.2.1 (requiredKey eq)⟩,
    ⟨unavoidableKey,fun eq => (requiredKey eq).required⟩,
    ⟨fun h => lower (upper k ((RegionOpen.scalar labels).mp h).1),RegionOpen.cover setup⟩,
    ⟨final.2.2.2,fun h => final.2.2.1 (requiredKey (unavoidableKey h))⟩⟩

private theorem strict_failure_arms {stop goal : Nat} {args : List Expr} {st : Ty}
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (named : D.member stop = some n) (stated : n.expr = .violate goal args st)
    (casesOf : (d = .number 1 ∧ ∃ x y, body ∈ strictFailureVariants x y stop) ∨
      (body = .number 1 ∧ ∃ p q rule lower x qt, d = .prim .add [p,.name q] ∧
        D.member q = some rule ∧ rule.expr = .choose (.number 1)
          [(lower,x),(.prim .gt [.name stop,.number 1],x)] qt)) :
    (d = .number 1 ∧ ¬ CanValue c.empty A ⟨c.rootInstance.frame out,body⟩) ∨
      (body = .number 1 ∧ ¬ CanValue c.empty A ⟨c.rootInstance.frame out,d⟩) := by
  have blocked : ∀ owner, ¬ CanValue c.empty A ⟨c.rootInstance.frame owner,.name stop⟩ :=
    fun _ => stated_not_viable definition named stated
  rcases casesOf with ⟨lit,x,y,part⟩ | ⟨lit,p,q,rule,lower,x,qt,rfl,hq,shape⟩
  · exact .inl ⟨lit,strict_variants_not_viable (blocked out) body part⟩
  · exact .inr ⟨lit,indirect_sum_not_viable definition hq shape (blocked q)⟩

/-- Both missing_data_exact regressions at any admitted root, with
no supplied data. The six direct operands use a named stop. In the
indirect expression, p can read arbitrary inputs and q references
the same stop in its highest-priority test. -/
theorem strict_failure_exact {stop goal : Nat} {args : List Expr} {st : Ty}
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (named : D.member stop = some n) (stated : n.expr = .violate goal args st)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (casesOf : (d = .number 1 ∧ ∃ x y, body ∈ strictFailureVariants x y stop) ∨
      (body = .number 1 ∧ ∃ p q rule lower x qt, d = .prim .add [p,.name q] ∧
        D.member q = some rule ∧ rule.expr = .choose (.number 1)
          [(lower,x),(.prim .gt [.name stop,.number 1],x)] qt))
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
    let split := splitQuery c.empty A π guards
    (split.needs (ViableDemand c.empty A π) k ↔ k = [.label l]) ∧
    (SemanticOpen c.empty A π k ↔ k = [.label l]) ∧
    (split.requires (RequiredByForm c.empty A π) k ↔ k = [.label l]) ∧
    (SemanticRequired c.empty A π k ↔ k = [.label l]) ∧
    (RegionOpen c.empty A π guards k ↔ SemanticOpen c.empty A π k) ∧
    (RefinedRequired c.empty A π guards k ↔ SemanticRequired c.empty A π k) := by
  intro π split
  have arms := strict_failure_arms (A := A) (out := out) definition named stated casesOf
  obtain ⟨viable,needed,req,required⟩ := literal_choice_exact setup definition member
    input boolean root arms k
  have bounds := splitQuery_bounds (π := π) (k := k) setup guards
  have labels : ∀ j, ViableDemand c.empty A π j → ∃ l, j = [.label l] := by
    intro j h
    exact ⟨l,(literal_choice_exact setup definition member input boolean root arms j).1.mp h⟩
  have final := conditional_bounds (π := π) (k := k) setup guards
  exact ⟨⟨fun h => viable.mp h.1,fun h => bounds.1 (needed.mpr h)⟩,needed,
    ⟨fun h => required.mp (bounds.2.2.2 h),fun h => bounds.2.2.1 (req.mpr h)⟩,required,
    ⟨fun h => needed.mpr (viable.mp ((RegionOpen.scalar labels).mp h).1),RegionOpen.cover setup⟩,
    ⟨final.2.2.2,fun h => final.2.2.1 (req.mpr (required.mp h))⟩⟩

theorem strict_failure_path_exact {stop goal : Nat} {args : List Expr} {st : Ty}
    (setup : Setup c.empty A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean)
    (named : D.member stop = some n) (stated : n.expr = .violate goal args st)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (casesOf : (d = .number 1 ∧ ∃ x y, body ∈ strictFailureVariants x y stop) ∨
      (body = .number 1 ∧ ∃ p q rule lower x qt, d = .prim .add [p,.name q] ∧
        D.member q = some rule ∧ rule.expr = .choose (.number 1)
          [(lower,x),(.prim .gt [.name stop,.number 1],x)] qt))
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
    PathDemand c.empty A π guards k ↔ k = [.label l] := by
  intro π
  have exactness := strict_failure_exact setup definition member input boolean named stated
    root casesOf guards k
  refine ⟨?_,fun h => PathDemand.cover setup (exactness.2.1.mpr h)⟩
  have arms := strict_failure_arms (A := A) (out := out) definition named stated casesOf
  rintro ⟨Φ,j,_,_,matched,_,_,keep⟩
  rcases keep.1.2.2 _ _ _ _ _ rfl with ⟨i,hit,source⟩ | ⟨⟨i,_,source⟩,ok⟩ | ⟨⟨i,_,source⟩,ok⟩
  · have eq : i = [.label l] := source.concrete_scalar definition member input (.inl boolean) rfl
      (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
    subst i
    exact hit.same_label matched
  · rcases arms with h | ⟨rfl,_⟩
    · exact absurd ok h.2
    · exact absurd source SourceDemand.not_number
  · rcases arms with ⟨rfl,_⟩ | h
    · exact absurd source SourceDemand.not_number
    · exact absurd ok h.2

end Lemma.Ir
