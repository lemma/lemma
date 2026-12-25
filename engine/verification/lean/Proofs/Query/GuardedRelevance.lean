module
public import Proofs.Query.GuardedInputs

@[expose] public section

namespace Lemma.Ir

variable {c t w : Ctx} {D : Definition} {l out j : Nat} {m : MemberDecl}
  {expr : Expr} {uses : List Nat} {v : Value} {A : Annotations}
  {b : Bool} {assign : Nat → ReqVal}

private theorem root_entry (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (hp : t.prog = c.prog) {es : List Entry} (law : TotalLaw t es) :
    HasEntry es ⟨c.rootInstance.frame out,expr⟩ := by
  apply law.2.1 _ (.root _)
  unfold Ctx.RootPlace Ctx.rootInstance
  rw [hp]
  exact target

theorem GuardedTree.success (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) (assigned : assign l = .bool b)
    (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (valid : Setup t A) (ext : Extends c.empty t)
    (given : ∀ i ∈ uses, t.req [.label i] = some (assign i)) :
    SuccessfulInput c.empty A ⟨c.rootInstance.frame out,expr⟩ t := by
  obtain ⟨entries,law⟩ := valid.structural.total
  obtain ⟨e,he,loc⟩ := root_entry target ext.1 law
  have hp : t.prog = c.prog := ext.1
  have frame : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [hp]
  have read := Memo.ofEntries_of_mem law.1.1 he
  rw [loc,frame] at read
  exact ⟨valid,ext.1,ext.2.1,ext.2.2.1,entries,law,e,he,loc,v,
    tree.evaluation root assigned law hp ext.2.1 given out _ read⟩

/-- Supply everything on this path except one input. Every success
extending that request requires the omitted key. If the key is the
guard itself, this uses its occurrence on every successful path. -/
theorem GuardedTree.required_after (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) (assigned : assign l = .bool b)
    (force : ForcesGuard D l expr) (used : j ∈ l :: uses)
    (ext : Extends c.empty w)
    (given : ∀ i ∈ l :: uses, i ≠ j → w.req [.label i] = some (assign i))
    (later : Extends w t)
    (success : SuccessfulInput w A ⟨c.rootInstance.frame out,expr⟩ t) :
    t.req [.label j] ≠ none := by
  have ct := ext.trans later
  have actual : SuccessfulInput c.empty A ⟨c.rootInstance.frame out,expr⟩ t :=
    ⟨success.1,ct.1,ct.2.1,ct.2.2.1,success.2.2.2.2⟩
  by_cases eq : l = j
  · subst j
    exact (force.required root).required t actual
  have supplied := later.2.2.2.1 _ _ (given l List.mem_cons_self eq)
  obtain ⟨es,law⟩ := success.1.structural.total
  exact (tree.required root ((List.mem_cons.mp used).resolve_left (Ne.symm eq))).required t
    ⟨actual,es,law,root.result law ct.1 (supplied.trans (congrArg some assigned))⟩

/-- The selected assignment witnesses actual relevance of each used
input. Stability gives a missing source at the request with one key
removed. The exclusion proof at the completion pins that source to
the selected arm, so it must be exactly the omitted key. -/
theorem GuardedTree.relevance (tree : GuardedTree c D l b assign expr uses v)
    (setup : Setup c.empty A) (root : RootGuard c D l m) (assigned : assign l = .bool b)
    (target : c.RootPlace ⟨c.rootInstance.frame out,expr⟩)
    (force : ForcesGuard D l expr) (used : j ∈ l :: uses) :
    SemanticOpen c.empty A ⟨c.rootInstance.frame out,expr⟩ [.label j] := by
  let rest := (l :: uses).filter fun i => i != j
  have legal := tree.inputs root
  obtain ⟨w,valid,ext,values,keys⟩ := supply_inputs (uses := rest) setup root.definition
    (fun i hi => legal i (List.mem_filter.mp hi).1) assign
  have given : ∀ i ∈ l :: uses, i ≠ j → w.req [.label i] = some (assign i) :=
    fun i hi ne => values i (List.mem_filter.mpr ⟨hi,by simp [ne]⟩)
  have missing : w.req [.label j] = none := by
    by_contra present
    obtain ⟨i,hi,eq⟩ := keys _ present
    cases eq
    simpa using (List.mem_filter.mp hi).2
  obtain ⟨n,member,input,scalar⟩ := legal j used
  have wp : w.prog = c.prog := ext.1
  obtain ⟨t,approved,later,provided,_⟩ := supply_root valid
    (by rw [wp]; exact root.definition) member input scalar missing (assign j)
  have ct := ext.trans later
  have filled : ∀ i ∈ l :: uses, t.req [.label i] = some (assign i) := by
    intro i hi
    by_cases eq : i = j
    · exact eq.symm ▸ provided
    exact later.2.2.2.1 _ _ (given i hi eq)
  have success := tree.success root assigned target approved ct
    (fun i hi => filled i (List.mem_cons_of_mem _ hi))
  obtain ⟨es,law⟩ := valid.structural.total
  obtain ⟨e,he,loc⟩ := root_entry target wp law
  refine ⟨w,es,ext,valid,law,missing,?_,t,later,
    ⟨approved,later.1,later.2.1,later.2.2.1,success.2.2.2.2⟩,
    fun u wu _ ok => tree.required_after root assigned force used ext given wu ok⟩
  obtain ⟨ts,total,x,hx,pos,y,value⟩ := success.2.2.2.2
  change x.outcome = .val y at value
  have pending : e.outcome.HasPresent := by
    apply e.outcome.hasPresent_iff_not_allFinal.mpr
    intro final
    have result := (stabilityTotalExact w t A es ts valid approved law total later e he x hx
      (loc.trans pos.symm) final).symm.trans value
    exact tree.required_after root assigned force used ext given (QueryTheorems.extends_refl w)
      ⟨valid,rfl,rfl,rfl,es,law,e,he,loc,y,result⟩ missing
  obtain ⟨s,source,present⟩ := pending
  obtain ⟨k,key,need⟩ := source_coverage w w A es valid valid law
    (QueryTheorems.extends_refl _) e he s source present
  obtain ⟨Φ,i,_,_,matched,absent,_⟩ := need
  refine ⟨e,he,loc,s,source,present,?_⟩
  suffices eq : k = [.label j] by rw [← eq]; exact key
  by_contra ne
  have excluded := tree.exclude (A := A) (out := out) root matched (by
    rintro a ha rfl
    have supplied := given a (List.mem_cons_of_mem _ ha) (by intro eq; exact ne (by rw [eq]))
    cases supplied.symm.trans absent)
  have reject : SplitExclusion c.empty A (guardPlace c l) (.decision b) k
      ⟨c.rootInstance.frame out,expr⟩ :=
    excluded.pull rfl rfl (fun _ h => ⟨k,matched,h⟩)
  have before := Memo.ofEntries_of_mem law.1.1 he
  have after := Memo.ofEntries_of_mem total.1.1 hx
  rw [loc] at before
  rw [pos,value] at after
  exact reject.reject setup valid approved law total ext later
    (root.result total ct.1 ((filled l List.mem_cons_self).trans (congrArg some assigned)))
    present key _ _ before source after

end Lemma.Ir
