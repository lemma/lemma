module
public import Proofs.Query.GuardedTree

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {D : Definition} {l out j : Nat} {m : MemberDecl}
  {expr : Expr} {uses : List Nat} {v : Value} {A : Annotations}
  {es : List Entry} {b : Bool} {assign : Nat → ReqVal}

/-- Every total answer contains the declared input. A supplied
Boolean fixes its outcome consistently across every reference. -/
theorem RootGuard.result (root : RootGuard c D l m) (law : TotalLaw t es)
    (prog : t.prog = c.prog) (supplied : t.req [.label l] = some (.bool b)) :
    GuardResult.classify (Memo.ofEntries es (guardPlace c l)) = .decision b := by
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [prog]; exact root.definition
  obtain ⟨mem,label⟩ := member_mem_label root.member
  have target : t.RootPlace ⟨t.rootInstance.frame l,m.expr⟩ :=
    ⟨D,m,defn,mem,by rw [label]⟩
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root target)
  have read := Memo.ofEntries_of_mem law.1.1 he
  rw [loc,root.input] at read
  obtain ⟨rs,step⟩ := memo_step law read
  have applied : Step t (Memo.ofEntries es) ⟨t.rootInstance.frame l,.given l none⟩ []
      (.val (.bool b)) :=
    .givenSupplied rfl defn root.member supplied (by rw [root.boolean]; exact .bool)
  have value := (step.det (fun _ _ _ a d => Option.some.inj (a.symm.trans d)) applied).2
  have frame : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [prog]
  rw [guardPlace,frame,read,value]
  rfl

theorem GuardedTree.evaluation (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) (assigned : assign l = .bool b)
    (law : TotalLaw t es) (hp : t.prog = c.prog) (hd : t.δ = c.δ)
    (supplied : ∀ i ∈ uses, t.req [.label i] = some (assign i)) :
    ∀ owner o, Memo.ofEntries es ⟨t.rootInstance.frame owner,expr⟩ = some o → o = .val v := by
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [hp]; exact root.definition
  induction tree with
  | literal =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    exact (step.det (fun _ _ _ a d => Option.some.inj (a.symm.trans d)) .number).2
  | numeric member input ty val fits =>
    intro owner o read
    apply read_root_rule law.1 defn member (rs := []) _ read
    rw [input]
    exact .givenSupplied rfl defn member ((supplied _ List.mem_cons_self).trans
      (congrArg some val)) (by rw [ty]; exact .num fits)
  | boolean member input ty val =>
    intro owner o read
    exact read_root_boolean law.1 defn member input ty
      ((supplied _ List.mem_cons_self).trans (congrArg some val)) read
  | reference member _ ih =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | «name» d hm lookup =>
      change t.prog.definitions[t.prog.root]? = _ at d
      rw [defn] at d
      cases d
      rw [member] at hm
      cases hm
      exact ih supplied _ _ lookup
  | choice _ ih =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    have test := fun u (h : Memo.ofEntries es ⟨t.rootInstance.frame owner,.name l⟩ = some u) =>
      read_root_boolean law.1 defn root.member root.input root.boolean
        ((supplied _ List.mem_cons_self).trans (congrArg some assigned)) h
    have tail := ih (fun i hi => supplied i (List.mem_cons_of_mem _ hi))
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue cond arm => cases test _ cond; exact tail _ _ arm
      | isFalse cond rest =>
        cases test _ cond
        cases rest with
        | default arm => exact tail _ _ arm
      | other cond no => exact absurd (test _ cond) (no _)
  | binary _ _ total left right =>
    intro owner o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | prim gets applied =>
      cases gets with
      | cons a rest =>
        cases rest with
        | cons d tail =>
          cases tail
          rw [left (fun i hi => supplied i (List.mem_append_left _ hi)) _ _ a,
            right (fun i hi => supplied i (List.mem_append_right _ hi)) _ _ d] at applied
          simp [strict,Outcome.IsVal,Outcome.value?,primOut,hd,total] at applied
          exact applied.symm

def RootInput (D : Definition) (i : Nat) : Prop :=
  ∃ n, D.member i = some n ∧ n.expr = .given i none ∧ n.ty.Suppliable

theorem GuardedTree.inputs (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) : ∀ i ∈ l :: uses, RootInput D i := by
  have guard : RootInput D l :=
    ⟨m,root.member,root.input,by rw [root.boolean]; trivial⟩
  suffices h : ∀ i ∈ uses, RootInput D i by
    rintro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact guard
    · exact h i mem
  induction tree with
  | literal => simp
  | numeric member input ty | boolean member input ty =>
    intro i hi
    cases List.mem_singleton.mp hi
    exact ⟨_,member,input,by rw [ty]; trivial⟩
  | reference _ _ ih => exact ih
  | choice _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact guard
    · exact ih i mem
  | binary _ _ _ left right =>
    intro i hi
    exact (List.mem_append.mp hi).elim (left i) (right i)

/-- Build a request with exactly the listed inputs. The order and
multiplicity of reads are immaterial to the resulting assignment. -/
theorem supply_inputs (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (legal : ∀ i ∈ uses, RootInput D i) (assign : Nat → ReqVal) :
    ∃ t, Setup t A ∧ Extends c.empty t ∧
      (∀ i ∈ uses, t.req [.label i] = some (assign i)) ∧
      ∀ k, t.req k ≠ none → ∃ i ∈ uses, k = [.label i] := by
  induction uses with
  | nil => exact ⟨c.empty,setup,QueryTheorems.extends_refl _,by simp,fun _ h => absurd rfl h⟩
  | cons i is ih =>
    obtain ⟨w,valid,ext,values,keys⟩ := ih (fun j hj => legal j (List.mem_cons_of_mem _ hj))
    by_cases old : i ∈ is
    · exact ⟨w,valid,ext,fun j hj => values j (by
        rcases List.mem_cons.mp hj with rfl | mem <;> assumption),
        fun k h => (keys k h).imp (fun _ hit => ⟨List.mem_cons_of_mem _ hit.1,hit.2⟩)⟩
    have absent : w.req [.label i] = none := by
      by_contra present
      obtain ⟨j,hj,eq⟩ := keys _ present
      cases eq
      exact old hj
    obtain ⟨n,member,input,scalar⟩ := legal i List.mem_cons_self
    have hp : w.prog = c.prog := ext.1
    obtain ⟨t,approved,later,assigned,added⟩ := supply_root valid
      (by rw [hp]; exact definition) member input scalar absent (assign i)
    refine ⟨t,approved,ext.trans later,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact assigned
      · exact later.2.2.2.1 _ _ (values j mem)
    · intro k h
      rcases added _ h with prev | eq
      · exact (keys k prev).imp (fun _ hit => ⟨List.mem_cons_of_mem _ hit.1,hit.2⟩)
      · exact ⟨i,List.mem_cons_self,eq⟩

end Lemma.Ir
