module
public import Proofs.Query.GuardedExact
public import Proofs.Query.InspectionExact

/-! A selected scalar path has two tests. Supplying its inputs produces
a value. Omitting any one of them records that exact missing source,
including when it controls a nested choice. -/

@[expose] public section

namespace Lemma.Ir

namespace ScalarRoutes

open QueryDepthW.Rank

variable {c t : Ctx} {D : Definition} {i j l owner : Nat} {m : MemberDecl}
  {A : Annotations} {x y : Expr} {ty : Ty} {o : Outcome} {v : Value}
  {uses : List Nat} {assign : Nat → ReqVal} {b : Bool} {es : List Entry}

/-- A missing scalar, identified by its complete request key. -/
def Missing (i : Nat) (o : Outcome) : Prop :=
  ∃ s ∈ o.sources, s.requirement = .present ∧ s.keyOf = some [.label i]

theorem Missing.strict {os : List Outcome} {f : List Value → Option Outcome} {r : Outcome}
    (missing : Missing i o) (read : o ∈ os) (step : strict os f = some r) : Missing i r := by
  obtain ⟨s,source,rest⟩ := missing
  exact ⟨s,strict_final ⟨o,read,source⟩ step,rest⟩

private theorem input_missing (setup : Setup t A) (law : TotalLaw t es)
    (defn : t.prog.definitions[t.prog.root]? = some D)
    (member : D.member i = some m) (input : m.expr = .given i none)
    (absent : t.req [.label i] = none)
    (read : Memo.ofEntries es ⟨t.rootInstance.frame owner,.name i⟩ = some o) :
    Missing i o := by
  have rule : Step t (Memo.ofEntries es) ⟨t.rootInstance.frame i,m.expr⟩ []
      (t.raise (t.rootInstance.frame i) .present) := by
    rw [input]
    exact .givenPresent rfl absent
  rw [read_root_rule law.1 defn member rule read]
  have legal := (setup.definitionOk defn).2.1 m (member_mem_label member).1
  have about := legal.2.2.2.2.2.2.2.2.1 (by rw [input]; trivial)
  have correct : t.about (t.rootInstance.frame i) = some i := by
    unfold Ctx.about
    change (t.prog.definitions[t.prog.root]?.bind fun D => (D.member i).map (·.about)) = _
    rw [defn,Option.bind_some,member,Option.map_some,about,(member_mem_label member).2]
  refine ⟨_,List.mem_cons_self,rfl,?_⟩
  simp [Source.keyOf,Ctx.subject,correct]
  rfl

theorem named_read (law : TotalLaw t es)
    (defn : t.prog.definitions[t.prog.root]? = some D) (member : D.member i = some m)
    (read : Memo.ofEntries es ⟨t.rootInstance.frame owner,.name i⟩ = some o) :
    Memo.ofEntries es ⟨t.rootInstance.frame i,m.expr⟩ = some o := by
  obtain ⟨rs,step⟩ := memo_step law read
  cases step with
  | «name» d hm lookup =>
    change t.prog.definitions[t.prog.root]? = _ at d
    rw [defn] at d
    cases d
    rw [member] at hm
    cases hm
    exact lookup

theorem selected_read (root : RootGuard c D l m) (law : TotalLaw t es)
    (prog : t.prog = c.prog) (supplied : t.req [.label l] = some (.bool b))
    (read : Memo.ofEntries es ⟨t.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩ = some o) :
    Memo.ofEntries es ⟨t.rootInstance.frame owner,if b then y else x⟩ = some o := by
  obtain ⟨_,a,hit,loc,out⟩ := RKA.entry_of_memo read
  rw [← out]
  exact read_root_choice (c := t) law rfl (by rw [prog]; exact root.definition)
    root.member root.input root.boolean supplied (List.mem_of_getElem? hit) loc

theorem choice_missing (root : RootGuard c D l m) (setup : Setup t A)
    (law : TotalLaw t es) (prog : t.prog = c.prog) (missing : t.req [.label l] = none)
    (read : Memo.ofEntries es ⟨t.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩ = some o) :
    Missing l o := by
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [prog]; exact root.definition
  obtain ⟨rs,step⟩ := memo_step law read
  cases step with
  | choose selection =>
    rw [List.reverse_singleton] at selection
    cases selection with
    | isTrue cond _ | isFalse cond _ =>
      obtain ⟨_,bad,_⟩ := input_missing setup law defn root.member root.input missing cond
      cases bad
    | other cond _ => exact input_missing setup law defn root.member root.input missing cond

theorem fixed_missing (tree : GuardedTree c D l b assign x uses v)
    (root : RootGuard c D l m) (assigned : assign l = .bool b)
    (setup : Setup t A) (law : TotalLaw t es) (prog : t.prog = c.prog)
    (missing : t.req [.label j] = none) (used : j ∈ uses)
    (others : ∀ i ∈ uses, i ≠ j → t.req [.label i] = some (assign i))
    (read : Memo.ofEntries es ⟨t.rootInstance.frame owner,x⟩ = some o) :
    Missing j o := by
  have defn : t.prog.definitions[t.prog.root]? = some D := by rw [prog]; exact root.definition
  induction tree generalizing owner o with
  | literal => cases used
  | numeric member input | boolean member input =>
    cases List.mem_singleton.mp used
    exact input_missing setup law defn member input missing read
  | reference member _ ih => exact ih used others (named_read law defn member read)
  | choice _ ih =>
    by_cases same : l = j
    · subst j
      exact choice_missing root setup law prog missing read
    have value := (others l List.mem_cons_self same).trans (congrArg some assigned)
    exact ih ((List.mem_cons.mp used).resolve_left (Ne.symm same))
      (fun i hi => others i (List.mem_cons_of_mem _ hi)) (selected_read root law prog value read)
  | binary _ _ _ left right =>
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | prim gets applied =>
      cases gets with
      | cons a rest =>
        cases rest with
        | cons d tail =>
          cases tail
          rcases List.mem_append.mp used with h | h
          · exact (left h (fun i hi => others i (List.mem_append_left _ hi)) a).strict
              List.mem_cons_self applied
          · exact (right h (fun i hi => others i (List.mem_append_right _ hi)) d).strict
              (by simp) applied

end ScalarRoutes
end Lemma.Ir
