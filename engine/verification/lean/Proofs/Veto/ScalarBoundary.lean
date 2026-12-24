module
public import Proofs.Veto.ScalarChoice

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

open QueryDepthW.Rank

variable {c : Ctx} {A : Annotations} {D : Definition} {owner l i : Nat}
  {m n : MemberDecl} {ty : Ty} {x y : Expr} {guards : Set Place}

/-- The current source for an unanswered guard is the guard itself.
No information about the values supplied for the arms is needed. -/
private theorem pending_guard (setup : Setup c A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩) :
    let Φ := c.rootInstance.frame owner
    SourceDemand c A ⟨Φ,.choose x [(.name l,y)] ty⟩ [.label l] ∧
    SourceDemand c A ⟨Φ,.name l⟩ [.label l] := by
  intro Φ
  obtain ⟨es,law⟩ := setup.structural.total
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root target)
  have memo := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at memo
  have source : ∀ {π o}, Memo.ofEntries es π = some o → Missing l o →
      SourceDemand c A π [.label l] := by
    rintro π o read ⟨s,mem,present,key⟩
    obtain ⟨_,f,get,place,out⟩ := RKA.entry_of_memo read
    rw [← out] at mem
    obtain ⟨k,eq,h⟩ := source_coverage c c A es setup setup law
      (QueryTheorems.extends_refl c) f (List.mem_of_getElem? get) s mem present
    cases Option.some.inj (eq.symm.trans key)
    exact place ▸ h
  refine ⟨source memo (choice_missing root setup law rfl missing memo),?_⟩
  have test : ∀ o, Memo.ofEntries es ⟨Φ,.name l⟩ = some o → SourceDemand c A ⟨Φ,.name l⟩ [.label l] := by
    intro o read
    have tree := GuardedTree.boolean (c := c) (l := l) (b := true)
      (assign := fun _ => .bool true) root.member root.input root.boolean rfl
    exact source read (fixed_missing tree root rfl setup law rfl missing List.mem_cons_self
      (by simp) read)
  obtain ⟨_,step⟩ := memo_step law memo
  cases step with
  | choose sel =>
    rw [List.reverse_singleton] at sel
    cases sel with
    | isTrue cond _ | isFalse cond _ | other cond _ => exact test _ cond

/-- A guard needed at empty input survives every independent exclusion
pass while it is missing, even if supplies have made both arms fail. -/
theorem retained_guard (setup : Setup c A) (empty : Setup c.empty A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩)
    (prior : SemanticNeeded c.empty A
      ⟨c.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩ [.label l]) :
    RefinedNeeded c A ⟨c.rootInstance.frame owner,.choose x [(.name l,y)] ty⟩ guards [.label l] := by
  obtain ⟨src,test⟩ := pending_guard setup root missing target
  have needed := (conditional_bounds empty guards).1 prior
  refine ⟨⟨src,needed.1.2.1,?_⟩,?_⟩
  · intro Φ d cond body t eq
    cases eq
    exact .inl test
  · intro g hg
    obtain ⟨r,keep⟩ := needed.2 g hg
    refine ⟨r,?_⟩
    intro exclude
    cases exclude with
    | absent h => exact h src
    | blocked h => exact keep (.blocked h)
    | branch h => exact h test

private theorem neither_arm {Φ : Frame} {test : Expr}
    (left : NoCompletion c A ⟨Φ,x⟩) (right : NoCompletion c A ⟨Φ,y⟩) :
    NoCompletion c A ⟨Φ,.choose x [(test,y)] ty⟩ := by
  rintro t ext ⟨setup,_,_,_,es,law,e,he,loc,v,value⟩
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp he
  have step := law.1.2 j e get
  rw [loc] at step
  generalize e.reads = reads at step
  cases step with
  | choose h =>
    rw [List.reverse_singleton] at h
    cases h with
    | isTrue _ read => exact right.read ext setup law read v value
    | isFalse _ rest =>
      cases rest with
      | default read => exact left.read ext setup law read v value
    | other _ no => exact no v value

private theorem zero_divisor (defn : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0)) :
    NoCompletion c A ⟨c.rootInstance.frame owner,.prim .div [.number 1,.name i]⟩ := by
  rintro t ext ⟨_,_,_,_,es,law,e,he,loc,v,value⟩
  have definition : t.prog.definitions[t.prog.root]? = some D := by rw [ext.1]; exact defn
  have memo := Memo.ofEntries_of_mem law.1.1 he
  have same : c.rootInstance = t.rootInstance := by unfold Ctx.rootInstance; rw [ext.1]
  rw [loc,same] at memo
  obtain ⟨_,step⟩ := memo_step law memo
  cases step with
  | prim gets applied =>
    cases gets with
    | cons left rest =>
      cases rest with
      | cons right tail =>
        cases tail
        obtain ⟨_,literal⟩ := memo_step law left
        have one := (literal.det (fun _ _ _ a d => Option.some.inj (a.symm.trans d)) .number).2
        have fits : Fits 0 := ⟨by simp, by simpa using Hnf.fits_one.2⟩
        have rule : Step t (Memo.ofEntries es) ⟨t.rootInstance.frame i,n.expr⟩ [] (.val (.num 0)) := by
          rw [input]
          exact .givenSupplied rfl definition member (ext.2.2.2.1 _ _ zero)
            (by rw [number]; exact .num fits)
        have actual := read_root_rule law.1 definition member rule right
        change e.outcome = .val v at value
        rw [one,actual,value] at applied
        have fail : Op.apply t.δ .div [.num 1,.num 0] = some (.error .divisionByZero) := by
          change some (divided .num (0 - 0) (1 / 0) 0) = _
          simp [divided]
        simp [strict,Outcome.IsVal,Outcome.value?,primOut,fail,Ctx.raise] at applied

/-- A concrete boundary of global path selection. For a missing guard,
a supplied zero rules out the division arm. The alternative is a stated
failure. The independent passes retain the guard, although no request
extending these supplies can give the conditional a value. -/
theorem supplied_zero_boundary {goal : Nat}
    (setup : Setup c A) (empty : Setup c.empty A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩)
    (guards : Set Place) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩
    RefinedNeeded c A π guards [.label l] ∧ PathDemand c A π guards [.label l] ∧
      NoCompletion c A π ∧ ∀ k, ¬ SemanticNeeded c A π k := by
  intro π
  have different : i ≠ l := by
    rintro rfl
    cases missing.symm.trans zero
  let assign := fun j => if j = l then ReqVal.bool false else .num 1
  have assigned : assign l = .bool false := by simp [assign]
  have ok : Op.apply c.δ .div [.num 1,.num 1] = some (.ok (.num 1)) := by
    change some (divided .num (0 - 0) (1 / 1) 1) = _
    simp [divided,exact,make,Hnf.fits_one]
  have route : GuardedTree c D l false assign π.expr [l,i] (.num 1) :=
    .choice (.binary (xs := []) (ys := [i]) (.literal 1)
      (.numeric member input number (by simp [assign,different]) Hnf.fits_one) ok)
  have prior := (Realizes.fixed root assigned route).relevant empty root.definition target
    (k := [.label l]) ⟨l,List.mem_cons_self,rfl⟩
  have keep := retained_guard (guards := guards) setup empty root missing target prior
  have blocked : NoCompletion c A π :=
    neither_arm (zero_divisor root.definition member input number zero) .stated
  refine ⟨keep,keep.region.path,blocked,?_⟩
  rintro k ⟨r,_,ext,_,_,_,_,t,later,success,_⟩
  exact blocked.extends_to ext t later success

end Lemma.Ir.ScalarRoutes
