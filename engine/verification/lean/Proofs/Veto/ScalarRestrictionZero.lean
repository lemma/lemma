module
public import Proofs.Veto.ScalarRestrictionDemand

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

open QueryDepthW.Rank ScalarRoutes

variable {c : Ctx} {A : Annotations} {D : Definition} {owner l i goal : Nat}
  {m n : MemberDecl} {ty : Ty}

/-- A supplied numeric member is available through every reference,
even when the current request has not selected the referencing arm. -/
theorem Fixed.numeric {q : ℚ} (setup : Setup c A)
    (defn : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (value : c.req [.label i] = some (.num q))
    (fits : Fits q) : Fixed c ⟨c.rootInstance.frame owner,.name i⟩ (.val (.num q)) := by
  obtain ⟨es,law⟩ := setup.structural.total
  obtain ⟨mem,label⟩ := member_mem_label member
  have place : c.RootPlace ⟨c.rootInstance.frame i,n.expr⟩ :=
    ⟨D,n,defn,mem,by rw [label]⟩
  obtain ⟨e,he,loc⟩ := law.2.1 _ (.root place)
  have memo := Memo.ofEntries_of_mem law.1.1 he
  rw [loc] at memo
  obtain ⟨_,step⟩ := memo_step law memo
  have actual : Step c (Memo.ofEntries es) ⟨c.rootInstance.frame i,n.expr⟩ [] (.val (.num q)) := by
    rw [input]
    exact .givenSupplied rfl defn member value (by rw [number]; exact .num fits)
  have eq := (step.det (fun _ _ _ a d => Option.some.inj (a.symm.trans d)) actual).2
  have done : e.outcome.AllFinal := by rw [eq]; intro _ h; cases h
  have fixed := Fixed.recorded law he done
  rw [loc,eq] at fixed
  exact .reference defn member fixed

theorem Blocked.zero {Φ : Frame} {x : Expr} (zero : Fixed c ⟨Φ,x⟩ (.val (.num 0))) :
    Blocked c ⟨Φ,.prim .div [.number 1,x]⟩ := by
  have fail : Op.apply c.δ .div [.num 1,.num 0] = some (.error .divisionByZero) := by
    change some (divided .num (0 - 0) (1 / 0) 0) = _
    simp [divided]
  let args : List (Expr × Value) := [(.number 1,.num 1),(x,.num 0)]
  have values : ∀ a ∈ args, Fixed c ⟨Φ,a.1⟩ (.val a.2) := by
    intro a h
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact .number
    · exact zero
  have applied : primOut c Φ .div (args.map Prod.snd) =
      some (c.raise Φ (Cause.divisionByZero.requirement .div [.num 1,.num 0])) := by
    simp [primOut,args,fail]
  exact .failure (.primitive values applied) (RKR.raise_noValue _ _ _)

private theorem open_input (defn : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member i = some n) (input : n.expr = .given i none) :
    WideCan c A ⟨c.rootInstance.frame owner,.name i⟩ := by
  apply CanValueFor.name
  intro d m hd hm
  change c.prog.definitions[c.prog.root]? = _ at hd
  rw [defn] at hd
  cases hd
  rw [member] at hm
  cases hm
  rw [input]
  exact .given (by intro _ _ h; cases h)

private theorem wide_guard (root : RootGuard c D l m)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (src : SourceDemand c A ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩ [.label l]) :
    WideDemand c A ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩ [.label l] := by
  let Φ := c.rootInstance.frame owner
  have test : WideCan c A ⟨Φ,.name l⟩ := open_input root.definition root.member root.input
  have div : WideCan c A ⟨Φ,.prim .div [.number 1,.name i]⟩ := by
    refine .strict trivial ?_
    intro x h
    simp [Expr.strictParts] at h
    rcases h with rfl | rfl
    · exact .strict trivial (by simp [Expr.strictParts,Expr.bodyOp?])
    · exact open_input root.definition member input
  refine ⟨src,.choose (.rest test (.default div)),?_⟩
  intro single
  obtain ⟨Ψ,j,path,rest⟩ := src
  rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
  · cases eq
  refine ⟨ρ,edge,?_,Ψ,j,tail,rest⟩
  rcases singleton_choice_read edge with rfl | rfl | rfl
  · exact test
  · have tree : InspectionTree D (.violate goal [] ty) [] :=
      .stated (parts := fun _ => []) (by simp)
    obtain ⟨_,bad,_⟩ := tree.source (A := A) (out := owner) root.definition ⟨Ψ,j,tail,rest⟩
    cases bad
  · exact div

/-- On the supplied zero case the old analyses keep the condition.
Both restrictions remove it from value demand. Its source is still
needed for explanation and the guard remains globally mandatory. -/
theorem supplied_zero_restricted
    (setup : Setup c A) (empty : Setup c.empty A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩)
    (guards : Set Place) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩
    Blocked c π ∧ NoCompletion c A π ∧
    PathDemand c A π guards [.label l] ∧ WideDemand c A π [.label l] ∧
    SourceDemand c A π [.label l] ∧ SemanticRequired c A π [.label l] ∧
    ∀ k, ¬ SemanticOpen c A π k ∧ ¬ restrict WideDemand c A π k ∧
      ¬ restrict (fun w B ρ => PathDemand w B ρ guards) c A π k := by
  intro π
  obtain ⟨_,path,_,irrelevant⟩ := supplied_zero_boundary setup empty root missing member input
    number zero target guards
  have fits : Fits 0 := ⟨by simp, by simpa using Hnf.fits_one.2⟩
  have fixed := Fixed.numeric (owner := owner) setup root.definition member input number zero fits
  have blocked : Blocked c π := by
    refine .alternatives (.zero fixed) ?_
    intro a h
    cases List.mem_singleton.mp h
    exact .stated
  have required : RequiredByForm c A π [.label l] := by
    refine .choose (.cond (.name root.definition root.member ?_))
    rw [root.input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  exact ⟨blocked,blocked.no_completion setup,path,wide_guard root member input path.source,
    path.source,required.required,fun k =>
    ⟨irrelevant k,fun h => h.2 blocked,fun h => h.2 blocked⟩⟩

end Lemma.Ir.ScalarRestriction
