module
public import Proofs.Query.SplitBounds
public import Proofs.Query.SplitGuards
public import Proofs.Query.InspectionRequired

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {r : GuardResult} {es : List Entry}

theorem SplitRequired.noValue (required : SplitRequired c A g r π k)
    (valid : Setup t A) (law : TotalLaw t es)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (fixed : GuardResult.classify (Memo.ofEntries es g) = r)
    (absent : t.req k = none) :
    ∀ o, Memo.ofEntries es π = some o → o.NoValue := by
  induction required with
  | base h =>
    intro o read
    obtain ⟨i,e,hi,place,result⟩ := RKA.entry_of_memo read
    rw [← result]
    exact unavoidable c t A es valid law hp hd ha e (List.mem_of_getElem? hi)
      _ (place.symm ▸ h) absent
  | strict part _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    exact step.strictPart part (ih absent)
  | «name» definition member _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | «name» d m lookup =>
      rw [hp,definition] at d
      cases d
      rw [member] at m
      cases m
      exact ih absent _ lookup
  | inspect pending =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    obtain ⟨_,operand,hit,decision⟩ := step.inspection
    have source := pending.present law hp absent _ hit
    intro v eq
    exact (operand.hasPresent_iff_not_allFinal.mp source)
      (operand.inspectVeto_value.mp ⟨v,decision.symm.trans eq⟩)
  | guard _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue cond | isFalse cond => exact (ih absent _ cond _ rfl).elim
      | other _ failed => exact failed
  | ways _ _ yes no =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue _ arm => exact yes absent _ arm
      | isFalse _ rest =>
        cases rest with
        | default arm => exact no absent _ arm
      | other _ failed => exact failed
  | branch guard _ _ yes no =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    rw [← hp] at guard
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue cond arm =>
        rw [guard.read law.1 cond] at fixed
        exact yes fixed.symm absent _ arm
      | isFalse cond rest =>
        rw [guard.read law.1 cond] at fixed
        cases rest with
        | default arm => exact no fixed.symm absent _ arm
      | other _ failed => exact failed

theorem SplitRequired.required (h : SplitRequired c A g r π k) :
    RequiredInput (fun t => SuccessfulInput c A π t ∧ GuardResult.atRequest g t r) k := by
  rintro t ⟨⟨valid,hp,hd,ha,entries,total,e,he,loc,v,value⟩,result⟩ absent
  have fixed := GuardResult.unique (a := GuardResult.classify (Memo.ofEntries entries g))
    ⟨entries,total,rfl⟩ result
  have read := Memo.ofEntries_of_mem total.1.1 he
  rw [loc] at read
  exact h.noValue valid total hp hd ha fixed absent _ read v value

theorem QuerySplit.unavoidable_of_splitRequired {s : QuerySplit}
    (localProof : ∀ guard ∈ s.conditions, ∀ result key, s.required guard result key →
      SplitRequired c A guard result π key) : s.Unavoidable id c A π :=
  fun guard member result key required =>
    (localProof guard member result key required).required

/-- Two strict operands need the same input on opposite decisions.
Neither alternative alone makes it mandatory, yet every successful
evaluation of the enclosing expression must supply it. -/
theorem complementary_branches {Φ : Frame} {test x y z op : Expr} {ty : Ty}
    (left : Expr.choose x [(test,y)] ty ∈ op.strictParts)
    (right : Expr.choose z [(test,x)] ty ∈ op.strictParts)
    (required : RequiredByForm c A ⟨Φ,x⟩ k) :
    (∀ result, SplitRequired c A ⟨Φ,test⟩ result ⟨Φ,op⟩ k) ∧
    SemanticRequired c A ⟨Φ,op⟩ k := by
  have all : ∀ result, SplitRequired c A ⟨Φ,test⟩ result ⟨Φ,op⟩ k := by
    intro result
    by_cases trueArm : result = .decision true
    · exact .strict right (.branch .here (fun _ => .base required)
        (fun h => by cases trueArm.symm.trans h))
    · exact .strict left (.branch .here (fun h => absurd h trueArm) (fun _ => .base required))
  refine ⟨all,?_⟩
  intro w success
  obtain ⟨entries,total,_⟩ := success.2.2.2.2
  exact (all _).required w ⟨success,entries,total,rfl⟩

end Lemma.Ir
