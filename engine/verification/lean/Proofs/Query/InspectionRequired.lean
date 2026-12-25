module
public import Specification.Ir.InspectionRequired
public import Proofs.Query.RecoveryDemand
public import Proofs.Query.SplitGuards

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {Φ : Frame} {e x : Expr}
  {es : List Entry} {k : Key} {π : Place} {rs : List Place} {o : Outcome} {M : Memo}

theorem memo_step {o : Outcome} (law : TotalLaw c es)
    (read : Memo.ofEntries es π = some o) :
    ∃ rs, Step c (Memo.ofEntries es) π rs o := by
  obtain ⟨i,e,hi,place,result⟩ := RKA.entry_of_memo read
  rw [← place,← result]
  exact ⟨_,step_full law.1 hi⟩

theorem Step.strictRead (step : Step c M ⟨Φ,e⟩ rs o) (part : x ∈ e.strictParts) :
    (⟨Φ,x⟩ : Place) ∈ rs := by
  cases step <;> simp [Expr.strictParts,Expr.bodyOp?] at part
  all_goals first
    | subst x; exact List.mem_cons_self
    | rcases part with rfl | rfl <;> simp
    | exact List.mem_map.mpr ⟨_,part,rfl⟩
    | simpa using part
    | obtain ⟨a,b,d,mem⟩ := part; exact List.mem_append_left _ (List.mem_map.mpr ⟨(x,a,b,d),mem,rfl⟩)

theorem Step.strictPresent (step : Step c M ⟨Φ,e⟩ rs o) (part : x ∈ e.strictParts)
    (missing : ∀ a, M ⟨Φ,x⟩ = some a → a.HasPresent) : o.HasPresent := by
  have read := step.strictRead part
  obtain ⟨a,hit⟩ := step.defd _ read
  obtain ⟨s,mem,present⟩ := missing a hit
  have ordinary : ∀ y, (⟨Φ,e⟩ : Place).expr ≠ .isVeto y := by
    intro y eq
    change e = _ at eq
    subst e
    simp [Expr.strictParts,Expr.bodyOp?] at part
  rcases step.keeps ⟨_,read,a,hit,mem⟩ ordinary with kept | ⟨b,_,_,value⟩
  · exact ⟨s,kept,present⟩
  · refine (step.strictPart part ?_ _ value).elim
    intro a found v val
    have pending := missing a found
    simp [val,Outcome.HasPresent,Outcome.sources] at pending

theorem InspectionRequired.present (required : InspectionRequired c.prog π k)
    (law : TotalLaw t es) (prog : t.prog = c.prog) (missing : t.req k = none) :
    ∀ o, Memo.ofEntries es π = some o → o.HasPresent := by
  induction required with
  | given free =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    have eq := (step.det (fun _ _ _ l r => Option.some.inj (l.symm.trans r))
      (.givenPresent free missing)).2
    rw [eq]
    exact ⟨_,List.mem_cons_self,rfl⟩
  | «name» definition member _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | «name» d m lookup =>
      rw [prog,definition] at d
      cases d
      rw [member] at m
      cases m
      exact ih missing _ lookup
  | strict part _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    exact step.strictPresent part (ih missing)
  | stated part _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | violate gets applied =>
      obtain ⟨v,mem,hit⟩ := gets.mem_some (List.mem_map.mpr ⟨_,part,rfl⟩)
      obtain ⟨s,source,present⟩ := ih missing v hit
      exact ⟨s,strict_final ⟨v,mem,source⟩ applied,present⟩
  | inspect _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    obtain ⟨_,v,hit,decision⟩ := step.inspection
    obtain ⟨s,source,present⟩ := ih missing v hit
    rw [decision]
    exact ⟨s,(Outcome.inspectVeto_present present).mpr source,present⟩
  | bound binding _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | givenBound b force =>
      rw [binding] at b
      cases b
      cases force with
      | pending hit => exact ih missing _ hit
    | givenSupplied b | givenFallback b | givenPresent b => rw [binding] at b; cases b
  | binder binding _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | binder b force =>
      rw [binding] at b
      cases b
      cases force with
      | pending hit => exact ih missing _ hit

theorem InspectionRequired.required (required : InspectionRequired c.prog π k) :
    RequiredInput (SuccessfulAfter Outcome.inspectVeto c A π) k := by
  rintro w ⟨_,prog,_,_,entries,total,a,mem,place,value⟩ absent
  have found := Memo.ofEntries_of_mem total.1.1 mem
  rw [place] at found
  exact (a.outcome.hasPresent_iff_not_allFinal.mp (required.present total prog absent _ found))
    (a.outcome.inspectVeto_value.mp value)

end Lemma.Ir
