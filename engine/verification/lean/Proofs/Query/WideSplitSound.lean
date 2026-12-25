module
public import Proofs.Query.WideSplit
public import Proofs.Query.DecisionPasses
public import Proofs.Query.SplitRequired

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {π g : Place} {seed : Place → Prop}
  {r : GuardResult} {es : List Entry}

/-- A split only needs the seed exclusion for the particular run whose
guard result is fixed. Other runs can take different arms. -/
theorem SplitBlocked.noValue {P : Program} (block : SplitBlocked P seed g r π)
    (law : TotalLaw t es) (hp : t.prog = P)
    (fixed : GuardResult.classify (Memo.ofEntries es g) = r)
    (fail : ∀ y, seed y → ∀ o, Memo.ofEntries es y = some o → o.NoValue) :
    ∀ o, Memo.ofEntries es π = some o → o.NoValue := by
  induction block with
  | base h => exact fail _ h
  | strict part _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    exact step.strictPart part ih
  | «name» definition member _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | «name» d m lookup =>
      rw [hp,definition] at d
      cases d
      rw [member] at m
      cases m
      exact ih _ lookup
  | guard _ ih =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue cond | isFalse cond => exact (ih _ cond _ rfl).elim
      | other _ failed => exact failed
  | ways _ _ yes no =>
    intro o read
    obtain ⟨rs,step⟩ := memo_step law read
    cases step with
    | choose selection =>
      rw [List.reverse_singleton] at selection
      cases selection with
      | isTrue _ arm => exact yes _ arm
      | isFalse _ rest =>
        cases rest with
        | default arm => exact no _ arm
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
        exact yes fixed.symm _ arm
      | isFalse cond rest =>
        rw [guard.read law.1 cond] at fixed
        cases rest with
        | default arm => exact no fixed.symm _ arm
      | other _ failed => exact failed

theorem WideSplit.noValue (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (law : TotalLaw t es)
    (fixed : GuardResult.classify (Memo.ofEntries es g) = r)
    (block : WideSplit c A g r π) :
    ∀ o, Memo.ofEntries es π = some o → o.NoValue := by
  apply SplitBlocked.noValue block law ext.1 fixed
  intro y impossible o read v hv
  obtain ⟨i,e,hi,place,result⟩ := RKA.entry_of_memo read
  exact WideCan.no_completion setup impossible t ext
    ⟨valid,ext.1,ext.2.1,ext.2.2.1,es,law,e,List.mem_of_getElem? hi,place,v,result.trans hv⟩

theorem WideSplit.no_completion (setup : Setup c A) (block : WideSplit c A g r π)
    (ext : Extends c t) (guard : GuardResult.atRequest g t r) :
    ¬ SuccessfulInput c A π t := by
  rintro ⟨valid,_,_,_,entries,total,e,he,loc,v,value⟩
  have fixed := GuardResult.unique (a := GuardResult.classify (Memo.ofEntries entries g))
    ⟨entries,total,rfl⟩ guard
  have read := Memo.ofEntries_of_mem total.1.1 he
  rw [loc] at read
  exact noValue setup valid ext total fixed block _ read v value

/-- Two decisions suffice even when the guard is unread or fails. -/
theorem WideSplit.both (setup : Setup c A)
    (no : WideSplit c A g (.decision false) π)
    (yes : WideSplit c A g (.decision true) π) : NoCompletion c A π := by
  intro t ext success
  obtain ⟨entries,total,_⟩ := success.2.2.2.2
  obtain ⟨b,compatible⟩ := GuardResult.compatible (GuardResult.classify (Memo.ofEntries entries g))
  have block : WideSplit c A g (.decision b) π := by cases b <;> assumption
  exact no_completion setup (SplitBlocked.restrict block compatible)
    ext ⟨entries,total,rfl⟩ success

end Lemma.Ir
