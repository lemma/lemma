module
public import Proofs.Query.LabelFree
public import Proofs.Query.GuardedExact

@[expose] public section

namespace Lemma.Ir

variable {c w : Ctx} {D : Definition} {l owner : Nat} {field : Nat × Bool} {m : MemberDecl}
  {x : Expr} {uses : List Nat} {v : Value} {A : Annotations}
  {b : Bool} {assign : Nat → ReqVal}

/-- A label cut on the actual root condition, at the queried owner. -/
abbrev LabelCut (c : Ctx) (A : Annotations) (l : Nat) (b : Bool) (field : Nat × Bool) (owner : Nat) (x : Expr) :=
  SourceExclusion c (WideSplit c A (guardPlace c l) (.decision b)) (guardPlace c l)
    (.decision b) (fun q => ¬ LabelFree c.prog field q) ⟨c.rootInstance.frame owner,x⟩

theorem RootGuard.free_label (root : RootGuard c D l m) (diff : (l,true) ≠ field) :
    LabelFree c.prog field ⟨c.rootInstance.frame owner,.name l⟩ := by
  refine .name root.definition root.member ?_
  rw [root.input]
  exact .input root.definition root.member rfl (.inl root.boolean) diff

theorem FailsStrictly.no_wide (failure : FailsStrictly D x)
    (definition : c.prog.definitions[c.prog.root]? = some D) :
    ¬ WideCan c A ⟨c.rootInstance.frame owner,x⟩ := by
  induction failure generalizing owner with
  | stated =>
    intro can
    cases can with
    | strict h => cases h
  | strict part _ ih =>
    intro can
    cases can with
    | strict _ all => exact ih (all _ part)
    | _ => simp [Expr.strictParts,Expr.bodyOp?] at part
  | reference member _ ih => exact fun can => ih (can.named_member definition member)
  | test _ ih => exact fun can => ih can.last_test

theorem GuardedFailure.wide (failure : GuardedFailure D l b x)
    (root : RootGuard c D l m) :
    WideSplit c A (guardPlace c l) (.decision b) ⟨c.rootInstance.frame owner,x⟩ := by
  induction failure generalizing owner with
  | failed h => exact .base (h.no_wide root.definition)
  | strict part _ ih => exact .strict part ih
  | reference member _ ih => exact .name root.definition member ih
  | choice _ ih =>
    refine .branch root.aligned ?_ ?_
    all_goals intro eq; cases eq; exact ih

theorem InspectionTree.free_label (tree : InspectionTree D x uses)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (miss : ∀ i ∈ uses, (i,true) ≠ field) :
    LabelFree c.prog field ⟨c.rootInstance.frame owner,x⟩ := by
  induction tree generalizing owner with
  | literal => exact .number
  | input member _ scalar => exact .input definition member rfl scalar (miss _ (by simp))
  | reference member _ ih => exact .name definition member (ih miss)
  | primitive _ ih =>
    exact .prim fun a ha => ih a ha fun i hi => miss i (List.mem_flatMap.mpr ⟨a,ha,hi⟩)
  | stated _ ih =>
    exact .stated fun a ha => ih a ha fun i hi => miss i (List.mem_flatMap.mpr ⟨a,ha,hi⟩)
  | probe _ ih => exact .inspect (ih miss)

theorem GuardedTree.label_cut (tree : GuardedTree w D l b assign x uses v)
    (root : RootGuard c D l m) (miss : ∀ i ∈ uses, (i,true) ≠ field) :
    LabelCut c A l b field owner x := by
  induction tree generalizing owner with
  | literal => exact .absent fun absent => absent .number
  | numeric member input ty | boolean member input ty =>
    apply SourceExclusion.absent
    intro absent
    apply absent
    refine .name root.definition member ?_
    rw [input]
    exact .input root.definition member rfl (by simp [ty]) (miss _ (by simp))
  | reference member _ ih => exact .name root.definition member (ih miss)
  | choice _ ih =>
    refine .branch (fun absent => absent (root.free_label (miss _ List.mem_cons_self))) ?_ ?_
    all_goals
      intro compat
      cases compat root.aligned
      exact ih fun i hi => miss i (List.mem_cons_of_mem _ hi)
  | binary _ _ _ left right =>
    apply SourceExclusion.prim
    intro arg part
    simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl
    · exact left fun i h => miss i (List.mem_append_left _ h)
    · exact right fun i h => miss i (List.mem_append_right _ h)

end Lemma.Ir
