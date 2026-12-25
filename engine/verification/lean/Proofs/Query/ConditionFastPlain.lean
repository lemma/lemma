module
public import Proofs.Veto.ScalarSchedule
public import Proofs.Query.InspectionSwitch
public import Proofs.Query.SplitGuards

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open QueryDepthW.Rank Lemma.Link.QueryContract PatternWitness PatternWitness.Work ScalarSchedule

variable {c : Ctx} {d : Region c} {es : List Entry} {π g : Place} {k : Key}

def singleChoice : Expr → Bool
  | .choose _ [_] _ => true
  | _ => false

/-- A false split flag excludes inspections and allows at most one
    singleton choice in the completed region. -/
structure Unsplit {c : Ctx} (d : Region c) : Prop where
  plain : ∀ {y}, d.active y → probe y.expr = false
  unique : ∀ {x y}, d.active x → singleChoice x.expr = true →
    d.active y → singleChoice y.expr = true → x = y

private theorem absent_guard (es : List Entry) (Φ : Frame) : ∃ g, ¬ HasEntry es g := by
  let index := fun e : Entry => match e.place.expr with
    | .binder i => i
    | _ => 0
  obtain ⟨i,missing⟩ := (List.finite_toSet (es.map index)).exists_notMem
  refine ⟨⟨Φ,.binder i⟩,?_⟩
  rintro ⟨e,mem,pos⟩
  exact missing (List.mem_map.mpr ⟨e,mem,by simp [index,pos]⟩)

/-- Against a guard outside the memo the split rule cannot use a
    decision, since every alias of a reached test was itself read. -/
private theorem Unsplit.outside (facts : Unsplit d) (setup : Setup c c.ann)
    (law : TotalLaw c es) (absent : ¬ HasEntry es g) (inside : d.active π)
    (entry : HasEntry es π) (proof : SplitRequired c c.ann g (.decision false) π k) :
    RequiredByForm c c.ann π k := by
  classical
  have input : Inputs c c.ann es g k (fun y => decide (ReportedRequired c c.ann y k))
      (fun y => decide (ConditionAt c.prog g y)) :=
    ⟨setup,law,fun _ _ => decide_eq_true_iff,fun _ _ => decide_eq_true_iff⟩
  induction proof with
  | base old => exact old
  | inspect _ => exact Bool.noConfusion (facts.plain inside)
  | strict part _ ih =>
    exact .strict part (ih (d.closed inside (.strict part)) (input.strict_entry entry part) input)
  | «name» defn member _ ih =>
    exact .name defn member (ih (d.closed inside (.name defn member))
      (name_entry law entry defn member) input)
  | guard _ ih =>
    exact .choose (.cond (ih (d.closed inside (.choose (by simp)))
      (part_entry law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) input))
  | ways _ _ yes no =>
    exact .choose (.ways (yes (d.closed inside (.choose (by simp)))
      (part_entry law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) input)
      (.default (no (d.closed inside (.choose (.inl rfl)))
        (part_entry law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) input)))
  | @branch Φ test _ _ _ _ aligned _ _ _ _ =>
    obtain ⟨e,mem,loc⟩ := part_entry law entry (p := test)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have read := Memo.ofEntries_of_mem law.1.1 mem
    rw [loc] at read
    obtain ⟨i,t,get,pos,_⟩ := RKA.entry_of_memo (aligned.read law.1 read)
    exact (absent ⟨t,List.mem_of_getElem? get,pos⟩).elim

theorem Unsplit.required (facts : Unsplit d) (setup : Setup c c.ann)
    (law : TotalLaw c es) (inside : d.active π) (entry : HasEntry es π) (k : Key) :
    RequiredByForm c c.ann π k ↔ RefinedRequired c c.ann π Set.univ k := by
  rw [RefinedRequired.decisions]
  refine ⟨Or.inl,?_⟩
  rintro (plain | ⟨guard,_,no,yes⟩)
  · exact plain
  rcases repeated_or_unconditional setup law inside entry no yes with repeated | unconditional
  · obtain ⟨x,y,diff,hx,_,⟨_,_,_,_,_,rfl,_⟩,hy,_,⟨_,_,_,_,_,rfl,_⟩⟩ := repeated
    exact (diff (facts.unique hx rfl hy rfl)).elim
  · obtain ⟨g,absent⟩ := absent_guard es π.frame
    exact facts.outside setup law absent inside entry (unconditional g _)

end Lemma.Ir.Execution.Conditions
