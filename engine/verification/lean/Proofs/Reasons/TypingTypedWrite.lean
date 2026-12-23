module
public import Proofs.Reasons.TypingMemberTyped
public import Proofs.Reasons.TypingDelivery
public import Proofs.Reasons.TypingBranches
public import Proofs.Reasons.InferenceWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_typed_reasons (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} {rd : ir.program.Definition} {rm : ir.program.Member}
    (E : MemEnv rp ra P A d mi dl ll D m rd rm) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (ready : w.Covers rp ra P A) (spot : plan.reports.Spot)
    (out : ReportsVec) :
    w.Tracks out (typed_reasons directReports rp sh ra spot d mi ((),out))
      (fun state => typed_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp sh ra spot d mi (state,out)) := by
  obtain ⟨fit,checked,shape⟩ := E.fit_call sh indexes
  simp only [typed_reasons,uncurry,report,bind_ok,E.idx_def,E.idx_mem,checked]
  by_cases fits : fit = true
  case neg =>
    simp only [fits]
    exact w.tracks_stay out
  simp only [fits,ite_true]
  have hwf : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have scope : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
    ⟨E.hd, by simp [alloc.vec.Vec.new]⟩
  have inside := List.mem_of_getElem? E.hm
  obtain ⟨o,call,writes,_⟩ := tm_least_type_checked tyDec_tmNeeds E.hin
    (index := some sh.members) (by intro t eq; cases eq; exact indexes.members) _ _ hwf scope E.hmr.2.2.2.1
    ⟨A.member dl m.label,shape.mp fits,member_tree_lt E.hin.2.2.2.2.2.1 E.hD inside⟩
    (by have hnl := nodeLimit_large; simp; omega)
  apply Tracks.infer call writes
  · typing_stop
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases o with
  | some ty => repeat' typing_step width
  | none =>
    have allowed : w.Discovers sh.members rp d rm.expr :=
      discovers_of E.hin ready indexes.members E.hd (List.getElem?_eq_some_iff.mp E.hD).1
        E.hmr.2.2.2.1 (shape.mp fits) (member_tree_lt E.hin.2.2.2.2.2.1 E.hD inside)
        (fun accepted => ⟨m.ty, ((accepted.htyped.2.2 dl D E.hD).2.1 m inside).2.2.2.1⟩)
        call
    simp only [push_no_type,uncurry,Std.bind_assoc]
    apply Tracks.discovery physical width allowed
    · typing_stop
    intro found
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    apply Tracks.bind (tracks_no_type width spot found out 0#usize)
    · typing_stop
    intro next step
    simp only [uncurry,bind_ok]
    exact w.tracks_stay next

end Lemma.Link.SC.Writer
