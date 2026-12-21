module
public import Proofs.Reasons.TypingDirect
public import Proofs.Reasons.TypingTransfer
public import Proofs.Reasons.TypingNoTypeLoop

/-! `push_no_type` of `engine/src/core/plan/typing_reasons.rs`: one report of the reason `noType` for each
path that `no_type_paths` finds. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The reports that `push_no_type_loop` pushes for the first `k` paths. -/
def NoTypeRep (sp : plan.reports.Spot) (new : List plan.reports.Report)
    (Ls : List (List Nat × Bool)) : Prop :=
  List.Forall₂ (fun (r : plan.reports.Report) (q : List Nat × Bool) =>
    r.spot = sp ∧ r.rejection = plan.reports.Rejection.Typing ∧
      (∃ v, r.reason = plan.reports.Reason.NoType v ∧ IndexPathRep v q.1) ∧
      (r.secondary = true ↔ q.2 = true)) new Ls

theorem push_no_type_loop_spec (sp : plan.reports.Spot) (found : alloc.vec.Vec (alloc.vec.Vec Usize × Bool))
    (Ls : List (List Nat × Bool))
    (hfound : List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
      IndexPathRep p.1 q.1 ∧ p.2 = q.2) found.val Ls)
    (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length + Ls.length < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.push_no_type_loop SC.directReports sp () out found 0#usize)) (fun out' =>
      ∃ new, out'.val = out.val ++ new ∧ NoTypeRep sp new Ls) := by
  have hl : found.val.length = Ls.length := hfound.length_eq
  unfold plan.typing_reasons.push_no_type_loop
  apply SC.delivered_spec.mpr
  apply loop_spec' (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × DiagnosticPaths × Usize) =>
      found.val.length - q.2.2.2.val)
    (inv := fun q => UnreadPaths found q.2.2.1 q.2.2.2.val ∧
      q.2.2.2.val ≤ found.val.length ∧ ∃ new, q.2.1.val = out.val ++ new ∧
      NoTypeRep sp new (Ls.take q.2.2.2.val))
    (post := SC.Delivered (fun out' : alloc.vec.Vec plan.reports.Report => ∃ new, out'.val = out.val ++ new ∧ NoTypeRep sp new Ls))
  · rintro ⟨⟨⟩, o, remaining, k⟩ ⟨unread, hk, new, hnew, hrep⟩
    simp only at unread hk hnew hrep ⊢
    unfold plan.typing_reasons.push_no_type_loop.body
    by_cases hc : k < alloc.vec.Vec.len remaining
    · simp only [hc, ↓reduceIte]
      have hc' : k.val < found.val.length := by
        rw [← unread.1]
        exact (vec_len_lt remaining k).mp hc
      have hget : found.val[k.val]? = some found.val[k.val] := List.getElem?_eq_getElem hc'
      obtain ⟨q, hq, hqr⟩ := Lemma.Ir.forall₂_getElem? hfound hget
      have current := (unread.2 k.val le_rfl).trans hget
      simp only [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut k current, bind_ok,
        plan.typing_reasons.take_failure, core.mem.swap, uncurry, plan.typing_reasons.report,
        plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
        Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch]
      let v1 := found.val[k.val].1
      have hnl : new.length = k.val := by
        have := hrep.length_eq
        simp only [List.length_take] at this
        omega
      have hol : o.val.length < Usize.max := by
        rw [hnew]; simp only [List.length_append]; omega
      refine Spec'.bind (Spec'.push o _ hol) ?_
      intro o1 ho1
      obtain ⟨k1, hk1, hk1v⟩ := usize_succ k found.val.length hc' (by
        have := found.property; omega)
      rw [hk1]
      simp only [bind_ok]
      refine Spec'.of_ok ⟨⟨?_, ?_, new ++ [(⟨sp, plan.reports.Rejection.Typing, plan.reports.Reason.NoType v1,
        found.val[k.val].2⟩ : plan.reports.Report)], ?_, ?_⟩, ?_⟩
      · simp only [hk1v]
        exact unread.move _
      · show k1.val ≤ found.val.length; omega
      · show o1.val = _; rw [ho1, hnew]; simp [v1]
      · show NoTypeRep sp _ (Ls.take k1.val)
        rw [hk1v, List.take_succ_eq_append_getElem (by omega)]
        have hqk : Ls[k.val] = q := by
          have := List.getElem?_eq_getElem (l := Ls) (i := k.val) (by omega)
          rw [hq] at this
          exact (Option.some.inj this).symm
        refine List.rel_append hrep (List.Forall₂.cons ⟨rfl, rfl, ⟨v1, rfl, ?_⟩, ?_⟩ List.Forall₂.nil)
        · rw [hqk]
          exact hqr.1
        · rw [hqk]
          show found.val[k.val].2 = true ↔ q.2 = true
          rw [hqr.2]
      · show found.val.length - k1.val < found.val.length - k.val
        omega
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ k.val < found.val.length := fun h => hc ((vec_len_lt remaining k).mpr (unread.1.symm ▸ h))
      simp only [SC.Delivered]
      refine Spec'.of_ok ⟨new, hnew, ?_⟩
      have : k.val = Ls.length := by omega
      rw [this, List.take_length] at hrep
      exact hrep
  · exact ⟨UnreadPaths.initial found, by simp, [], by simp, by simp [NoTypeRep]⟩

end Lemma.Link
