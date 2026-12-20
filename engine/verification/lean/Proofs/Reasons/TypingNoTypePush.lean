module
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
    Spec' (plan.typing_reasons.push_no_type_loop sp out found 0#usize) (fun out' =>
      ∃ new, out'.val = out.val ++ new ∧ NoTypeRep sp new Ls) := by
  have hl : found.val.length = Ls.length := hfound.length_eq
  unfold plan.typing_reasons.push_no_type_loop
  apply loop_spec' (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
      found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧ ∃ new, q.1.val = out.val ++ new ∧
      NoTypeRep sp new (Ls.take q.2.val))
    (post := fun out' : alloc.vec.Vec plan.reports.Report => ∃ new, out'.val = out.val ++ new ∧ NoTypeRep sp new Ls)
  · rintro ⟨o, k⟩ ⟨hk, new, hnew, hrep⟩
    simp only at hk hnew hrep ⊢
    unfold plan.typing_reasons.push_no_type_loop.body
    by_cases hc : k < alloc.vec.Vec.len found
    · simp only [hc, ↓reduceIte]
      have hc' : k.val < found.val.length := (vec_len_lt found k).mp hc
      have hget : found.val[k.val]? = some found.val[k.val] := List.getElem?_eq_getElem hc'
      obtain ⟨q, hq, hqr⟩ := Lemma.Ir.forall₂_getElem? hfound hget
      rw [Lemma.Link.Meas.vindex_eq found k hc']
      simp only [bind_ok]
      obtain ⟨v1, hv1, hvv⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec (alloc.vec.Vec.deref found.val[k.val].1))
      show Spec' (do
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize
          (alloc.vec.Vec.deref found.val[k.val].1)
        let r ← plan.typing_reasons.report sp (plan.reports.Reason.NoType v1) found.val[k.val].2
        let out1 ← o.push r
        let k1 ← k + 1#usize
        ok (cont (out1, k1))) _
      rw [hv1]
      simp only [bind_ok, plan.typing_reasons.report]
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
      refine Spec'.of_ok ⟨⟨?_, new ++ [(⟨sp, plan.reports.Rejection.Typing, plan.reports.Reason.NoType v1,
        found.val[k.val].2⟩ : plan.reports.Report)], ?_, ?_⟩, ?_⟩
      · show k1.val ≤ found.val.length; omega
      · show o1.val = _; rw [ho1, hnew]; simp
      · show NoTypeRep sp _ (Ls.take k1.val)
        rw [hk1v, List.take_succ_eq_append_getElem (by omega)]
        have hqk : Ls[k.val] = q := by
          have := List.getElem?_eq_getElem (l := Ls) (i := k.val) (by omega)
          rw [hq] at this
          exact (Option.some.inj this).symm
        refine List.rel_append hrep (List.Forall₂.cons ⟨rfl, rfl, ⟨v1, rfl, ?_⟩, ?_⟩ List.Forall₂.nil)
        · rw [hqk]
          unfold IndexPathRep
          rw [hvv, Lemma.Proofs.deref_val]
          exact hqr.1
        · rw [hqk]
          show found.val[k.val].2 = true ↔ q.2 = true
          rw [hqr.2]
      · show found.val.length - k1.val < found.val.length - k.val
        omega
    · simp only [hc, ↓reduceIte]
      have hc' : ¬ k.val < found.val.length := fun h => hc ((vec_len_lt found k).mpr h)
      refine Spec'.of_ok ⟨new, hnew, ?_⟩
      have : k.val = Ls.length := by omega
      rw [this, List.take_length] at hrep
      exact hrep
  · exact ⟨by simp, [], by simp, by simp [NoTypeRep]⟩

end Lemma.Link
