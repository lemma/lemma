module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsRecord

/-! `lengths_reasons::lengths_reports`: the reports that the paths found become. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- A report of the kind `lengths` at the spot, of a path and its flag. -/
def LenReport (spot : plan.reports.Spot) (rr : plan.reports.Report) (f : List Nat × Bool) : Prop :=
  rr.spot = spot ∧ rr.rejection = .Lengths ∧ (∃ v, rr.reason = .Length v ∧ IndexPathRep v f.1) ∧
    rr.secondary = f.2

theorem lengths_loop_spec (spot : plan.reports.Spot)
    (found : alloc.vec.Vec plan.lengths_reasons.Found) (Fs : List (List Nat × Bool))
    (hFs : List.Forall₂ LengthsFoundRep found.val Fs) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : out.val.length + Fs.length < Usize.max) :
    plan.lengths_reasons.lengths_reports_loop spot out found 0#usize ⦃ r =>
      ∃ new : List plan.reports.Report, r.val = out.val ++ new ∧
        List.Forall₂ (LenReport spot) new Fs ⦄ := by
  have hlen := hFs.length_eq
  unfold plan.lengths_reasons.lengths_reports_loop plan.lengths_reasons.lengths_reports_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧ ∃ new : List plan.reports.Report,
      q.1.val = out.val ++ new ∧ List.Forall₂ (LenReport spot) new (Fs.take q.2.val))
  · rintro ⟨cur, k⟩ ⟨hk, new, hcur, hnew⟩
    simp only at hk hcur hnew ⊢
    by_cases hlt : k < alloc.vec.Vec.len found
    · simp only [hlt, ↓reduceIte]
      have hk' : k.val < found.val.length := (vec_len_lt found k).mp hlt
      obtain ⟨f, hf⟩ : ∃ f, found.val[k.val]? = some f := ⟨found.val[k.val], by simp [hk']⟩
      obtain ⟨y, hy, hrep⟩ := forall₂_getElem? hFs hf
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx k hf]
      simp only [bind_ok]
      step with to_vec_usize_spec (alloc.vec.Vec.deref f.path) as ⟨v, hv⟩
      have hcl : cur.val.length = out.val.length + k.val := by
        rw [hcur, List.length_append, hnew.length_eq, List.length_take]
        omega
      step with alloc.vec.Vec.push_spec cur
        ({ spot, rejection := plan.reports.Rejection.Lengths,
           reason := plan.reports.Reason.Length v, secondary := f.secondary } :
          plan.reports.Report) (by omega) as ⟨out1, hout1⟩
      step as ⟨k1, hk1⟩
      have hyk : (Fs.take (k.val + 1)) = Fs.take k.val ++ [y] := by
        rw [List.take_add_one, hy]; rfl
      refine ⟨by omega, ⟨new ++ [⟨spot, .Lengths, .Length v, f.secondary⟩], ?_, ?_⟩, by omega⟩
      · rw [hout1, hcur]; simp
      · rw [hk1, hyk]
        refine List.rel_append hnew (List.Forall₂.cons ⟨rfl, rfl, ⟨v, rfl, ?_⟩, ?_⟩ List.Forall₂.nil)
        · have : v.val = f.path.val := by rw [hv]; simp
          show List.Forall₂ NatRep v.val y.1
          rw [this]; exact hrep.1
        · exact hrep.2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : found.val.length ≤ k.val := by
        have : ¬ k.val < found.val.length := fun h => hlt ((vec_len_lt found k).mpr h)
        omega
      have hkk : k.val = found.val.length := by omega
      refine ⟨new, hcur, ?_⟩
      rw [hkk, hlen, List.take_length] at hnew
      exact hnew
  · refine ⟨by simp, [], by simp, by simp⟩

end Lemma.Link
