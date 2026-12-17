module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra

/-! Local soundness of the leaves: literals, `self`, `violate` and list literals. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A violation that a strict operator gives for the operands has no value. -/
theorem violationOf_isViolation {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h; exact ⟨_, _, rfl⟩

theorem strict_raise_violation {os : List Outcome} {c : Ctx} {Φ : Frame} {r : List Value → Requirement}
    {o : Outcome} (h : strict os (fun vs => some (c.raise Φ (r vs))) = some o) :
    ∃ S h', o = .violation S h' := by
  unfold strict at h
  split at h
  · cases hm : os.mapM Outcome.value? <;> simp [hm] at h
    subst h
    exact ⟨_, _, rfl⟩
  · exact violationOf_isViolation h

theorem soundFam_leaf (mode : LengthMode) (I : InfraFor mode) : SoundFamFor mode Fam.leaf := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hh hocc hty hstep
  cases hty with
  | boolean => cases hstep; exact ValTy.scalar (by trivial)
  | number hf => cases hstep; exact ValTy.scalar hf
  | text h1 h2 => cases hstep; exact ValTy.scalar ⟨h1, h2⟩
  | self hw =>
    cases hstep
    cases hh.frame with
    | mk _ hi hd _ _ _ => exact ValTy.inst hi (by simp [hd])
  | violate hl h ha hw =>
    cases hstep with
    | violate _ ho =>
      obtain ⟨S, h', rfl⟩ := strict_raise_violation ho
      trivial
  | list h hw =>
    rename_i es E
    cases hstep
    have shape := (LengthMode.structure_of_check hh.setup).shaped
    have hlen' : a.parts.length = es.length := hocc.arity shape
    refine ValTy.list ?_ ?_
    · apply LengthMode.of_bound hh.setup
      intro setup
      have hself : es.length ≤ a.length := I.self_bound setup hocc
      simpa using hself
    · intro t ht
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he'
      have hi' : i < a.parts.length := by omega
      refine ThunkTy.pending hh.frame
        (Occ.part (e := .list es E) (a := a) (pa := a.parts[i]) hocc ?_ rfl (by intro hg; exact hg))
        (h _ (List.getElem_mem hi)) (by intro hs; exact hs.elim)
        ⟨Ty.Sub.refl _, fun _ => rfl⟩
      exact List.mem_iff_getElem.2 ⟨i, by simp [Expr.parts, hi, hi'], by simp [Expr.parts]⟩
  | _ => exact absurd hfam (by simp [Fam.leaf])

end Lemma.Ir
