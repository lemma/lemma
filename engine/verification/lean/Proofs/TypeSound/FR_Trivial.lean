module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra

/-! The framing lemmas of the forms that read nothing. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

/-- Literals, `self`, and a list literal read nothing; a `violate` reads its arguments. -/
theorem framedFam_leaf : FramedFamFor mode Fam.leaf := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep r hr
  cases e with
  | violate g es ty =>
    cases hTP with
    | @violate _ _ Es _ hlen hT _ _ =>
      cases hStep with
      | violate _ _ =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        have hl := hOcc.arity (LengthMode.structure_of_check hL.setup).shaped
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi' : i < a.parts.length := by
          have : a.parts.length = es.length := hl
          omega
        have hiE : i < Es.length := by omega
        refine ⟨d, Γ, a.parts[i], ns, hL.frame, Occ.part (pa := a.parts[i]) hOcc ?_ (by simp [Expr.bodyOp?])
          (by simp [Expr.IsGiven]), Ty.elem Es[i], ?_⟩
        · exact List.mem_iff_getElem.2 ⟨i, by simp [Expr.parts, hi, hi'], by simp [Expr.parts]⟩
        · exact (hT (es[i], Es[i]) (List.mem_iff_getElem.2 ⟨i, by simp [List.length_zip]; omega, by simp⟩))
  | _ => first | exact hF.elim | (cases hStep; simp at hr)

/-- An application reads nothing. -/
theorem framedFam_apply : FramedFamFor mode Fam.apply := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep r hr
  cases e <;> first | exact hF.elim | (cases hStep; simp at hr)

end Lemma.Ir
