module
public import Proofs.TypeSound.Spec

/-! The lemmas about frames: the frame of an instance and the extension of a frame. -/

@[expose] public section

namespace Lemma.Ir

theorem frameOfInstance (mode : LengthMode) : FrameOfInstance mode := by
  intro P A i hi
  exact ⟨fun l => FrameTy.mk (by simp) hi rfl rfl rfl (by simp [Instance.frame, Frame.binders]),
    FrameTy.mk (by simp) hi rfl rfl rfl (by simp [Instance.sizeFrame, Frame.binders])⟩

theorem frameExtend (mode : LengthMode) (hF : ValTyFrame mode) : FrameExtend mode := by
  intro P A Φ Γ ns op t T n j hΦ ht hw
  cases hΦ with
  | mk hw0 hi hd hl hn hb =>
    have hinst : (Φ.extend op t j).instance = Φ.instance := rfl
    have ht' : ThunkTyFor mode P A (Φ.extend op t j) t T n := hF.2 P A Φ _ t T n (Or.inl hinst.symm) ht
    refine FrameTy.mk ?_ ?_ ?_ ?_ ?_ ?_
    · intro T' hT'
      simp only [Scope.push, List.mem_cons] at hT'
      rcases hT' with rfl | h
      · exact hw
      · exact hw0 T' h
    · exact hinst ▸ hi
    · exact hinst ▸ hd
    · show (t :: Φ.binders).length = (T :: Γ.binders).length
      simp [hl]
    · simp [Scope.push, hn]
    · intro p hp
      have hp' : p ∈ (t :: Φ.binders).zip (T :: Γ.binders |>.zip (n :: ns)) := hp
      rw [List.zip_cons_cons, List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp
      · exact ht'
      · exact hF.2 P A Φ _ p.1 p.2.1 p.2.2 (Or.inl hinst.symm) (hb p hp)

end Lemma.Ir
