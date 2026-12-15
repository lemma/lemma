module
public import Proofs.RankFamA1

/-! The primitives give no instance: the type of a primitive is no instance type. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankA

theorem ofDim_noInst (d : Dimension) : (Elem.ofDim d).NoInstance := by
  unfold Elem.ofDim
  split <;> simp [Elem.NoInstance]

theorem addType_noInst {a b E : Elem} (h : addType a b = some E) : E.NoInstance := by
  unfold addType at h
  split at h
  · simp at h
    subst h
    simp [Elem.NoInstance]
  · split at h
    · split at h
      · simp at h
        subst h
        exact ofDim_noInst _
      · simp at h
    · simp at h

theorem mulType_noInst {a b E : Elem} (h : mulType a b = some E) : E.NoInstance := by
  unfold mulType at h
  split at h
  all_goals simp at h
  all_goals subst h
  all_goals first | exact ofDim_noInst _ | simp [Elem.NoInstance]

theorem divType_noInst {a b E : Elem} (h : divType a b = some E) : E.NoInstance := by
  unfold divType at h
  split at h
  all_goals try split at h
  all_goals simp at h
  all_goals subst h
  all_goals first | exact ofDim_noInst _ | simp [Elem.NoInstance]

theorem powType_noInst {a b : Elem} {l : Option ℚ} {E : Elem} (h : powType a b l = some E) :
    E.NoInstance := by
  unfold powType at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals try split at h
  all_goals simp at h
  all_goals first | subst h | (obtain ⟨-, h⟩ := h; subst h)
  all_goals first | exact ofDim_noInst _ | simp [Elem.NoInstance]

theorem roundType_noInst {l : List Elem} {E : Elem} (h : roundType l = some E) : E.NoInstance := by
  unfold roundType at h
  split at h
  all_goals try split at h
  all_goals try split at h
  all_goals simp at h
  all_goals subst h
  all_goals first | exact ofDim_noInst _ | simp [Elem.NoInstance]

theorem opType_noInst {op : Op} {args : List (Elem × Option ℚ)} {E : Elem}
    (h : opType op args = some E) : E.NoInstance := by
  unfold opType at h
  split at h
  all_goals try first
    | exact addType_noInst h | exact mulType_noInst h | exact divType_noInst h
    | exact powType_noInst h | exact roundType_noInst h
  all_goals try split at h
  all_goals simp at h
  all_goals subst h
  all_goals simp [Elem.NoInstance]

end RankA

end Lemma.Ir
