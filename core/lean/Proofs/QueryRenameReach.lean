module
public import Proofs.QueryRenameWorld

/-! The world relations at the places of two regions, both ways, and what the answer for a place of
the regions reaches and what a `present` source of it may still come from, renamed: a place that it
reaches is a place of the regions, reached renamed from the renamed place, or a place that the
renamed place reaches as it is (through a read of `openReads`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

theorem mayOut_iff {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π) {o : Outcome} :
    MayOut w π o ↔ MayOut w (rP fk π) (rO fk o) := by
  refine ⟨fun h => (mayOut_ren hW h hπ).2, fun h => ?_⟩
  have := (mayOut_ren hW h (oP_rP hW.laws.keep hπ)).2
  rwa [rP_rP hW.laws.inv, rO_rO hW.laws.inv] at this

theorem elemFrom_iff {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π) {t : Thunk} :
    ElemFrom w π t ↔ ElemFrom w (rP fk π) (rT fk t) := by
  refine ⟨fun h => (elemFrom_ren hW h hπ).2, fun h => ?_⟩
  have := (elemFrom_ren hW h (oP_rP hW.laws.keep hπ)).2
  rwa [rP_rP hW.laws.inv, rT_rT hW.laws.inv] at this

theorem mayBePresent_ren {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π)
    (h : MayBePresent w π) : MayBePresent w (rP fk π) := by
  obtain ⟨o, ho, hp⟩ := h
  exact ⟨rO fk o, (mayOut_ren hW ho hπ).2, (hasPresent_rO o).2 hp⟩

theorem mayBePresent_iff {w : World} (hW : WLaws w fk K) {π : Place} (hπ : oP K π) :
    MayBePresent w π ↔ MayBePresent w (rP fk π) := by
  refine ⟨mayBePresent_ren hW hπ, fun h => ?_⟩
  have := mayBePresent_ren hW (oP_rP hW.laws.keep hπ) h
  rwa [rP_rP hW.laws.inv] at this

theorem reaches_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : Reaches w π ρ)
    (hπ : oP K π) :
    (oP K ρ ∧ Reaches w (rP fk π) (rP fk ρ)) ∨ Reaches w (rP fk π) ρ := by
  induction h with
  | here => exact Or.inl ⟨hπ, .here⟩
  | @read ρ ρ' _ hr ih =>
    rcases ih with ⟨hρ, h'⟩ | h'
    · rcases mayRead_ren hW hr hρ with ⟨hρ', hr'⟩ | ⟨-, hr'⟩
      · exact Or.inl ⟨hρ', .read h' hr'⟩
      · exact Or.inr (.read h' hr')
    · exact Or.inr (.read h' hr)

theorem pending_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : Pending w π ρ)
    (hπ : oP K π) :
    (oP K ρ ∧ Pending w (rP fk π) (rP fk ρ)) ∨ Pending w (rP fk π) ρ := by
  induction h with
  | here hp => exact Or.inl ⟨hπ, .here (mayBePresent_ren hW hπ hp)⟩
  | @read ρ ρ' _ hr hp ih =>
    rcases ih with ⟨hρ, h'⟩ | h'
    · rcases mayRead_ren hW hr hρ with ⟨hρ', hr'⟩ | ⟨-, hr'⟩
      · exact Or.inl ⟨hρ', .read h' hr' (mayBePresent_ren hW hρ' hp)⟩
      · exact Or.inr (.read h' hr' hp)
    · exact Or.inr (.read h' hr hp)

/-- The `given` that `needed` reads at a place of the regions, renamed: the renamed `given`, whose
key is the renamed key, or the same `given`. -/
theorem needed_given_ren {w : World} (hW : WLaws w fk K) {π : Place} {Φ : Frame} {l : Nat}
    (h : Pending w π ⟨Φ, .given l none⟩) (hb : Φ.instance.argument l = none) (hπ : oP K π) :
    (oF K Φ ∧ Pending w (rP fk π) ⟨rF fk Φ, .given l none⟩ ∧
        (rF fk Φ).instance.argument l = none ∧ (rF fk Φ).keyOf l = fk (Φ.keyOf l)) ∨
      Pending w (rP fk π) ⟨Φ, .given l none⟩ := by
  rcases pending_ren hW h hπ with ⟨hΦ, h'⟩ | h'
  · refine Or.inl ⟨hΦ, h', argument_none hb, ?_⟩
    have := keyOf_ren hW.laws hΦ l []
    simpa using this.symm
  · exact Or.inr h'

end Ren

end Lemma.Ir
