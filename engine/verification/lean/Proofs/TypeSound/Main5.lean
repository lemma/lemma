module
public import Proofs.TypeSound.Main4
public import Proofs.TypeSound.Placed
public import Proofs.TypeSound.Assembly
public import Proofs.TypeSound.FR_Trivial
public import Proofs.TypeSound.FR_Given
public import Proofs.TypeSound.FR_UnitPrim
public import Proofs.TypeSound.FR_Logic
public import Proofs.TypeSound.FR_IterSeek
public import Proofs.TypeSound.FR_FoldKeyed

/-! Type soundness (theorem 1): the entries of an answer have the types of their
places. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The framing lemmas of all the families. -/
theorem framedFamiliesFor (mode : LengthMode) : FramedFamiliesFor mode where
  leaf := framedFam_leaf
  read := framedFam_read (infraFor mode)
  apply := framedFam_apply
  given := framedFam_given (infraFor mode)
  unit := framedFam_unit
  prim := framedFam_prim
  logic := framedFam_logic
  iter := framedFam_iter (infraFor mode)
  seek := framedFam_seek (infraFor mode)
  fold := framedFam_fold (infraFor mode)
  keyed := framedFam_keyed (infraFor mode)

theorem framedFamilies : FramedFamilies := framedFamiliesFor .bounded

/-- Every entry of an answer each of which is a place of the request reached through entries
(`PlacedIn`) or read by a later one is framed. -/
theorem framed_all_for {mode : LengthMode} {c : Ctx} {A : Annotations} {L : Limits} (hS : mode.check c A L) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, FramedGFor mode c A e.place :=
  (PlacedFramed.ind (infraFor mode) (familiesFor mode) (framedFamiliesFor mode) hS hA).all hA hall

theorem framed_all' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, FramedG c A e.place :=
  framed_all_for (mode := .bounded) hS hA hall

theorem framed_all {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {es : List Entry}
    (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, FramedG c A e.place :=
  framed_all' hS hL.1 hL.placedIn

/-- Type soundness, for an answer each entry of which is of `PlacedIn` or read by a later one. -/
theorem typeSoundnessFor {mode : LengthMode} {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : mode.check c A L)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) : ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧
      FrameTyFor mode c.prog A e.place.frame Γ ns ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTyFor mode c.prog A e.place.frame T a.length e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) := by
  intro e he
  have hsnd : SoundInFor mode c A (Memo.ofEntries es) := by
    have := soundIn_take (infraFor mode) (familiesFor mode) hS hA es.length
    rwa [List.take_length] at this
  rcases framed_all_for (mode := mode) hS hA hall e he with ⟨d, Γ, a, ns, hF, hocc, hT⟩ | ⟨m, u, j, hp, hj, -⟩
  · exact ⟨d, Γ, a, ns, hocc, hF, fun T ht =>
      hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a ns T hF hocc ht, fun _ => hT⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hstep := hA.2 i es[i] (List.getElem?_eq_getElem hi)
    rw [hp] at hstep
    generalize es[i].reads = rs at hstep
    generalize es[i].outcome = o at hstep
    cases hstep with
    | sizeOf hΦ hD hsz h ho =>
      obtain ⟨t, r, ht, hr, rfl, rfl, -⟩ := Definition.size_spec hsz
      refine ⟨j.definition, ⟨j.definition, []⟩, .node 0 0 0 0 [], [], ?_, ?_, ?_⟩
      · rw [hp]
        exact Occ.sizeOf hD ht hr
      · rw [hp]
        exact ((infraFor mode).frameOfInstance c.prog A j hj).2
      · refine ⟨fun T hT => ?_, fun hne => ?_⟩
        · rw [hp] at hT
          exact absurd trivial (Typed.not_sizeOf hT)
        · exact absurd (by rw [hp]) (hne t.measure r.name)

/-- Type soundness. -/
theorem typeSoundness' {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) : ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ns ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T a.length e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) :=
  typeSoundnessFor (mode := .bounded) hS hA hall

theorem typeSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    TypeSoundness c A L es :=
  fun hS hL => typeSoundness' hS hL.1 hL.placedIn

end Lemma.Ir
