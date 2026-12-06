module
public import Proofs.QuerySimRestPass

/-! The simulation for the pairs of worlds of the theorems, at every place of the source: the pair of
Shrinking (`c'.widening A L` into `c.widening A L`) and the pair of the answer
(`c'.answerWorld A L` into `c.widening A L`). What the simulation needs is `SimOkAtR` at every place
(`simOkAtR_all`) and `SimChange`: a list changes only at a good place, where it follows by induction
on `μ` (`QuerySimChange`); in the answer world no list changes. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

/-- The labels of the members of a definition of a planned program are distinct. -/
theorem labels_nodup {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (D.members.map (·.label)).Nodup :=
  fun d D hD => (hS.planned.haccepted.htyped.2.2 d D hD).1.1

/-! ## The pair of Shrinking -/

theorem simOkS_widening {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c') (π : Place) :
    SimOkS (c'.widening A L) (c.widening A L) π :=
  ⟨fun _ _ _ hκ => simOkAtR_all hκ, simChange_widening hS hS' hE (fun _ _ hκ => simOkAtR_all hκ) π⟩

theorem sim_mayOut_widening {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ π₂ : Place} {o : Outcome}
    (h : MayOut (c'.widening A L) π₁ o)
    (hπ : PRel (c.widening A L) π₁ π₂) : Covered (c.widening A L) π₂ o :=
  sim_mayOut (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.widening hS' hE) π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_mayBePresent_widening {c c' : Ctx} {A : Annotations} {L : Limits}
    (hS : Setup c A L) (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ π₂ : Place}
    (h : MayBePresent (c'.widening A L) π₁)
    (hπ : PRel (c.widening A L) π₁ π₂) : MayBePresent (c.widening A L) π₂ :=
  sim_mayBePresent (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.widening hS' hE) π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_pending_widening {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Pending (c'.widening A L) π₁ ρ₁)
    (hπ : PRel (c.widening A L) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A L) ρ₁ ρ₂ ∧ Pending (c.widening A L) π₂ ρ₂ :=
  sim_pending (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.widening hS' hE) π₁) (simOkS_widening hS hS' hE π₁) hπ

theorem sim_reaches_widening {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Reaches (c'.widening A L) π₁ ρ₁)
    (hπ : PRel (c.widening A L) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A L) ρ₁ ρ₂ ∧ Reaches (c.widening A L) π₂ ρ₂ :=
  sim_reaches (SimWorlds.widening hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.widening hS' hE) π₁) (simOkS_widening hS hS' hE π₁) hπ

/-! ## The pair of the answer -/

theorem KeyAgree.answer {c c' : Ctx} {A : Annotations} {L : Limits}
    (hS' : Setup c' A L) (hE : Extends c c') (K : Key) :
    KeyAgree (c'.answerWorld A L) (c.widening A L) K :=
  KeyAgree.widening hS' hE K

theorem simOkS_answer {c c' : Ctx} {A : Annotations} {L : Limits} (π : Place) :
    SimOkS (c'.answerWorld A L) (c.widening A L) π :=
  simOkS_answer_of (fun _ _ hκ => simOkAtR_all hκ) π

theorem sim_mayOut_answer {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ π₂ : Place} {o : Outcome}
    (h : MayOut (c'.answerWorld A L) π₁ o)
    (hπ : PRel (c.widening A L) π₁ π₂) : Covered (c.widening A L) π₂ o :=
  sim_mayOut (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.answer hS' hE) π₁) (simOkS_answer π₁) hπ

theorem sim_mayBePresent_answer {c c' : Ctx} {A : Annotations} {L : Limits}
    (hS : Setup c A L) (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ π₂ : Place}
    (h : MayBePresent (c'.answerWorld A L) π₁)
    (hπ : PRel (c.widening A L) π₁ π₂) : MayBePresent (c.widening A L) π₂ :=
  sim_mayBePresent (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.answer hS' hE) π₁) (simOkS_answer π₁) hπ

theorem sim_pending_answer {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Pending (c'.answerWorld A L) π₁ ρ₁)
    (hπ : PRel (c.widening A L) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A L) ρ₁ ρ₂ ∧ Pending (c.widening A L) π₂ ρ₂ :=
  sim_pending (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.answer hS' hE) π₁) (simOkS_answer π₁) hπ

theorem sim_reaches_answer {c c' : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (hS' : Setup c' A L) (hE : Extends c c')
    {π₁ ρ₁ π₂ : Place}
    (h : Reaches (c'.answerWorld A L) π₁ ρ₁)
    (hπ : PRel (c.widening A L) π₁ π₂) :
    ∃ ρ₂, PRel (c.widening A L) ρ₁ ρ₂ ∧ Reaches (c.widening A L) π₂ ρ₂ :=
  sim_reaches (SimWorlds.answer hS hS' hE) (simNoFallback_widening c A L) h
    (SimAgree.of_global (KeyAgree.answer hS' hE) π₁) (simOkS_answer π₁) hπ

end Lemma.Ir
