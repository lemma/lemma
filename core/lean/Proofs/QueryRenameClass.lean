module
public import Proofs.QueryRenameGood
public import Proofs.QueryRenameSup

/-! The swap of two roots of one class is a renaming of the world of the requests that widen a
request a plan accepts (`wlaws_widening`), and of the world of the requests a plan may accept
(`wlaws_accepting`): the laws of the keys, what the world may supply, the rows, and the places that
may change, which are decided in the order of the world (`chOfW_ren`). -/

@[expose] public section

namespace Lemma.Ir

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

/-- A renaming of a world is a renaming of the world with the places that change in it. -/
theorem wlaws_chOfW {w : World} (A : Annotations) (hL : Laws w.ctx fk K)
    (hsup : ∀ Φ l, oF K Φ → w.Supplies Φ l → w.Supplies (rF fk Φ) l)
    (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) :
    WLaws (w.withChanges (chOfW w A)) fk K where
  laws := hL
  sup := hsup
  ch := chOfW_ren hL hsup hrows
  rows := hrows

/-- The request that supplies nothing is one a plan accepts. -/
theorem intake_none (c : Ctx) (N : Nat) : ({ c with req := fun _ => none } : Ctx).Intake N :=
  ⟨fun _ h => absurd rfl h, fun _ _ _ _ _ h => absurd rfl h, ∅, fun _ h => absurd rfl h, by simp⟩

/-- **The swap of two roots of one class renames the world of the requests that widen a request a
plan accepts.** -/
theorem wlaws_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {R1 R2 : Key} {dd : Nat} (h : OneClass (c.widening A L) R1 R2 dd) :
    WLaws (c.widening A L) (swapK R1 R2) (Below R1 R2) :=
  wlaws_chOfW (w := c.wideningCh A L (fun _ => False)) A (laws_swap (w := c.widening A L) h hS.intake)
    (sup_swap h.root1 h.root2 (fun _ hk => hk.2.2) (openShift_widening hS _))
    (fun _ hk => rows_swap h hk)

/-- **The swap of two roots of one class renames the world of the requests that a plan may
accept.** -/
theorem wlaws_accepting {c : Ctx} {A : Annotations} {L : Limits}
    {R1 R2 : Key} {dd : Nat} (h : OneClass (c.accepting A L) R1 R2 dd) :
    WLaws (c.accepting A L) (swapK R1 R2) (Below R1 R2) :=
  wlaws_chOfW (w := c.acceptingCh A L (fun _ => False)) A (laws_swap (w := c.accepting A L) h (intake_none c L.rows))
    (sup_swap h.root1 h.root2 (fun _ hk => hk) (openShift_accepting _))
    (fun _ hk => rows_swap h hk)

end Ren

end Lemma.Ir
