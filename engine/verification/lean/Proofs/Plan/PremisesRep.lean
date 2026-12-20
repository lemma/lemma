module
public import Proofs.Plan.PremisesBasic
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineFun

/-! A node of the table stands for one expression (`ExprRep` is functional). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem PremF2_unique {α β : Type} {R : α → β → Prop} {l : List α} {a b : List β}
    (ha : List.Forall₂ R l a) (hb : List.Forall₂ R l b)
    (hu : ∀ x ∈ l, ∀ p q, R x p → R x q → p = q) : a = b := by
  induction ha generalizing b with
  | nil => cases hb; rfl
  | cons hr _ ih =>
    cases hb with
    | cons hr' hb' =>
      rw [hu _ List.mem_cons_self _ _ hr hr', ih hb' (fun x hx => hu x (List.mem_cons_of_mem _ hx))]

end Lemma.Link
