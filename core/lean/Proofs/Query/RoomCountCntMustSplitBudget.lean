module
public import Proofs.Query.RoomCountCntMustSplitTrace
public import Proofs.Room.Q26Mc

/-! Charges for the two uses of a list in a captured frame. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- The pending element has an allocation in the table for its list. Both bounds
are needed since scaling an empty projection can separate the two components. -/
structure PendingBudget (w : World) (ρ : Place) (k : Cnt) : Prop where
  all : AtMost (InstS w ρ) k.ei
  each : AtMost (InstS w ρ) k.ee
  nonempty : 0 < k.el
  families : ∀ rec, FamsAt w rec → ∀ a, rec ρ a → AtMost (FamS a) k.fe

theorem PendingBudget.mono {w ρ k k'} (h : PendingBudget w ρ k) (le : Cnt.Le k k') :
    PendingBudget w ρ k' :=
  ⟨h.all.mono (fun _ z => z) le.2.1, h.each.mono (fun _ z => z) le.2.2.2.1,
    lt_of_lt_of_le h.nonempty le.2.2.1, fun rec hr a ha =>
    (h.families rec hr a ha).mono (fun _ z => z) le.2.2.2.2.2⟩

/-- The accounting for the original list and the accepting interpretation are independent. -/
structure ReadBudget (w : World) (es : List Entry) (π : Place) (k : Cnt) : Prop where
  accepting : CntOK w π k
  pending : ∀ i ρ, ListItemAt es i π (.pending ρ.expr ρ.frame) → PendingBudget w ρ k
  operand : ∀ j, Memo.ofEntries es π = some (.val (.inst j)) → 0 < k.v

theorem ReadBudget.mono {w es π k k'} (h : ReadBudget w es π k) (le : Cnt.Le k k') :
    ReadBudget w es π k' :=
  ⟨h.accepting.mono le, fun i ρ item => (h.pending i ρ item).mono le,
    fun j read => lt_of_lt_of_le (h.operand j read) le.1⟩

/-- Only the original force contributes families at a positive binder. -/
theorem positive_binder_family {w : World} {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k pos : Nat} {t : Thunk} {op : Expr} {ρ : Place}
    (slot : bs[k]? = some ((t,pos),op)) (positive : pos ≠ 0)
    (step : FamStep w ⟨.mk i bs ow,.binder k⟩ ρ) : t = .pending ρ.expr ρ.frame := by
  have read := (famStep_flows rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) step).1
  cases read with
  | step hA _ mem =>
    cases hA with
    | step hs =>
      cases hs with
      | binder ht force =>
        simp only [Frame.binders, Frame.bound, List.getElem?_map, slot, Option.map_some, Option.some.injEq] at ht
        cases ht
        cases force with
        | ready => simp at mem
        | pending => cases List.mem_singleton.mp mem; rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | listOf hb | body hb => cases hb
  | element hk _ =>
    simp only [Frame.bound, slot, Option.some.injEq, Prod.mk.injEq] at hk
    exact (positive hk.1.2).elim
  | pick hx => cases hx
  | keyElem hx | keyPlace hx => rcases hx with h | h <;> cases h

/-- A binder may have no source entry. The accepting case uses the semantic
aggregate, and the original positive case uses only the indexed pending force. -/
theorem binder_budget {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k pos : Nat} {t : Thunk} {op src b : Expr} {K : Cnt}
    (hS : Setup c A L) (slot : bs[k]? = some ((t,pos),op)) (body : op.bodyOp? = some (src,b))
    (good : GoodP (c.accepting A L) A ⟨.mk i bs ow, .binder k⟩)
    (origin : LegitBind (c.accepting A L) (outside i bs ow k) op t pos ∨
      SelectedEntry es (outside i bs ow k) op t pos)
    (budget : ReadBudget (c.accepting A L) es ⟨outside i bs ow k,src⟩ K)
    (mode : Bool) (concrete : mode = true → pos ≠ 0) :
    let w := c.accepting A L
    CntOK w ⟨.mk i bs ow,.binder k⟩
      ⟨1 + (if mode then K.ee else K.ei), 0, 0,
       1 + (if mode then K.fe else K.el * K.fe), 0, 0⟩ := by
  intro w
  let F := famW_accepting hS
  rcases origin with legit | ⟨src', b', hb, e, mem, loc, v, ts, q, val, ls, atItem, posEq⟩
  · cases mode
    · exact cntOK_binder F good slot body legit budget.accepting
    · exact cntOK_binderC F good slot body legit (concrete rfl) budget.accepting
  rw [body] at hb
  cases hb
  have positive : pos ≠ 0 := by omega
  have noneElem := elemExpr_noElem F.hyp good (by simp [ElemExpr])
  have noLists : ∀ n, AtMost (ElemInst w ⟨.mk i bs ow,.binder k⟩) n := fun _ =>
    AtMost.none (S := ElemInst w ⟨.mk i bs ow,.binder k⟩) (fun _ ⟨t, h, _⟩ => noneElem t h) _
  have noPlaces : ∀ n, AtMost (ElemPl w ⟨.mk i bs ow,.binder k⟩) n := fun _ =>
    AtMost.none (fun _ h => noneElem _ h) _
  cases t with
  | ready v =>
    refine ⟨⟨tInst_ready_le.mono (fun _ h => positive_binder slot positive h) (Nat.le_add_right _ _),
      noLists _, noPlaces _, fun t h => (noneElem t h).elim⟩,
      pending_empty (fun _ h => noneElem _ h), fun _ _ _ => Nat.le_add_right _ _,
      fun rec hr a ha => ?_, fun _ _ _ h => (noneElem _ h).elim⟩
    exact (fams_self hr ha fun _ step => by cases positive_binder_family slot positive step).mono
      (fun _ z => z) (Nat.le_add_right _ _)
  | pending x Ψ =>
    obtain ⟨idx, index⟩ := List.mem_iff_getElem?.mp mem
    have cap := budget.pending idx ⟨Ψ,x⟩ ⟨e, v, ts, q, index, loc, val, ls, atItem⟩
    have inst : AtMost (InstS w ⟨Ψ,x⟩) (if mode then K.ee else K.ei) := by
      cases mode <;> first | exact cap.all | exact cap.each
    refine ⟨⟨inst.mono (positive_pending_instances slot positive).subset (Nat.le_add_left _ _),
      noLists _, noPlaces _, fun t h => (noneElem t h).elim⟩,
      pending_empty (fun _ h => noneElem _ h), fun _ _ _ => Nat.le_add_right _ _,
      fun rec hr a ha => ?_, fun _ _ _ h => (noneElem _ h).elim⟩
    have fits := fams_le (G := {ρ : Place | ρ = ⟨Ψ,x⟩}) hr ha
      (fun ρ step => by
        obtain ⟨ex, fr⟩ := Thunk.pending.inj (positive_binder_family slot positive step)
        cases ρ; simp_all)
      (fun f => famU_one (f := f) (cap.families rec hr))
    apply fits.mono (fun _ z => z)
    cases mode
    · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_comm] using
        Nat.add_le_add_right (Nat.le_mul_of_pos_left K.fe cap.nonempty) 1
    · simp [Nat.add_comm]

end Lemma.Link.RoomCount.MustSplit
