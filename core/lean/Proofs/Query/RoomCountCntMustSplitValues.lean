module
public import Proofs.Query.RoomCountCntMustNodes
public import Proofs.Query.RoomCountCntMustSplitOrigin

/-! Value bounds at a projection and provenance of its original frame. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.OutcomeChain CntS

variable {w w' : World} {A : Annotations} {L : Limits}

/-- A finite cover of the instances of the actual operand bounds the pushes
at its projection. -/
theorem nd_of_operand {π : Place} {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {m : Nat}
    (hp : π.expr = .project p l ds ty) (h : AtMost (InstS w ⟨π.frame, p⟩) m) :
    QueryMust.nd w π ≤ m := by
  obtain ⟨s, hs, hc⟩ := h
  rw [QueryMust.nd, hp]
  exact (Set.ncard_le_ncard (t := (s : Set Instance)) (fun j hj => hs j hj) s.finite_toSet).trans
    ((Set.ncard_coe_finset s).le.trans hc)

/-- Both operand bounds at its own position. The abstract bound also applies at a zero binder. -/
theorem projection_pos (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {lf : Frame → Frame} {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ}
    (hx : NodePos w A lf n o) {π : Place} (hf : lf π.frame ∈ n.2.2.2.2)
    (he : π.expr = n.1) (hg : GoodP w A π) (hl : HoldF (LegitA w A) π.frame)
    {p : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} (hp : π.expr = .project p l ds ty) :
    QueryMust.nd w π ≤ (o.kidW w.ctx.prog A N 0).v ∧
      (Concrete π.frame → QueryMust.nd w π ≤ (o.kidC w.ctx.prog A N 0).v) := by
  have hex := he.trans hx.1
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ :=
    hx.2.2 _ hf _ rfl hg.inv.2 hl (goodP_instTyW hg)
  rw [← hex, hp] at hocc
  obtain ⟨pa, hpa⟩ := one_part (hocc.ranked F.hyp.setup.planned.haccepted.hranked).length_eq
  have hpart : (p, pa) ∈ (Expr.project p l ds ty).parts.zip o.a.parts := by simp [Expr.parts, hpa]
  have hocc' := OccR.part hocc hpart rfl id
  have site : Site w A π.frame os p pa := ⟨⟨Γ, ns, hd ▸ hocc', hF⟩, hg.inv.2, hl⟩
  have ha := cnt_struct F N hN _ p pa o.W _ os pa True (Nat.lt_succ_self _)
    site (notAbove_refl _) (hW pa) (Or.inl trivial)
  refine ⟨nd_of_operand hp ?_, fun hc => nd_of_operand hp (kid0_pos F N hN hx hf rfl he hg hl hc hp)⟩
  simpa [Occ.kidW, kidCnt, cntB, ← hex, hp, Expr.parts, hpa] using ha.v

/-- A positive binder holding a ready answer element costs at most one instance in either
mode, even when its list changes in the accepting world. -/
theorem ready_binder_projection {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k j : Nat} {v : Value} {op : Expr}
    (hk : bs[k]? = some ((.ready v, j), op)) (hp : j ≠ 0) (l : Nat) (ds : Finset Nat) (ty : Ty) :
    QueryMust.nd w ⟨.mk i bs ow, .project (.binder k) l ds ty⟩ ≤ 1 := by
  exact nd_of_operand rfl (tInst_ready_le.mono (fun _ hz => positive_binder hk hp hz) le_rfl)

/-- At the binder projection itself both operand charges include one instance,
independently of every enclosing binder position. -/
theorem singleton_binder_counts {π : Place} {o : Occ} {k l : Nat} {ds : Finset Nat} {ty : Ty}
    (hp : π.expr = .project (.binder k) l ds ty) (ho : o.e = π.expr) (N : Nat)
    (h : AtMost (InstS w ⟨π.frame, .binder k⟩) 1) :
    QueryMust.nd w π ≤ (o.kidC w.ctx.prog A N 0).v ∧
      QueryMust.nd w π ≤ (o.kidW w.ctx.prog A N 0).v := by
  have hn := nd_of_operand hp h
  constructor <;> apply hn.trans <;>
    simp [Occ.kidC, Occ.kidW, kidCnt, ho, hp, Expr.parts, cntB, cntF]

/-- A foreign binder either fits both charges of this exact projection, or
its selected element is pending at an accepting-changing literal item or map
body. Changes of the operator's list alone cannot cause a shortfall. -/
theorem foreign_projection_cases {c : Ctx} (hS : Setup c A L)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j : Nat} {t : Thunk} {op : Expr}
    (hk : bs[k]? = some ((t, j), op)) (hg : GoodF (c.accepting A L) A (.mk i bs ow))
    (h : LPBindM (c.accepting A L) (c.widening A L) A (outside i bs ow k) op t j)
    (foreign : ¬ LegitBind (c.accepting A L) (outside i bs ow k) op t j)
    (l : Nat) (ds : Finset Nat) (ty : Ty) {o : Occ} (he : o.e = .project (.binder k) l ds ty) :
    let w := c.accepting A L
    let π : Place := ⟨.mk i bs ow, o.e⟩
    (QueryMust.nd w π ≤ (o.kidC c.prog A L.rows 0).v ∧
      QueryMust.nd w π ≤ (o.kidW c.prog A L.rows 0).v) ∨
      ∃ x Ψ, t = .pending x Ψ ∧ w.Changes ⟨Ψ, x⟩ ∧
        ThunkProv.ElemSite (c.widening A L) A x Ψ ∧ ThunkProv.ElemSite w A x Ψ := by
  intro w π
  have hp := (h.2.1.resolve_left foreign).1
  have charge (hc : AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) 1) :=
    singleton_binder_counts (A := A) (π := π) (o := o) he rfl L.rows hc
  cases t with
  | ready v =>
    exact Or.inl (charge (tInst_ready_le.mono (fun _ hz => positive_binder hk hp hz) le_rfl))
  | pending x Ψ =>
    by_cases hn : w.Changes ⟨Ψ, x⟩
    · exact Or.inr ⟨x, Ψ, rfl, hn, foreignPendingSite hS h foreign⟩
    · exact Or.inl (charge (pinned_pending_binder (famW_accepting hS) hg hk hp hn))

/-- At the occurrence of the captured expression, count the selected thunk in its
own original frame. Concreteness for this local estimate concerns that frame. -/
theorem pending_binder_at_origin (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N)
    {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k j : Nat}
    {x op : Expr} {Ψ : Frame} (hk : bs[k]? = some ((.pending x Ψ, j), op)) (hp : j ≠ 0)
    {lf : Frame → Frame} {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ}
    (hn : NodePos w A lf n o) (hf : lf Ψ ∈ n.2.2.2.2) (he : x = n.1)
    (hg : GoodP w A ⟨Ψ, x⟩) (hl : HoldF (LegitA w A) Ψ) (hx : ¬ x.IsSizeOf) :
    AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) (cnt w.ctx.prog A N o.W o.e o.a).v ∧
      (Concrete Ψ → AtMost (InstS w ⟨.mk i bs ow, .binder k⟩)
        (cntB w.ctx.prog A N true o.C o.e o.a).v) := by
  obtain ⟨hw, hc⟩ := cntOK_pos F N hN hn hf rfl he hg hl hx
  exact ⟨pending_binder_bound hk hp hw.v, fun h => pending_binder_bound hk hp (hc h).v⟩

end Lemma.Link.RoomCount.MustSplit
