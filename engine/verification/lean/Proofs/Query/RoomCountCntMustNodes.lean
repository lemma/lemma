module
public import Proofs.Query.RoomCountCntPos
public import Proofs.Query.RoomCountMustRoom

/-! Layer 9 of the room (route B), CNT for `must`: **`MustExtraNodes` from the occurrence at the
position of the node** (`mustExtraNodes_of`), up to one named premise (`MustSites`).

A place of `must` lifted (`liftFM`) into a node of the bound over `MfM` is a frame of `PosInv` at the
planner's occurrence at the node's position (`rootNodes_pos` with the lift `liftFM`, `liftOK_liftFM`).
At a projection its operand is a part in the same frame (`OccR.part`); its concrete count
(`cnt_structC`, `conc = true`, the environment `C` of the occurrence) bounds the instances the operand
may be (`CntB.v`), and that count is `kidCnt .. true x.2.C x.2.e x.2.a 0`.

CNT's soundness holds at a site (`Site`): the frame good and legit in the world of the run
(`LegitA`: every binder a `LegitBind` of that world), and the concrete count at a concrete frame
(no binder at the position `0`). The frames of `must` hold `LegitM` (a binder may be the answer's,
`EntryBind`, legit in the widening world), and a canonical place of `must` may be at a frame with a
binder at `0` (`LegitBind` at `0` when the list may be `present` in the accepting world). Those two
facts at the projections of `s` are the named premise `MustSites`. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.QueryDepthW.QueryTwo

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **Named premise**: every canonical place of `must` at a projection is at a frame legit in the
accepting world (`LegitA`) with no binder at the position `0` (`Concrete`). -/
def MustSites (c : Ctx) (A : Annotations) (L : Limits) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) : Prop :=
  ∀ π, π ∈ KCanon .must (c.accepting A L) ch π₀ rec → ∀ e' l ds ty, π.expr = .project e' l ds ty →
    HoldF (LegitA (c.accepting A L) A) π.frame ∧ Concrete π.frame

/-- **The concrete count of the operand of a projection at the position of its node**: at a node
paired with its occurrence, a good place at a projection, lifted into the node, at a legit
concrete frame, has its operand's instances within `kidCnt .. true C .. 0`. -/
theorem kid0_pos {w : World} (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) {lf : Frame → Frame}
    {n : Expr × Nat × Bool × Ann × Finset Frame} {o : Occ} (hx : NodePos w A lf n o)
    {Φ : Frame} (hΦ : Φ ∈ n.2.2.2.2) {π : Place} (hl : lf π.frame = Φ) (he : π.expr = n.1)
    (hg : GoodP w A π) (hH : HoldF (LegitA w A) π.frame) (hcon : Concrete π.frame)
    {e' : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} (hp : π.expr = .project e' l ds ty) :
    AtMost (InstS w ⟨π.frame, e'⟩) (kidCnt w.ctx.prog A N true o.C o.e o.a 0).v := by
  obtain ⟨he', ha, hP⟩ := hx
  have hex : π.expr = o.e := he.trans he'
  obtain ⟨hd, Γ, ns, os, hocc, hF, hW, hC⟩ :=
    hP Φ hΦ π.frame hl hg.inv.2 hH (RoomCount.goodP_instTyW hg)
  rw [← hex, hp] at hocc
  have hlen := (hocc.ranked F.hyp.setup.planned.haccepted.hranked).length_eq
  simp only [Expr.parts, List.length_singleton] at hlen
  obtain ⟨pa, hpa⟩ := List.length_eq_one_iff.mp hlen
  have hpart : (e', pa) ∈ (Expr.project e' l ds ty).parts.zip o.a.parts := by
    simp [Expr.parts, hpa]
  have hocc' := OccR.part hocc hpart (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
  have S : Site w A π.frame os e' pa := ⟨⟨Γ, ns, hd ▸ hocc', hF⟩, hg.inv.2, hH⟩
  have hin : Inner w.ctx.prog A π.frame.instance.definition e' pa := by
    rw [hd]
    exact occR_part_inner hocc hpart
  have hk := cnt_structC F N hN _ true e' pa o.C π.frame os pa True (Nat.lt_succ_self _) S
    (notAbove_refl _) (hC hcon pa) (Or.inr hin) fun _ => hcon
  have hkid : kidCnt w.ctx.prog A N true o.C o.e o.a 0 = cntB w.ctx.prog A N true o.C e' pa := by
    rw [← hex, hp]
    simp [kidCnt, Expr.parts, hpa]
  rw [hkid]
  exact hk.v

/-- **`MustExtraNodes` from the positional counts**, given `MustSites`. -/
theorem mustExtraNodes_of (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (hsite : MustSites c A L ch e.place rec) : MustExtraNodes c A L ch e.place rec := by
  have F := famW_accepting (A := A) (L := L) hS
  have hN : ∀ (key : Key) n, (c.accepting A L).ctx.req key = some (.rows n) → n ≤ L.rows :=
    fun _ _ h => by cases h
  intro s hs b d D hD ro hro x hx π hπ Φ hΦ hl e' l ds ty hp
  have hpos := rootNodes_pos F L.rows hN (le_refl _) false (MfM c A L)
    (liftOK_liftFM (c.accepting A L)) hD hro
    (instSMb_defn (w := c.accepting A L) (w' := c.widening A L) (A := A) b s d)
    (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d)
  have hxp := forall₂_mem_zip hpos x hx
  have hK := hs π hπ
  have hg := (ids_cwm_accepting hS hT he hch hrep hK.1).1
  obtain ⟨hH, hcon⟩ := hsite π hK e' l ds ty hp
  have hlf : liftFM (c.accepting A L) π.frame = Φ := congrArg Place.frame hl
  have hex : π.expr = x.1.1 := congrArg Place.expr hl
  obtain ⟨t, hts, hcard⟩ := kid0_pos F L.rows hN hxp hΦ hlf hex hg hH hcon hp
  have hfin : (InstS (c.accepting A L) ⟨π.frame, e'⟩).Finite :=
    Set.Finite.subset t.finite_toSet fun j hj => hts j hj
  calc Set.ncard {j : Instance | MayOut (c.accepting A L) ⟨π.frame, e'⟩ (.val (.inst j))}
      = Set.ncard (InstS (c.accepting A L) ⟨π.frame, e'⟩) := rfl
    _ ≤ t.card := by
        rw [Set.ncard_eq_toFinset_card _ hfin]
        exact Finset.card_le_card fun j hj => hts j ((Set.Finite.mem_toFinset hfin).mp hj)
    _ ≤ _ := hcard

end Lemma.Link.RoomCount.CntS
