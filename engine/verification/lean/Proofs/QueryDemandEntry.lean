module
public import Proofs.QueryDemandRegionDem

/-! The entry premise of the demand (item 1): the place of every entry of an answer of
`total` is in a frame that satisfies the check of the regions (`Region`), in the world of the
requests that widen the request and in the world of the requests that a plan may accept.

The instances of an answer are at the sites of the paths they stand for (`MS`), and no path of them
has a root: an application adds positions after an application, a row of a request adds a position
of at least 1, so no label is followed by the position `0` (`rootAt_app`, `rootAt_row`). With no root
on a path, the check of the regions is the check of the sites. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {C C' : Check}

/-! ## A stronger check holds where a weaker one is asked -/

mutual

theorem hold_monoV (hi : ∀ i, C.inst i → C'.inst i) (hb : ∀ i t, C.inst i → C.bind i t → C'.bind i t)
    {v : Value} (h : HoldV C v) : HoldV C' v :=
  match h with
  | .bool b => HoldV.bool b
  | .num q => HoldV.num q
  | .amt q m => HoldV.amt q m
  | .radical x d => HoldV.radical x d
  | .text s => HoldV.text s
  | .range ha hb' => HoldV.range (hold_monoV hi hb ha) (hold_monoV hi hb hb')
  | .list ht => HoldV.list fun t htm => hold_monoT hi hb (ht t htm)
  | .inst hI => HoldV.inst (hold_monoI hi hb hI)
  | .keyed hr hv => HoldV.keyed (fun r hrm => hold_monoI hi hb (hr r hrm))
      (fun r hrm p hp => hold_monoV hi hb (hv r hrm p hp))
termination_by structural h

theorem hold_monoT (hi : ∀ i, C.inst i → C'.inst i) (hb : ∀ i t, C.inst i → C.bind i t → C'.bind i t)
    {t : Thunk} (h : HoldT C t) : HoldT C' t :=
  match h with
  | .ready hv => HoldT.ready (hold_monoV hi hb hv)
  | .pending hF => HoldT.pending (hold_monoF hi hb hF)
termination_by structural h

theorem hold_monoI (hi : ∀ i, C.inst i → C'.inst i) (hb : ∀ i t, C.inst i → C.bind i t → C'.bind i t)
    {i : Instance} (h : HoldI C i) : HoldI C' i :=
  match h with
  | .mk hc ha => HoldI.mk (hi _ hc) fun a ham => hold_monoT hi hb (ha a ham)
termination_by structural h

theorem hold_monoF (hi : ∀ i, C.inst i → C'.inst i) (hb : ∀ i t, C.inst i → C.bind i t → C'.bind i t)
    {Φ : Frame} (h : HoldF C Φ) : HoldF C' Φ :=
  match h with
  | .mk hI ht hc => HoldF.mk (hold_monoI hi hb hI) (fun b hbm => hold_monoT hi hb (ht b hbm))
      (fun b hbm => hb _ _ (HoldI.holds hI) (hc b hbm))
termination_by structural h

end

/-! ## The check of the answers -/

/-- The check of an instance of an answer: at the site of every path its path stands for, and no
root on its path. -/
def NoRoot (ev : Evidence) (d : Nat) (p : Key) : Prop := MS ev d p ∧ ∀ n, ¬ RootAt p n

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- **The frame of every entry of an answer of `total` satisfies the check of the answers.** -/
theorem entry_noRoot (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : AtF (NoRoot c.evidence) e.place.frame := by
  have hA := hT.1
  refine hold_all' hA (TotalLaw.placedIn hT)
    (AtI.mk ⟨ms_root c, fun _ h => no_root_nil h⟩ (by simp))
    (fun i x hi hM hF => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    _ _ (List.mem_iff_getElem?.mp he).choose_spec
  have hg : GoodP (c.widening A L) A ⟨x.place.frame, x.place.expr⟩ :=
    answer_good_widening hS (chOf c A L) hT x (List.mem_of_getElem? hi)
  refine step_at (G := NoRoot c.evidence) ⟨ms_root c, fun _ h => no_root_nil h⟩ ?_ ?_ hM hF
    (hA.2 i x hi)
  · intro f n args hx
    rw [hx] at hg
    have hI := hF.instance'.holds
    refine ⟨ms_apply (w := c.widening A L) hS hg hI.1, fun k hk => ?_⟩
    exact hI.2 k (rootAt_app hk).2
  · intro l D m dd hD hm hTy j
    have hI := hF.instance'.holds
    refine ⟨ms_row (c := c) (i := x.place.frame.instance) hI.1 hD hm hTy (j + 1), fun k hk => ?_⟩
    rcases rootAt_row hk with ⟨-, h⟩ | ⟨h, -⟩
    · exact hI.2 k h
    · omega

/-- A frame of an answer satisfies the check of the regions of a world of its evidence. -/
theorem noRoot_region {w : World} {Φ : Frame} (h : AtF (NoRoot w.ctx.evidence) Φ) :
    HoldF (Region w) Φ :=
  hold_monoF (C := Check.site (NoRoot w.ctx.evidence)) (C' := Region w)
    (fun _ hi => ⟨hi.1, fun n hn => (hi.2 n hn).elim, fun n hn => (hi.2 n hn).elim⟩)
    (fun _ _ hi _ n hn => (hi.2 n hn).elim) h

/-- **The entry premise, the widening world.** -/
theorem entry_region_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (Region (c.widening A L)) e.place.frame :=
  noRoot_region (w := c.widening A L) (entry_noRoot hS hT he)

/-- **The entry premise, the accepting world.** -/
theorem entry_region_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (Region (c.accepting A L)) e.place.frame :=
  have h : AtF (NoRoot c.evidence) e.place.frame := entry_noRoot hS hT he
  noRoot_region (w := c.accepting A L) h

end Demand

end Lemma.Ir
