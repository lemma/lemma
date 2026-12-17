module
public import Proofs.Query.RoomCountCntPos
public import Proofs.Query.RoomCountThunkProv
public import Proofs.Query.RoomCountRenOwnM

/-! Application and binder provenance in a mixed-world must frame. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.BoundProof
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.OutcomeChain Lemma.Ir.QueryDepthW.QueryTwo CntS

variable {w w' : World} {A : Annotations} {L : Limits}

/-- The maker recorded in either must family identifies a pending argument's application. -/
theorem argApp_of_madeLM {i : Instance} (h : MadeLM w w' A i) : ArgApp w A i := by
  intro l x Ψ hx
  cases h with
  | root => simp [argument_nil] at hx
  | row => simp [argument_nil] at hx
  | @app Φ f n args hg hF hi =>
    obtain ⟨x', hmem, he⟩ := argument_of_map hx
    cases he
    exact ⟨n, args, hmem, hg⟩

/-- Combine the application origins from the run with accepting-world binder provenance,
including the frames captured by pending thunks and application arguments. -/
theorem siteFrame {Φ : Frame} (hm : HoldF (CWM w w' A) Φ) (hl : HoldF (Legit w) Φ) :
    HoldF (LegitA w A) Φ := by
  induction hm using HoldF.rec
    (motive_1 := fun v _ => HoldV (Legit w) v → HoldV (LegitA w A) v)
    (motive_2 := fun t _ => HoldT (Legit w) t → HoldT (LegitA w A) t)
    (motive_3 := fun i _ => HoldI (Legit w) i → HoldI (LegitA w A) i) with
  | bool | num | amt | radical | text => constructor
  | range _ _ ih₁ ih₂ => rename_i h; cases h with | range a b => exact .range (ih₁ a) (ih₂ b)
  | list _ ih => rename_i h; cases h with | list ht => exact .list (fun t h => ih t h (ht t h))
  | inst _ ih => rename_i h; cases h with | inst hi => exact .inst (ih hi)
  | keyed _ _ ihr ihv =>
    rename_i h
    cases h with
    | keyed hr hv =>
      exact .keyed (fun r h => ihr r h (hr r h)) (fun r h v hv' => ihv r h v hv' (hv r h v hv'))
  | ready _ ih => rename_i h; cases h with | ready hv => exact .ready (ih hv)
  | pending _ ih => rename_i h; cases h with | pending hf => exact .pending (ih hf)
  | mk hi _ ih =>
    rename_i h
    cases h with
    | mk _ ht => exact .mk (argApp_of_madeLM hi.1) (fun a h => ih a h (ht a h))
  | _ =>
    rename_i ihi iht
    intro hl
    cases hl with
    | mk hi ht hb => exact .mk (ihi hi) (fun b h => iht b h (ht b h)) hb

/-- A positive binder forces its particular thunk, including a thunk selected by the answer
in the widening world. Its evaluation takes place in the world of the projection. -/
theorem positive_binder {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k j : Nat} {t : Thunk} {op : Expr} (hk : bs[k]? = some ((t, j), op)) (hp : j ≠ 0) :
    InstS w ⟨.mk i bs ow, .binder k⟩ ⊆ TInst w t := by
  intro inst h
  rcases inst_step h with ⟨M, rs, hA, hr⟩ | ⟨Φ', k', l', Ψ, op', t', h', hk', ht', hf'⟩ |
      ⟨_, _, _, _, h', hx, -⟩ | ⟨_, _, _, h'⟩
  · cases hA with
    | step hs he =>
      cases hs with
      | binder ht hF =>
        simp only [Frame.binders, Frame.bound, List.getElem?_map, hk, Option.map_some,
          Option.some.injEq] at ht
        subst ht
        exact (forceOutC_of_forces hF (fun y hy => hy) hr).1
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · simp only [Place.mk.injEq, Expr.binder.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp only [Frame.bound, hk, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk'
    exact absurd rfl hp
  · cases h'
    simp [Expr.picksFrom?] at hx
  · cases h'

/-- The selected thunk keeps its captured frame when it is forced. The bound
may be computed in that frame even when its enclosing list changes. -/
theorem pending_binder_bound {i : Instance} {bs : List ((Thunk × Nat) × Expr)}
    {ow : Option Nat} {k j m : Nat} {x op : Expr} {Ψ : Frame}
    (hk : bs[k]? = some ((.pending x Ψ, j), op)) (hp : j ≠ 0)
    (h : AtMost (InstS w ⟨Ψ, x⟩) m) : AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) m := by
  rw [← tInst_pending] at h
  exact h.mono (fun _ hz => positive_binder hk hp hz) le_rfl

/-- At a positive binder a pinned captured expression supplies at most one
instance. Goodness of that expression follows from the original frame. -/
theorem pinned_pending_binder (F : FamWorld w A L) {i : Instance}
    {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k j : Nat} {x op : Expr} {Ψ : Frame}
    (hg : GoodF w A (.mk i bs ow)) (hk : bs[k]? = some ((.pending x Ψ, j), op)) (hp : j ≠ 0)
    (hn : ¬ w.Changes ⟨Ψ, x⟩) : AtMost (InstS w ⟨.mk i bs ow, .binder k⟩) 1 := by
  apply pending_binder_bound hk hp
  have hx : GoodP w A ⟨Ψ, x⟩ := by
    cases hg with
    | mk hi hb =>
      cases hb k _ _ _ hk with
      | zero => exact (hp rfl).elim
      | pos hop hj ht => cases ht with | pending h hle => exact h
  apply AtMost.sub_one
  intro a ha b hb
  exact Value.inst.inj (Outcome.val.inj (pinned F hx (fun h => hn (top_changes F hx h)) ha hb))

/-- A binder inherited solely from the answer comes from a pinned widening list at a place
that changes in the accepting world. -/
theorem foreignBinder {c : Ctx} (hS : Setup c A L) {Φ : Frame} {op : Expr} {t : Thunk} {j : Nat}
    (h : LPBindM (c.accepting A L) (c.widening A L) A Φ op t j)
    (foreign : ¬ LegitBind (c.accepting A L) Φ op t j) :
    ∃ l b k v ts, op.bodyOp? = some (l, b) ∧ j = k + 1 ∧
      GoodP (c.widening A L) A ⟨Φ, l⟩ ∧ (c.accepting A L).Changes ⟨Φ, l⟩ ∧
      ¬ (c.widening A L).Changes ⟨Φ, l⟩ ∧ MayOut (c.widening A L) ⟨Φ, l⟩ (.val v) ∧
      v.asList? = some ts ∧ ts[k]? = some t := by
  obtain ⟨hj, -, l, b, hb, hw⟩ := h.2.1.resolve_left foreign
  obtain ⟨l', b', hb', hg⟩ := h.2.2.2.resolve_left foreign
  rw [hb] at hb'
  cases hb'
  rcases hw with ⟨h0, -⟩ | ⟨k, rfl, hn, v, ts, hv, hl, ht⟩
  · exact (hj h0).elim
  · refine ⟨l, b, k, v, ts, hb, rfl, hg, ?_, hn, hv, hl, ht⟩
    by_contra hp
    exact foreign ⟨l, b, hb, Or.inr ⟨k, rfl, hp, v, ts, (cross_out hS hg hp hv).1, hl, ht⟩⟩

/-- A pending element inherited from the answer points back to an actual list literal or map
body. Its instances are those of this captured place when forced in the accepting world. -/
theorem foreignPendingSite {c : Ctx} (hS : Setup c A L) {Φ Ψ : Frame} {op x : Expr} {j : Nat}
    (h : LPBindM (c.accepting A L) (c.widening A L) A Φ op (.pending x Ψ) j)
    (foreign : ¬ LegitBind (c.accepting A L) Φ op (.pending x Ψ) j) :
    ThunkProv.ElemSite (c.widening A L) A x Ψ ∧ ThunkProv.ElemSite (c.accepting A L) A x Ψ := by
  obtain ⟨l, b, k, v, ts, hb, hj, hg, hc, hn, hv, hl, ht⟩ := foreignBinder hS h foreign
  have hs := ThunkProv.mayOut_site (env_widening hS).ranked hg hv hl (List.mem_of_getElem? ht)
  refine ⟨hs, ?_⟩
  rcases hs with ⟨es, ty, he, hg⟩ | ⟨Φ', l', t, j', hf, hg⟩
  · exact Or.inl ⟨es, ty, he, OutcomeSib.goodP_wa hg⟩
  · exact Or.inr ⟨Φ', l', t, j', hf, OutcomeSib.goodP_wa hg⟩

end Lemma.Link.RoomCount.MustSplit
