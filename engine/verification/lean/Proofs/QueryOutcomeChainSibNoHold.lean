module
public import Proofs.QueryOutcomeChainSibArg

/-! Part OE of goal 5, run 28, step (c), third part: **`NoHold` of every frame of the world**
(`OutcomeSib.noHold_all`), **the argument case** (`OutcomeSib.sib_arg`) and **`SibG` of every
frame of the world** (`OutcomeSib.sib_all`).

The argument case: an argument of the instance of `K` (made by an application in a frame `Φ`) is
pending in `Φ`; if it holds a frame of a sibling `i'` with the owner of `K`, `i'` is made in the
accepting world, by an application in a frame `M'` whose path has the skeleton of that of `Φ`. They
have one definition (`madeX_def`), so one owner and operators (`apply_key_unique`); `Φ` holds a frame
of `M'` with its owner, so `M'` has the path of `Φ` (`SibG Φ`, smaller) and is `Φ` but for its
binders (`madeX_unique`); then `Φ` holds an instance made on the path of an application of a frame
parallel to it, which `NoHold Φ` rules out. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand QueryFinitePattern
  OutcomeReach

variable {w : World} {A : Annotations} {c : Ctx} {L : Limits}

/-- **`F` holds no instance on the path of an application made in a frame parallel to `F`**: with
the instance and the owner of `F`, whose binders end in binders with the operators of those of
`F`. -/
def NoHold (c : Ctx) (A : Annotations) (L : Limits) (F : Frame) : Prop :=
  ∀ (Y : Instance) (G : Frame) (zs R : List ((Thunk × Nat) × Expr)),
    MakerOf (c.accepting A L) A (SrcC (c.accepting A L) A c L) Y G →
    G.instance = F.instance → G.owner = F.owner → G.bound = zs ++ R →
    R.map (·.2) = F.bound.map (·.2) → FrameOwn.HoldF (avoidI Y) F

theorem split_getElem {γ : Type} {R : List γ} {k : Nat} {r : γ} (h : R[k]? = some r) :
    R = R.take k ++ r :: R.drop (k + 1) := by
  rw [← drop_cons_of_getElem? h, List.take_append_drop]

theorem prefix_of_makerOf {w' : World} {Src : Place → Value → Prop} {X : Instance} {M : Frame}
    (h : MakerOf w' A Src X M) : M.instance.path <+: X.path := by
  obtain ⟨f, n, args, rfl, -⟩ := h
  rw [appInstW_path, List.append_assoc]
  exact List.prefix_append _ _

/-- **The step of `NoHold`.** -/
theorem noHold_step (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) {F : Frame}
    (hF : FrameHold.HoldF (madeXC w A c L) F) (hg : GoodF w A F)
    (IH : ∀ F' : Frame, sizeOf F' < sizeOf F → FrameHold.HoldF (madeXC w A c L) F' →
      GoodF w A F' → NoHold c A L F') :
    NoHold c A L F := by
  intro Y G zs R hM hGi hGo hGb hR
  by_contra hn
  rcases not_holdF_avoidI hn with hpre | ⟨a, ha, hna⟩ | ⟨k, bb, hk, hnb⟩
  · obtain ⟨f, n, args, hY, -⟩ := hM
    have h2 := hpre.length_le
    rw [hY, appInstW_path, hGi] at h2
    simp at h2
  · obtain ⟨i, bs, o⟩ := F
    have hmx : MadeX w A (SrcI w A c L) i := madeX_of hF
    change a ∈ i.arguments at ha
    change G.instance = i at hGi
    cases hmx with
    | root => simp [Instance.arguments] at ha
    | row => simp [Instance.arguments] at ha
    | rootRow => simp [Instance.arguments] at ha
    | @app M2 f2 n2 args2 hg2 hI2 hRg2 hi2 =>
      have hIa : FrameHold.HoldT (madeXC w A c L) a.2 := holdI_arg hF.instance' ha
      have hsa := List.sizeOf_lt_of_mem ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      have hM2 : ¬ FrameOwn.HoldF (avoidI Y) M2 := fun h => hna (.pending h)
      have hPY : (appInstW M2 f2 n2 args2).path <+: Y.path := by
        rw [← hGi]; exact prefix_of_makerOf hM
      have hM2' : ¬ FrameOwn.HoldF (avoidI (appInstW M2 f2 n2 args2)) M2 := fun h =>
        hM2 (FrameOwn.HoldF.mono (C := avoidI (appInstW M2 f2 n2 args2)) (C' := avoidI Y)
          (fun J hJ hYJ => hJ (hPY.trans hYJ)) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => trivial) h)
      have hF2 : FrameHold.HoldF (madeXC w A c L) M2 := by
        cases hIa with
        | pending h => exact h
      have hlt : sizeOf M2 < sizeOf (Frame.mk (appInstW M2 f2 n2 args2) bs o) := by
        simp only [appInstW, Instance.arguments, Frame.mk.sizeOf_spec, Instance.mk.sizeOf_spec,
          Prod.mk.sizeOf_spec, Thunk.pending.sizeOf_spec] at hsa ⊢
        omega
      exact hM2' (IH M2 hlt hF2 (goodP_frame hg2) _ M2 [] M2.bound (makerOf_acc hS hw hg2 hI2 hi2)
        rfl rfl rfl rfl)
  · obtain ⟨⟨t, j⟩, op⟩ := bb
    obtain ⟨i, bs, o⟩ := F
    simp only [Frame.instance, Frame.owner, Frame.bound] at hk hnb hGi hGo hR
    have hlt := sizeOf_outside_lt (i := i) (o := o) hk
    have hFo := holdF_outside hF k
    have hgo := goodF_outside hg k
    have hR' : (R.drop (k + 1)).map (·.2) = (outside i bs o k).bound.map (·.2) := by
      show (R.drop (k + 1)).map (·.2) = (bs.drop (k + 1)).map (·.2)
      rw [List.map_drop, hR, List.map_drop]
    have hout : ¬ FrameOwn.HoldF (avoidI Y) (outside i bs o k) → False := fun hno =>
      hno (IH _ hlt hFo hgo Y G (zs ++ R.take (k + 1)) (R.drop (k + 1)) hM hGi hGo
        (by rw [hGb, List.append_assoc, List.take_append_drop]) hR')
    have hB : GoodB w A i bs o k t j op := by
      cases hg with
      | mk _ hb => exact hb k t j op hk
    cases hB with
    | zero hbo hgl => exact hout fun h => hnb (.pending h)
    | @pos _ _ _ _ _ _ _ l0 b0 hbo0 hj ht0 =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨l, b', v, ts, hbo, hsrc, hv, htj⟩ := (hF.binds k _ hk).2 j' rfl
      have hmem := List.mem_of_getElem? htj
      obtain ⟨⟨β', op'⟩, hrk, hr2⟩ : ∃ r : (Thunk × Nat) × Expr, R[k]? = some r ∧ r.2 = op := by
        have h1 : (R.map (·.2))[k]? = some op := by rw [hR, List.getElem?_map, hk]; rfl
        rw [List.getElem?_map] at h1
        cases hr : R[k]? with
        | none => rw [hr] at h1; cases h1
        | some r =>
          rw [hr] at h1
          exact ⟨r, rfl, Option.some.inj h1⟩
      simp only at hr2
      subst hr2
      have hGb2 : G.bound = (zs ++ R.take k) ++ (β', op') :: R.drop (k + 1) := by
        rw [hGb, List.append_assoc, ← split_getElem hrk]
      have hTw : ∀ π r l, TiedW (c.accepting A L) A π r l → TiedW (c.widening A L) A π r l :=
        fun π r l h => by rwa [RKA.tied_eq (twin_wa c A L)] at h
      rcases hsrc with ⟨hgκ, -, hmo⟩ | ⟨-, -, hsw, hW⟩
      · rcases hw with rfl | rfl
        · exact hout (elem_ancHeld (TS.hyp_widening hS (chOf c A L)) hTw hbo hgκ
            (provW_madeXC hS hFo) ((sib_hold_wa hS _ hgκ hFo).2 t (.list hmo hv hmem)) hM hGi hGo
            hGb2 hR' hnb)
        · exact hout (elem_ancHeld (TS.hyp_accepting hS (chOfA c A L)) (fun _ _ _ h => h) hbo hgκ
            (provW_madeXC hS hFo)
            ((sib_hold (env_accepting hS) (pinS_srcC hS (.inr rfl) pinCross)
              (TS.hyp_accepting hS (chOfA c A L)) _ hgκ hFo).2 t (.list hmo hv hmem))
            hM hGi hGo hGb2 hR' hnb)
      · have hFoW := madeXC_wid_of_W hW
        exact hout (elem_ancHeld (TS.hyp_widening hS (chOf c A L)) hTw hbo hsw.1
          (provW_madeXC hS hFoW) ((sib_hold_wa hS _ hsw.1 hFoW).2 t (.list hsw.2.2 hv hmem)) hM hGi
          hGo hGb2 hR' hnb)

/-- **`NoHold` of every frame of the world that satisfies `madeXC` and is good.** -/
theorem noHold_all (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) (F : Frame)
    (hF : FrameHold.HoldF (madeXC w A c L) F) (hg : GoodF w A F) : NoHold c A L F := by
  suffices h : ∀ n (F : Frame), sizeOf F < n → FrameHold.HoldF (madeXC w A c L) F →
      GoodF w A F → NoHold c A L F from h _ F (Nat.lt_succ_self _) hF hg
  intro n
  induction n with
  | zero => intro F h; omega
  | succ n ih =>
    intro F hlt hF hg
    exact noHold_step hS hw hF hg fun F' h' => ih F' (by omega)

end OutcomeSib

end Lemma.Ir
