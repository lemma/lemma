module
public import Proofs.Query.RoomCountMustLift
public import Proofs.Query.RoomCountTotAt

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-15): **the local fields of `TotG` for the
memos of `must`, and the cover**.

- A value `MtM` holds at a lifted frame is the one outcome of a good place with no `present` source
  of the accepting world or of the widening world (`mtM_cases`), and in either world `MtM` holds the
  one outcome of every such place of a frame of `SrcM` (`pinM`). So each local field of `TotG` is
  the length rule of that world at that place (`RoomCountTotAt`).
- The lengths of the arguments are `aLenG (MtM ..) (liftFM ..)`; what the accepting world supplies is
  nothing, at most what `c` supplies (`suppLen_wa`).
- The cover (`cover_must`): every good place in a frame of `LPM` (the frames of the table of
  `must`) whose instance is counted is, lifted (`liftPM`), a place of the nodes over `MfM`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Ir.QueryDepthW.Family

variable {c : Ctx} {A : Annotations} {L : Limits}

/-! ## The values of `MtM` -/

/-- **In each of the two worlds, `MtM` holds the one outcome of every good place with no `present`
source of a frame of `SrcM`, at its lift.** -/
theorem pinM (hS : Setup c A L) {w : World} (hw : w = c.accepting A L ∨ w = c.widening A L)
    {Φ : Frame} (hΦ : SrcM c A L Φ) : PinAt w A (MtM c A L) Φ (liftFM (c.accepting A L) Φ) := by
  rcases hw with rfl | rfl
  · exact fun _ _ hg hnp ho => mtM_pinA hS hΦ hg hnp ho
  · exact fun _ _ hg hnp ho => mtM_pinW hS hΦ hg hnp ho

theorem chWorld_of (hS : Setup c A L) {w : World} (hw : w = c.accepting A L ∨ w = c.widening A L) :
    ChWorld w A L := by
  rcases hw with rfl | rfl
  · exact chWorld_accepting hS
  · exact chWorld_widening hS

theorem prog_of {w : World} (hw : w = c.accepting A L ∨ w = c.widening A L) :
    w.ctx.prog = c.prog := by
  rcases hw with rfl | rfl <;> rfl

/-- **A value `MtM` holds**, in one of the two worlds. -/
theorem mtM_elim (hS : Setup c A L) {Φ' : Frame} {x : Expr} {v : Value}
    (hm : MtM c A L ⟨Φ', x⟩ = some (.val v)) {P : Prop}
    (h : ∀ (w : World) (Φ : Frame), (w = c.accepting A L ∨ w = c.widening A L) → SrcM c A L Φ →
      Φ' = liftFM (c.accepting A L) Φ → GoodP w A ⟨Φ, x⟩ → ¬ MayBePresent w ⟨Φ, x⟩ →
      MayOut w ⟨Φ, x⟩ (.val v) → P) : P := by
  obtain ⟨Φ, hΦ, hf, hc⟩ := mtM_cases hS hm
  rcases hc with ⟨hg, hnp, ho⟩ | ⟨hg, hnp, ho⟩
  · exact h _ Φ (.inl rfl) hΦ hf hg hnp ho
  · exact h _ Φ (.inr rfl) hΦ hf hg hnp ho

/-! ## The local fields of `TotG` -/

/-- What the accepting world supplies of a member: nothing. -/
theorem suppLen_wa (i : Instance) (l : Nat) : suppLen (c.accepting A L).ctx i l = 0 := by
  unfold suppLen
  rfl

section Fields

variable (hS : Setup c A L)
include hS

theorem totM_append (Φ' : Frame) (x y : Expr) :
    lenOf (MtM c A L ⟨Φ', .append x y⟩) ≤
      lenOf (MtM c A L ⟨Φ', x⟩) + lenOf (MtM c A L ⟨Φ', y⟩) := by
  rcases hm : MtM c A L ⟨Φ', .append x y⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_append_at (chWorld_of hS hw) (pinM hS hw hΦ) x y hg hnp ho
  · simp [lenOf]

theorem totM_map (Φ' : Frame) (l b : Expr) :
    lenOf (MtM c A L ⟨Φ', .map l b⟩) ≤ lenOf (MtM c A L ⟨Φ', l⟩) := by
  rcases hm : MtM c A L ⟨Φ', .map l b⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_map_at (chWorld_of hS hw) (pinM hS hw hΦ) l b hg hnp ho
  · simp [lenOf]

theorem totM_filter (Φ' : Frame) (l b : Expr) :
    lenOf (MtM c A L ⟨Φ', .filter l b⟩) ≤ lenOf (MtM c A L ⟨Φ', l⟩) := by
  rcases hm : MtM c A L ⟨Φ', .filter l b⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_filter_at (chWorld_of hS hw) (pinM hS hw hΦ) l b hg hnp ho
  · simp [lenOf]

theorem totM_sort (Φ' : Frame) (l b : Expr) (dir : Direction) :
    lenOf (MtM c A L ⟨Φ', .sort l b dir⟩) ≤ lenOf (MtM c A L ⟨Φ', l⟩) := by
  rcases hm : MtM c A L ⟨Φ', .sort l b dir⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_sort_at (chWorld_of hS hw) (pinM hS hw hΦ) l b dir hg hnp ho
  · simp [lenOf]

theorem totM_top (Φ' : Frame) (l b : Expr) :
    lenOf (MtM c A L ⟨Φ', .top l b⟩) ≤ lenOf (MtM c A L ⟨Φ', l⟩) := by
  rcases hm : MtM c A L ⟨Φ', .top l b⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_top_at (chWorld_of hS hw) (pinM hS hw hΦ) l b hg hnp ho
  · simp [lenOf]

theorem totM_index (Φ' : Frame) (l : Expr) :
    lenOf (MtM c A L ⟨Φ', .index l⟩) ≤ lenOf (MtM c A L ⟨Φ', l⟩) := by
  rcases hm : MtM c A L ⟨Φ', .index l⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_index_at (chWorld_of hS hw) (pinM hS hw hΦ) l hg hnp ho
  · simp [lenOf]

theorem totM_choose (Φ' : Frame) (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) :
    lenOf (MtM c A L ⟨Φ', .choose d bs ty⟩) ≤
      lenOf (MtM c A L ⟨Φ', d⟩) + (bs.map fun b => lenOf (MtM c A L ⟨Φ', b.2⟩)).sum := by
  rcases hm : MtM c A L ⟨Φ', .choose d bs ty⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf; exact tot_choose_at (chWorld_of hS hw) (pinM hS hw hΦ) d bs ty hg hnp ho
  · simp [lenOf]

theorem totM_member (Φ' : Frame) (l : Nat) (D : Definition) (m : MemberDecl)
    (hD : c.prog.definitions[Φ'.instance.definition]? = some D) (hml : D.member l = some m) :
    lenOf (MtM c A L ⟨Φ', .name l⟩) ≤ lenOf (MtM c A L ⟨Φ'.instance.frame l, m.expr⟩) := by
  rcases hm : MtM c A L ⟨Φ', .name l⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf
      rw [liftFM_instance] at hD ⊢
      have hPm := pinM hS hw (hΦ.frame l)
      rw [liftFM_frame] at hPm
      exact tot_member_at (chWorld_of hS hw) l D m (by rw [prog_of hw]; exact hD) hml hPm hg hnp ho
  · simp [lenOf]

theorem totM_memberNone (Φ' : Frame) (l : Nat) (D : Definition)
    (hD : c.prog.definitions[Φ'.instance.definition]? = some D) (hml : D.member l = none) :
    lenOf (MtM c A L ⟨Φ', .name l⟩) = 0 := by
  rcases hm : MtM c A L ⟨Φ', .name l⟩ with _ | (v | ⟨S, h⟩)
  · rfl
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf
      rw [liftFM_instance] at hD
      exact (tot_memberNone_at l D (by rw [prog_of hw]; exact hD) hml hnp ho).elim
  · rfl

/-- **The lengths of the arguments of `must`.** -/
noncomputable abbrev aLenM (c : Ctx) (A : Annotations) (L : Limits) : Instance → Nat → Nat :=
  aLenG (MtM c A L) (liftFM (c.accepting A L))

theorem totM_given (Φ' : Frame) (l : Nat) (fb : Option Expr) (T : Ty)
    (hT : c.prog.memberTy Φ'.instance.definition l = some T) (hseq : T.IsSeq) :
    lenOf (MtM c A L ⟨Φ', .given l fb⟩) ≤
      aLenM c A L Φ'.instance l + fbLen (MtM c A L) Φ' fb + suppLen c Φ'.instance l := by
  rcases hm : MtM c A L ⟨Φ', .given l fb⟩ with _ | (v | ⟨S, h⟩)
  · simp [lenOf]
  · exact mtM_elim hS hm fun w Φ hw hΦ hf hg hnp ho => by
      subst hf
      rw [liftFM_instance] at hT ⊢
      have hPa : ∀ e Ψ, Φ.instance.argument l = some (.pending e Ψ) → GoodP w A ⟨Ψ, e⟩ →
          PinAt w A (MtM c A L) Ψ (liftFM (c.accepting A L) Ψ) := by
        intro e Ψ ha hgΨ
        have hga : GoodP (c.accepting A L) A ⟨Ψ, e⟩ := by
          rcases hw with rfl | rfl
          · exact hgΨ
          · exact OutcomeSib.goodP_wa hgΨ
        exact pinM hS hw (hΦ.arg ha (goodP_frame hga))
      have h := tot_given_at (chWorld_of hS hw) (pinM hS hw hΦ) l fb T
        (by rw [prog_of hw]; exact hT) hseq hPa hg hnp ho
      rcases hw with rfl | rfl
      · rw [suppLen_wa] at h
        show _ ≤ aLenG (MtM c A L) (liftFM (c.accepting A L)) _ l + _ + _
        omega
      · exact h
  · simp [lenOf]

end Fields

/-- **`TotG` for the memos of `must`**, the fields of the instances given. -/
theorem totG_must (hS : Setup c A L) (I : Nat → Finset Instance)
    (hdefn : ∀ d, ∀ i ∈ I d, i.definition = d)
    (hsupp : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ (l : Nat) (Ty : Ty), c.prog.memberTy d l = some Ty →
        ∑ i ∈ I d, suppLen c i l ≤ if Ty.Suppliable then L.rows else 0)
    (hargs : ∀ d l, ∑ i ∈ I d, aLenM c A L i l ≤
      appSumG c.prog A L.rows (MfM c A L) (MtM c A L) I d l)
    (hwithin : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (MfM c A L) (I d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (MtM c A L ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    TotG c A L (MfM c A L) (MtM c A L) I (aLenM c A L) where
  setup := hS
  defn := hdefn
  supp := hsupp
  args := hargs
  within := hwithin
  body := body_must hS
  append := totM_append hS
  map := totM_map hS
  filter := totM_filter hS
  sort := totM_sort hS
  top := totM_top hS
  index := totM_index hS
  choose := totM_choose hS
  member := totM_member hS
  memberNone := totM_memberNone hS
  given := totM_given hS

/-! ## The binders are bound in `MfM`, and the cover -/

theorem lpm_tail {w w' : World} {i : Instance} {ow : Option Nat} {b : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : HoldF (LPM w w' A) (.mk i (b :: bs) ow)) :
    HoldF (LPM w w' A) (.mk i bs ow) :=
  holdF_tailC h

/-- **Every binder of a good frame of `LPM` is bound in `MfM`**, at its lifted position: a binder of
the accepting world as in `query` (at `0` the unknown element, at `j + 1` the element `j` of the one
outcome of `wa`), a binder of the answer at `j + 2` over a list that changes in `wa` (the element
`j` of the widening value after the unknown element), at `j + 1` over one that does not (the
element `j` of the one outcome, the one of `ww` by the cross-world lemma). -/
theorem bindsIn_must (hS : Setup c A L) (i : Instance) (ow : Option Nat) :
    ∀ bs : List ((Thunk × Nat) × Expr),
      HoldF (LPM (c.accepting A L) (c.widening A L) A) (.mk i bs ow) →
      GoodF (c.accepting A L) A (.mk i bs ow) →
      BindsIn (MfM c A L) i ow (shiftBs (c.accepting A L) i ow bs)
  | [], _, _ => trivial
  | ((t, j), op) :: bs, hF, hg => by
    have hFt := lpm_tail hF
    have hgt := goodF_tail hg
    refine ⟨bindsIn_must hS i ow bs hFt hgt, ?_⟩
    have hsrc : SrcM c A L (.mk i bs ow) := ⟨hFt, hgt⟩
    have hz : ZeroCh (c.accepting A L) (.mk i (((t, j), op) :: bs) ow) :=
      SrcM.zeroCh hS ⟨hF, hg⟩
    have hM : ∀ x, MfM c A L ⟨liftF (.mk i (shiftBs (c.accepting A L) i ow bs) ow), x⟩ =
        mfAt c A L (.mk i bs ow) x := fun x => mfM_eq hS hsrc x
    obtain ⟨-, hL, hP, hW⟩ : LPBindM (c.accepting A L) (c.widening A L) A (.mk i bs ow) op t j :=
      holdF_headC (C := LPM (c.accepting A L) (c.widening A L) A) hF
    -- a binder of the accepting world
    have hacc : LegitBind (c.accepting A L) (.mk i bs ow) op t j →
        ∃ (l b : Expr) (v : Value) (ts : List Thunk), op.bodyOp? = some (l, b) ∧
          MfM c A L ⟨liftF (.mk i (shiftBs (c.accepting A L) i ow bs) ow), l⟩ = some (.val v) ∧
          v.asList? = some ts ∧
          ts[(if shiftJ (c.accepting A L) (.mk i bs ow) op j = 0 then 1
            else shiftJ (c.accepting A L) (.mk i bs ow) op j) - 1]? = some t := by
      rintro ⟨l, b, hb, h⟩
      rcases h with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hm, hv, ht⟩
      · obtain ⟨l', b', hb', hch⟩ := hz 0 _ op rfl
        rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        replace hch : (c.accepting A L).Changes ⟨.mk i bs ow, l⟩ := hch
        refine ⟨l, b, .list (.pending l (.mk i bs ow) :: listOfO (outM c A L ⟨.mk i bs ow, l⟩)),
          _, hb, ?_, rfl, ?_⟩
        · rw [hM]; unfold mfAt; rw [ite_eq_left_of_eq_true _ _ (eq_true hch)]
        · simp [shiftJ_zero]
      · rcases hP with h0 | ⟨l', b', hb', hgl⟩
        · simp at h0
        rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        have hnp : ¬ MayBePresent (c.accepting A L) ⟨.mk i bs ow, l⟩ :=
          fun hm' => hnc ((wa_changes_iff hS hgl).mpr hm')
        refine ⟨l, b, v, ts, hb, ?_, hv, ?_⟩
        · rw [hM]; unfold mfAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)]
          exact outM_pinA hS hgl hnp hm
        · rw [shiftJ_nch hb _ hnc]
          simpa using ht
    rcases hW with hW | ⟨l, b, hb, hgw⟩
    · exact hacc hW
    rcases hL with hL | ⟨hj0, -, hLw⟩
    · exact hacc hL
    obtain ⟨l', b', hb', h⟩ := hLw
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rcases h with ⟨h0, -⟩ | ⟨j', rfl, hncw, v, ts, hm, hv, ht⟩
    · exact absurd h0 hj0
    have hnpw : ¬ MayBePresent (c.widening A L) ⟨.mk i bs ow, l⟩ :=
      fun hm' => hncw ((ww_changes_iff hS hgw).mpr hm')
    have hout := outM_pinW hS hgw hnpw hm
    by_cases hch : (c.accepting A L).Changes ⟨.mk i bs ow, l⟩
    · refine ⟨l, b, .list (.pending l (.mk i bs ow) :: listOfO (outM c A L ⟨.mk i bs ow, l⟩)),
        _, hb, ?_, rfl, ?_⟩
      · rw [hM]; unfold mfAt; rw [ite_eq_left_of_eq_true _ _ (eq_true hch)]
      · rw [shiftJ_ch hb (by omega) hch, hout]
        simp [listOfO, hv, ht]
    · refine ⟨l, b, v, ts, hb, ?_, hv, ?_⟩
      · rw [hM]; unfold mfAt; rw [ite_eq_right_of_eq_false _ _ (eq_false hch)]
        exact hout
      · rw [shiftJ_nch hb _ hch]
        simpa using ht

/-- **The cover of `must`**: a good place of the accepting world in a frame of `LPM`, whose instance
is among the instances `I`, is, lifted (`liftPM`), a place of the nodes over `MfM` or of the
sizes. -/
theorem cover_must (hS : Setup c A L) (N : Nat) (I : Nat → Finset Instance) {π : Place}
    (hg : GoodP (c.accepting A L) A π)
    (hF : HoldF (LPM (c.accepting A L) (c.widening A L) A) π.frame)
    (hI : π.frame.instance ∈ I π.frame.instance.definition) :
    liftPM (c.accepting A L) π ∈ BoundProof.rootPlaces c.prog A N (MfM c A L) I ∨
      liftPM (c.accepting A L) π ∈ sizeOfPlaces c.prog I := by
  obtain ⟨⟨i, bs, ow⟩, x⟩ := π
  have hgF := goodP_frame hg
  cases hg with
  | mk ht _ =>
    obtain ⟨r, l, d, Γ, ns, ops, a, hd, hocc, -, -⟩ := ht
    have hid : i.definition = d := hd.symm
    have hi : i ∈ I d := hid ▸ hI
    exact cover_occR (I := I) (N := N) (M := MfM c A L) hS.planned.haccepted.hshaped hocc i
      (shiftBs (c.accepting A L) i ow bs) hi hid (shiftBs_ops i ow bs)
      (bindsIn_must hS i ow bs hF hgF)

/-- **The maker of a counted instance of `must` is a place of the nodes over `MfM`**, lifted, when
its instance is one of `I`. -/
theorem maker_rootPlacesM (hS : Setup c A L) (N : Nat) (I : Nat → Finset Instance) {j : Instance}
    {Φ : Frame} (h : AppMadeLM (c.accepting A L) (c.widening A L) A j Φ)
    (hI : Φ.instance ∈ I Φ.instance.definition) :
    ∃ f n args, j = appInstW Φ f n args ∧ SrcM c A L Φ ∧
      (⟨liftFM (c.accepting A L) Φ, .apply f n args⟩ : Place) ∈
        BoundProof.rootPlaces c.prog A N (MfM c A L) I := by
  obtain ⟨f, n, args, rfl, hg, hF, -⟩ := h
  refine ⟨f, n, args, rfl, ⟨hF, goodP_frame hg⟩, ?_⟩
  rcases cover_must hS N I hg hF hI with h | h
  · exact h
  · exact absurd h (not_sizeOf_apply rfl)

/-- The instance an application of `d` makes in the frame a lifted frame of `must` is told from. -/
noncomputable def gMkM (c : Ctx) (A : Annotations) (L : Limits) (d n : Nat)
    (args : List (Nat × Expr)) (Φ' : Frame) : Instance :=
  if h : ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = Φ' then appInstW h.choose d n args
  else .mk d [] []

theorem gMkM_lift (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ) (d n : Nat)
    (args : List (Nat × Expr)) :
    gMkM c A L d n args (liftFM (c.accepting A L) Φ) = appInstW Φ d n args := by
  have h : ∃ Φ', SrcM c A L Φ' ∧ liftFM (c.accepting A L) Φ' = liftFM (c.accepting A L) Φ :=
    ⟨Φ, hΦ, rfl⟩
  unfold gMkM
  rw [dite_eq_left_of_eq_true (eq_true h), srcM_choose hS hΦ h]

end Lemma.Link.RoomCount
