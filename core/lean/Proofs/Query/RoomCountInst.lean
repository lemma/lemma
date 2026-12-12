module
public import Proofs.Query.RoomCountTot
public import Proofs.QueryOutcomeChainMadeX
public import Proofs.QueryOutcomeChainClosureReach
public import Proofs.SiteInv

/-! Layer 9 of the room (route B), G14 for `query`, lc-run-11's gap 1: **the instances the bound
counts, with makers whose frames the bound counts**.

`card_instances_le_gen` counts an instance of a definition as the root, a row, or the instance that
an application at a place of the nodes makes. In a world, the place of the application must be one
whose lift the cover holds (`lift_cover_g`): good, in a legit frame (`Legit`) whose binders at
positions other than `0` are over good lists (`Pin`), whose instance is again counted. `MadeI`
(run 19) does not say that of its makers, so the check of this file (`CW`) carries it:

- `LP`: the regions without their roots (`RegionL`), `Legit` and `Pin` on the binders.
- `MadeL`: the root; a row of a definition whose rows a request may give, at the position `0` or a
  row the request gives; or the instance of an application at a good place in a frame of `LP`
  whose instance is again made.
- `CW`: `MadeL` and `RegionL` on the instances, `LP` on the binders.

The world keeps `CW` (`worldCheck_cw`), the swap of a root for a root of its class keeps it
(`cw_swap`), so the run keeps it (`keeps_cw`), and the frame of every entry of the answer satisfies
it in the widening world (`entry_cw_widening`): every place of the table of `query` is in a frame of
`CW` (`ids_cw_widening`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The checks -/

/-- A binder the bound counts: in the regions without their roots, legit, and over a good list at
a position other than `0`. -/
def LPBind (w : World) (A : Annotations) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  (RegionL w).bind Φ.instance t ∧ LegitBind w Φ op t j ∧ (Pin w A).bind Φ op t j

/-- **The check of the frames of the makers**: instances in the regions, binders the bound counts. -/
def LP (w : World) (A : Annotations) : Check where
  inst i := (RegionL w).inst i
  bind := LPBind w A

/-- **An instance made by the world, with makers whose frames the bound counts**: the root; a row of
a definition whose rows a request may give, at the position `0` or a row the request gives; or the
instance of an application at a good place in a frame of `LP` whose instance is made. -/
inductive MadeL (w : World) (A : Annotations) : Instance → Prop where
  | root : MadeL w A (.mk w.ctx.prog.root [] [])
  | row {d : Nat} {q : Key} {l k : Nat} (h : w.ctx.prog.RequestRows A d)
      (hk : (k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
        Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) :
      MadeL w A (.mk d (q ++ [.label l, .position k]) [])
  | app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
      (hF : HoldF (LP w A) Φ) (hi : MadeL w A Φ.instance) : MadeL w A (appInstW Φ f n args)

/-- **The check of the counted instances**: made with counted makers and in the regions; binders
the bound counts. -/
def CW (w : World) (A : Annotations) : Check where
  inst i := MadeL w A i ∧ (RegionL w).inst i
  bind := LPBind w A

theorem lp_of_cw {Φ : Frame} (h : HoldF (CW w A) Φ) : HoldF (LP w A) Φ :=
  ReachHold.monoF (C := CW w A) (C' := LP w A) (fun _ h => h.2) (fun _ _ _ _ h => h) h

theorem legit_of_lp {Φ : Frame} (h : HoldF (LP w A) Φ) : HoldF (Legit w) Φ :=
  ReachHold.monoF (C := LP w A) (C' := Legit w) (fun _ _ => trivial) (fun _ _ _ _ h => h.2.1) h

theorem pin_of_lp {Φ : Frame} (h : HoldF (LP w A) Φ) : HoldF (Pin w A) Φ :=
  ReachHold.monoF (C := LP w A) (C' := Pin w A) (fun _ _ => trivial) (fun _ _ _ _ h => h.2.2) h

theorem regionF_lp {Φ : Frame} (h : HoldF (LP w A) Φ) : FramesSitedProof.HoldF (RegionL w) Φ :=
  MadeXProof.toRF (C := LP w A) (C' := RegionL w) (fun _ h => h) (fun _ _ _ _ h => h.1) h

theorem regionF_cw {Φ : Frame} (h : HoldF (CW w A) Φ) : FramesSitedProof.HoldF (RegionL w) Φ :=
  regionF_lp (lp_of_cw h)

theorem madeL_of_cw {Φ : Frame} (h : HoldF (CW w A) Φ) : MadeL w A Φ.instance :=
  h.instance'.holds.1

/-- A counted instance is open to the request at every member with a `given` that no argument
binds (`open_of_madeI`). -/
theorem open_of_madeL {i : Instance} (h : MadeL w A i) : OpenAt w A i := by
  induction h with
  | root => intro l _ _ _ _ _ _ _; exact Program.OpenTo.root l
  | @row d q l k hr _ =>
    intro l' _ E mm hE hmm hmlab hmg
    obtain ⟨d', D, m, hD, hm, hg, ho, hty⟩ := hr
    exact Program.OpenTo.row d l' d' m.label D m hD hm rfl hg ho hty E mm hE hmm hmlab hmg
  | @app Φ f n args hg _ _ _ =>
    intro l hl _ _ _ _ _ _
    obtain ⟨a, ha, h1, h2⟩ := good_app hg
    refine Program.OpenTo.applied f l a ha h1 ?_
    intro hmem
    rw [h2] at hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    have : (appInstW Φ f n args).argument x.1 ≠ none := by
      unfold Instance.argument appInstW Instance.arguments
      simp only [ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall]
      exact ⟨(x.1, Thunk.pending x.2 Φ), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩
    exact this hl

/-! ## The world keeps the check -/

/-- **The world keeps `CW`**, when every key it may supply is a key of a member. -/
theorem worldCheck_cw (E : Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) :
    WorldCheck w A (CW w A) where
  root := ⟨.root, (worldCheck_regionL E).root⟩
  app {Φ f n args} hg hF hm :=
    ⟨MadeL.app hg (lp_of_cw hF) (madeL_of_cw hF), (worldCheck_regionL E).app hg (regionF_cw hF) hm⟩
  row {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj := by
    refine ⟨MadeL.row ?_ (Or.inr ⟨n, hr, by omega, by omega⟩),
      (worldCheck_regionL E).row hg (regionF_cw hF) hD hm hT hb hr j hj⟩
    have hI := regionF_cw hF
    have hk := E.hyp.setup.intake.1 _ (by rw [hr]; simp)
    exact requestRows_of (open_of_madeL (madeL_of_cw hF)) hb hD hm
      (given_of_key (regionL_inst hI.instance').1 hk (keyOf_matches hk) hD hm) hT
  sup {Φ l D m dd} hF hb hD hm hT hs hN := by
    refine ⟨?_, (worldCheck_regionL E).sup (regionF_cw hF) hb hD hm hT hs hN⟩
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    have hroot : IsRoot w (Φ.keyOf l ++ [.position 0]) dd :=
      ⟨Φ, l, D, m, rfl, (regionL_inst (regionF_cw hF).instance').1, hD, hm, hT, hs⟩
    show MadeL w A (.mk dd (Φ.keyOf l ++ [.position 0]) [])
    rw [hkey] at hroot hN ⊢
    refine MadeL.row ?_ (Or.inl ⟨rfl, hroot, hN⟩)
    obtain ⟨k, hmk, hk⟩ := unsettled_key E.hyp.setup.intake hO hs
    exact requestRows_of (open_of_madeL (madeL_of_cw hF)) hb hD hm
      (given_of_key (regionL_inst (regionF_cw hF).instance').1 hk
        (by simpa [Frame.keyOf] using hmk) hD hm) hT
  list {π v ts j t} hg hF hnc hm hv ht op b hbo :=
    ⟨(worldCheck_regionL E).list hg (regionF_cw hF) hm hv (List.mem_of_getElem? ht),
      (worldCheck_legit (A := A)).list hg (legit_of_lp (lp_of_cw hF)) hnc hm hv ht op b hbo,
      worldCheck_pin.list hg (pin_of_lp (lp_of_cw hF)) hnc hm hv ht op b hbo⟩
  pend {Φ op l b} hbo hmp hF :=
    ⟨(worldCheck_regionL E).pend (regionF_cw hF),
      (worldCheck_legit (A := A)).pend hbo hmp (legit_of_lp (lp_of_cw hF)),
      worldCheck_pin.pend hbo hmp (pin_of_lp (lp_of_cw hF))⟩

/-! ## The swap of a root keeps the check -/

section Swap

variable {R R' : Key} {dd : Nat}

/-- The swap of a root for a root of its class keeps a binder the bound counts. -/
theorem lpBind_swap (E : Env w A L) (hO : OneClass w R R' dd) {Ψ : Frame} {op : Expr} {t : Thunk}
    {j : Nat} (hc : LPBind w A Ψ op t j) (hΨ : oF (Below R R) Ψ) (ht : oT (Below R R) t) :
    LPBind w A (rF (swapK R R') Ψ) op (rT (swapK R R') t) j := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  have hΨ' : oF (Below R R') Ψ := oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hΨ
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨?_, legitBind_swap E hO h2 hΨ', ?_⟩
  · rw [OutcomeChain.rF_instance]
    exact bind_swap hO h1 (oF_instance _ hΨ) ht
  · rcases h3 with rfl | ⟨l, b, hb, hg⟩
    · exact Or.inl rfl
    · have hp : oP (Below R R') (⟨Ψ, l⟩ : Place) := hΨ'
      exact Or.inr ⟨l, b, hb, (goodP_iff hW.laws hrw hp).mpr hg⟩

/-- **The swap of a root for a root of its class keeps a frame of `LP`** below the root. -/
theorem lp_swap (E : Env w A L) (hO : OneClass w R R' dd) {Φ : Frame} (hF : HoldF (LP w A) Φ)
    (ho : oF (Below R R) Φ) : HoldF (LP w A) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := LP w A) (C' := LP w A)
    (fun _ hi hoi => instL_swap E hO hi hoi)
    (fun _ _ _ _ hc hΨ ht => lpBind_swap E hO hc hΨ ht) hF ho

/-- **The swap of a root for a root of its class keeps a counted instance** below the root, when
no key of the request has the position `0`. -/
theorem madeL_swap (E : Env w A L) (hO : OneClass w R R' dd)
    (hrq : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {i : Instance} (h : MadeL w A i) :
    oI (Below R R) i → MadeL w A (rI (swapK R R') i) := by
  have hR := hO.root1
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  induction h with
  | root =>
    intro ho
    have hp : R <+: [] := (oI_path _ ho).elim id id
    obtain ⟨q, l, hq⟩ := hR.shape
    rw [List.prefix_nil] at hp
    rw [hp] at hq
    simp at hq
  | @row d q l k hr hk =>
    intro ho
    have hp : R <+: q ++ [.label l, .position k] := (oI_path _ ho).elim id id
    rcases hk with ⟨rfl, hroot, hrl⟩ | ⟨n, hn, h1, -⟩
    · obtain ⟨q', l', he⟩ := swap_row_shape hR.last hO.root2.shape hp
      have hrows' := rows_swap hO (Or.inl hp)
      obtain ⟨y, hy⟩ := hp
      have hsw : swapK R R' (q ++ [.label l, .position 0]) = R' ++ y := by
        rw [← hy, swap_one (List.prefix_append _ _), List.drop_left]
      rw [← hy] at hroot
      have hroot' := isRoot_shift E hO hroot
      simp only [rI, rArgs]
      rw [he]
      refine MadeL.row hr (Or.inl ⟨rfl, ?_, ?_⟩)
      · rw [← he, hsw]
        exact hroot'
      · rw [← he, hrows']
        exact hrl
    · exfalso
      have h0 : Segment.position 0 ∈ R := by
        obtain ⟨q0, l0, hq0⟩ := hR.shape
        rw [hq0]; simp
      have h0' := hp.subset h0
      rw [show q ++ [Segment.label l, Segment.position k] = (q ++ [.label l]) ++ [.position k] by
        simp] at h0'
      rcases List.mem_append.mp h0' with h0' | h0'
      · exact hrq _ (by rw [hn]; simp) h0'
      · simp only [List.mem_singleton, Segment.position.injEq] at h0'
        omega
  | @app Φ f n args hg hF _ ih =>
    intro ho
    obtain ⟨q, l, hq⟩ := hR.shape
    have hpre : R <+: Φ.instance.path := by
      have hp : R <+: (appInstW Φ f n args).path := (oI_path _ ho).elim id id
      rw [hq] at hp ⊢
      have hp' : q ++ [.label l, .position 0] <+: Φ.instance.path ++
          ([.application n] ++ Φ.positions.map Segment.position) := by
        rw [← List.append_assoc]; exact hp
      exact root_prefix_app hp'
    obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpre
    have hoΦ : oF (Below R R) Φ := by
      have := regionL_frame (regionF_lp hF) hn
      rwa [ht] at this
    have hp : oP (Below R R') (⟨Φ, .apply f n args⟩ : Place) :=
      oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hoΦ
    have hsw : rI (swapK R R') (appInstW Φ f n args) =
        appInstW (rF (swapK R R') Φ) f n args := by
      rw [hq] at hpre ⊢
      exact swap_appInstW hpre
    rw [hsw]
    refine MadeL.app ((goodP_iff hW.laws hrw hp).mpr hg) (lp_swap E hO hF hoΦ) ?_
    rw [OutcomeChain.rF_instance]
    exact ih (oF_instance _ hoΦ)

/-- **The swap of a root for a root of its class keeps a frame of `CW`** below the root. -/
theorem cw_swap (E : Env w A L) (hO : OneClass w R R' dd)
    (hrq : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {Φ : Frame} (hF : HoldF (CW w A) Φ)
    (ho : oF (Below R R) Φ) : HoldF (CW w A) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := CW w A) (C' := CW w A)
    (fun _ hi hoi => ⟨madeL_swap E hO hrq hi.1 hoi, instL_swap E hO hi.2 hoi⟩)
    (fun _ _ _ _ hc hΨ ht => lpBind_swap E hO hc hΨ ht) hF ho

end Swap

/-- **A check the world keeps and the swap keeps is kept by the run**: the condition of a `find`
binds an element of a list that does not change, which `WorldCheck.list` gives. -/
theorem keeps_of (E : Env w A L) {C : Check} (H : WorldCheck w A C)
    (hsw : ∀ {R R' : Key} {dd : Nat}, OneClass w R R' dd → ∀ {Φ : Frame}, HoldF C Φ →
      oF (Below R R) Φ → HoldF C (rF (swapK R R') Φ)) : Keeps w A C where
  world := H
  swap := hsw
  cond := by
    intro Φ l c _ _ _ _ hg hF hch hl hv hk
    exact HoldF.extend hF (HoldV.asList_inv (hold_mayOut H E.ranked hl hg hF) hv _
      (List.mem_of_getElem? hk)) (H.list (π := ⟨Φ, l⟩) hg hF hch hl hv hk (.find l c) c rfl)

/-- **The run keeps `CW`.** -/
theorem keeps_cw (E : Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hrq : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) : Keeps w A (CW w A) :=
  keeps_of E (worldCheck_cw E hO) fun hO' _ hF ho => cw_swap E hO' hrq hF ho

/-! ## The entries and the run in the widening world -/

/-- No key of the request of a setup has the position `0`. -/
theorem req_noZero {c : Ctx} (hS : Setup c A L) : ∀ k, c.req k ≠ none → Segment.position 0 ∉ k := by
  intro k hk
  obtain ⟨p, l, d, D, m, rfl, hs, -⟩ := hS.intake.1 k hk
  have := site_noZero (((Ctx.sitesRight c) p d).mp hs)
  simp [this]

/-- **The frame of every entry of the answer of `total` satisfies `CW` in the widening world.** -/
theorem entry_cw_widening {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (CW (c.widening A L) A) e.place.frame := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hA := hT.1
  have hall := hT.placedIn
  have hgood : ∀ a ∈ es, GoodP (c.widening A L) A a.place :=
    answer_good_widening hS (chOf c A L) hT
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → ts[j]? = some t →
      (CW (c.widening A L) A).bind Φ op t (j + 1) := by
    intro Φ op l b v ts t j a hE hb ham hap hao hv ht
    obtain ⟨e', he', hep⟩ := hE
    have hpath : Segment.position 0 ∉ Φ.instance.path := by
      have := entry_path hS hA hall he'
      rw [hep] at this
      exact this
    obtain ⟨k, hka⟩ := List.mem_iff_getElem?.mp ham
    have hmo : MayOut (c.widening A L) ⟨Φ, l⟩ (.val v) := by
      have := ReachHold.entries_mayOut_widening hS hT k a hka
      rw [hap, hao] at this
      exact this
    have hgw : GoodP (c.widening A L) A ⟨Φ, l⟩ := by
      have := hgood a ham
      rw [hap] at this
      exact this
    have hnc : ¬ (c.widening A L).Changes ⟨Φ, l⟩ := by
      intro hch
      have hmb := Fix.fix_changes (Fix.fix_exists hS) hch
      have := not_mayBePresent_total hS hT ham (by rw [hao]; exact val_not_present v)
      rw [hap] at this
      exact this hmb
    exact ⟨fun n hn => absurd (MadeXProof.zero_of_rootAt hn) hpath,
      ⟨l, b, hb, Or.inr ⟨j, rfl, hnc, v, ts, hmo, hv, ht⟩⟩, Or.inr ⟨l, b, hb, hgw⟩⟩
  have hroot : (CW (c.widening A L) A).inst (.mk c.prog.root [] []) :=
    ⟨.root, (worldCheck_regionL E).root⟩
  refine (ReachHold.placedIn_holdF (C := CW (c.widening A L) A) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    have hgx := hgood x hmem
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := CW (c.widening A L) A) hroot (fun f n args hex => ?_)
      (fun l fb D m dd n hex hD hm hTy hb hr j hj => ?_) (fun l b v ts hb hl hv j t ht => ?_) hM hF hs
    · simp only at hex
      subst hex
      exact ⟨MadeL.app hgx (lp_of_cw hF) (madeL_of_cw hF),
        MadeXProof.regionL_app E hgx (regionF_cw hF)⟩
    · have hk : (c.widening A L).ctx.evidence.KeyOf (c.widening A L).ctx.prog
          (Φ.instance.path ++ [.label l]) := hS.intake.1 _ (by rw [hr]; simp)
      refine ⟨MadeL.row ?_ (Or.inr ⟨n, hr, by omega, by omega⟩),
        MadeXProof.regionL_row (regionF_cw hF) hD hm hTy j⟩
      exact requestRows_of (open_of_madeL (madeL_of_cw hF)) hb hD hm
        (given_of_key (regionL_inst (regionF_cw hF).instance').1 hk (keyOf_matches hk) hD hm) hTy
    · obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
      exact hbind Φ ex l b v ts t j a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hE hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **Every place of the table of `query` is good and in a frame of `CW`**, when the records of the
run are exact. -/
theorem ids_cw_widening {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
    {rec : Place → ARec → Prop} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : Ids .query (c.widening A L) ch e.place rec π) :
    GoodP (c.widening A L) A π ∧ HoldF (CW (c.widening A L) A) π.frame := by
  have E : Env (c.widening A L) A L := env_widening hS
  have H := worldCheck_cw E open_widening
  exact ids_hold E (keeps_cw E open_widening (req_noZero hS)) hch
    (fun σ a hg hF ha => rep_hold H E.ranked hg hF (hrep σ a ha))
    (answer_good_widening hS (chOf c A L) hT e he) (entry_cw_widening hS hT he) h

/-! ## The instances of a finite set of places, with their makers -/

/-- `i` is the instance an application at a good place makes in the frame `Φ` of `LP`, whose
instance is counted. -/
def AppMadeL (w : World) (A : Annotations) (i : Instance) (Φ : Frame) : Prop :=
  ∃ f n args, i = appInstW Φ f n args ∧ GoodP w A ⟨Φ, .apply f n args⟩ ∧ HoldF (LP w A) Φ ∧
    MadeL w A Φ.instance

theorem appMadeL_lt {i : Instance} {Φ : Frame} (h : AppMadeL w A i Φ) :
    Φ.instance.path.length < i.path.length := by
  obtain ⟨f, n, args, rfl, -⟩ := h
  rw [appInstW_path]
  simp

/-- **The instances made on the way to `i`**: `i`, then those on the way to the instance of a
frame of `LP` whose application made `i` (one taken by `Classical.choose`), until the root or a
row. -/
noncomputable def ancL (w : World) (A : Annotations) (i : Instance) : List Instance :=
  if h : ∃ Φ, AppMadeL w A i Φ then i :: ancL w A (Classical.choose h).instance else [i]
termination_by i.path.length
decreasing_by exact appMadeL_lt (Classical.choose_spec h)

theorem ancL_eq (i : Instance) :
    ancL w A i = if h : ∃ Φ, AppMadeL w A i Φ then
      i :: ancL w A (Classical.choose h).instance else [i] := by
  rw [ancL]

theorem self_mem_ancL (i : Instance) : i ∈ ancL w A i := by
  rw [ancL_eq]
  split <;> simp

/-- What is on the way to `i` has what is on the way to it on the way to `i`, and is counted and
in the regions when `i` is. -/
theorem ancL_props : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ ancL w A i, ancL w A x ⊆ ancL w A i ∧
      (MadeL w A i ∧ (RegionL w).inst i → MadeL w A x ∧ (RegionL w).inst x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [ancL_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.Subset.refl _, id⟩
    · have hsp := Classical.choose_spec h
      obtain ⟨hsub, hM⟩ := ih _ (by rw [← hm]; exact appMadeL_lt hsp) _ rfl x hx
      refine ⟨fun y hy => ?_, fun _ => hM ?_⟩
      · rw [ancL_eq (w := w) (A := A) i, dite_eq_left_of_eq_true (eq_true h)]
        exact List.mem_cons_of_mem _ (hsub hy)
      · obtain ⟨-, -, -, -, -, hF, hi⟩ := hsp
        exact ⟨hi, regionL_inst (regionF_lp hF).instance'⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨List.Subset.refl _, id⟩

/-- **The instances of a finite set of places**: those on the way to the instances of their frames,
of the definition `d`. -/
noncomputable def instS (w : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  ((s.toList.flatMap fun π => ancL w A π.frame.instance).filter (·.definition = d)).toFinset

theorem mem_instS {s : Finset Place} {d : Nat} {j : Instance} :
    j ∈ instS w A s d ↔ (∃ π ∈ s, j ∈ ancL w A π.frame.instance) ∧ j.definition = d := by
  unfold instS
  simp only [List.mem_toFinset, List.mem_filter, List.mem_flatMap, Finset.mem_toList,
    decide_eq_true_eq]

theorem instS_defn (s : Finset Place) : ∀ d, ∀ i ∈ instS w A s d, i.definition = d :=
  fun _ _ hi => (mem_instS.mp hi).2

theorem instS_self {s : Finset Place} {π : Place} (hπ : π ∈ s) :
    π.frame.instance ∈ instS w A s π.frame.instance.definition :=
  mem_instS.mpr ⟨⟨π, hπ, self_mem_ancL _⟩, rfl⟩

/-- Every instance of `instS` is counted and in the regions, when the frames of `s` satisfy `CW`. -/
theorem instS_cw {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {d : Nat}
    {j : Instance} (hj : j ∈ instS w A s d) : MadeL w A j ∧ (RegionL w).inst j := by
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instS.mp hj
  exact (ancL_props _ _ rfl j hx).2 (hs π hπ).instance'.holds

/-- **`instS` holds the chosen maker of each of its instances.** -/
theorem instS_maker {s : Finset Place} {d : Nat} {j : Instance} (hj : j ∈ instS w A s d)
    (h : ∃ Φ, AppMadeL w A j Φ) :
    (Classical.choose h).instance ∈ instS w A s (Classical.choose h).instance.definition := by
  obtain ⟨⟨π, hπ, hx⟩, -⟩ := mem_instS.mp hj
  have hsub := (ancL_props _ _ rfl j hx).1
  have hm : (Classical.choose h).instance ∈ ancL w A j := by
    rw [ancL_eq, dite_eq_left_of_eq_true (eq_true h)]
    exact List.mem_cons_of_mem _ (self_mem_ancL _)
  exact mem_instS.mpr ⟨⟨π, hπ, hsub hm⟩, rfl⟩

/-- **The cases of a counted instance**: the root, a row, or the instance of an application at a
good place in a frame of `LP` whose instance is counted. -/
theorem madeL_cases {j : Instance} (h : MadeL w A j) :
    j = .mk w.ctx.prog.root [] [] ∨
      (∃ d q l k, j = .mk d (q ++ [.label l, .position k]) [] ∧ w.ctx.prog.RequestRows A d ∧
        ((k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
          Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n)) ∨
      ∃ Φ, AppMadeL w A j Φ := by
  cases h with
  | root => exact Or.inl rfl
  | row hr hk => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, hr, hk⟩)
  | app hg hF hi => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hg, hF, hi⟩)

/-! ## One counted instance per sited path -/

/-- **Two counted instances in the regions with one path at a site are one.** -/
theorem madeL_paths (hsc : Scoped w.ctx.prog A) {j₁ : Instance} (h₁ : MadeL w A j₁) :
    (RegionL w).inst j₁ → ∀ {j₂ : Instance}, MadeL w A j₂ → (RegionL w).inst j₂ →
      ∀ {d : Nat}, w.ctx.evidence.site j₁.path = some d → j₁.path = j₂.path → j₁ = j₂ := by
  have hsr := Ctx.sitesRight w.ctx
  have hdef : ∀ {i₁ i₂ : Instance} {d : Nat}, (RegionL w).inst i₁ → (RegionL w).inst i₂ →
      w.ctx.evidence.site i₁.path = some d → i₁.path = i₂.path →
      i₁.definition = i₂.definition := by
    intro i₁ i₂ d hR₁ hR₂ hs hp
    have hz : Segment.position 0 ∉ i₁.path := site_noZero ((hsr _ d).mp hs)
    have e₁ := hR₁.1 _ (Key.matches_self hz) d hs
    have e₂ := hR₂.1 _ (by rw [← hp]; exact Key.matches_self hz) d hs
    rw [← e₁, ← e₂]
  induction h₁ with
  | root =>
    intro _ j₂ h₂ _ d _ hp
    cases h₂ with
    | root => rfl
    | row => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | app => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
  | @row d₁ q₁ l₁ k₁ hr₁ hk₁ =>
    intro hR₁ j₂ h₂ hR₂ d hs hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [Instance.path])
    | @row d₂ q₂ l₂ k₂ _ _ =>
      have hd := hdef hR₁ hR₂ hs hp
      simp only [Instance.path] at hp
      simp only [Instance.definition] at hd
      rw [hp, hd]
    | @app Φ f n args _ _ _ =>
      change _ = (appInstW Φ f n args).path at hp
      rw [appInstW_path] at hp
      exact absurd hp (row_ne_app _ _ _ _ _ _)
  | @app Φ₁ f₁ n₁ args₁ hg₁ hF₁ hi₁ ih =>
    intro hR₁ j₂ h₂ hR₂ d hs hp
    cases h₂ with
    | root => exact absurd (congrArg List.length hp) (by simp [appInstW, Instance.path])
    | row =>
      change (appInstW Φ₁ f₁ n₁ args₁).path = _ at hp
      rw [appInstW_path] at hp
      exact absurd hp.symm (row_ne_app _ _ _ _ _ _)
    | @app Φ₂ f₂ n₂ args₂ hg₂ hF₂ hi₂ =>
      have hd := hdef hR₁ hR₂ hs hp
      change (appInstW Φ₁ f₁ n₁ args₁).path = (appInstW Φ₂ f₂ n₂ args₂).path at hp
      have hs' := hs
      change w.ctx.evidence.site (appInstW Φ₁ f₁ n₁ args₁).path = some d at hs'
      rw [appInstW_path, appInstW_path] at hp
      rw [appInstW_path] at hs'
      obtain ⟨hpp, rfl, hpos⟩ := app_path_inj hp
      have hnil : Φ₁.positions = [] := by
        by_contra hne
        exact FramesSitedProof.site_pos_none hsr hne hs'
      rw [hnil] at hs'
      simp only [List.map_nil, List.append_nil] at hs'
      obtain ⟨d0, -, -, hs0, -⟩ := FramesSitedProof.site_app_inv hsr hs'
      have hii : Φ₁.instance = Φ₂.instance :=
        ih (regionL_inst (regionF_lp hF₁).instance') hi₂ (regionL_inst (regionF_lp hF₂).instance')
          hs0 hpp
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hg₁
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hg₂
      rw [hii] at ho₁
      obtain ⟨how, -, rfl, rfl⟩ := apply_key_unique hsc ho₁ ho₂
      have hb₁ : Φ₁.bound = [] := by
        have : Φ₁.positions.length = 0 := by rw [hnil]; rfl
        simpa [Frame.positions] using this
      have hb₂ : Φ₂.bound = [] := by
        have : Φ₂.positions.length = 0 := by rw [← hpos, hnil]; rfl
        simpa [Frame.positions] using this
      have hΦ : Φ₁ = Φ₂ := by
        obtain ⟨i₁, bs₁, ow₁⟩ := Φ₁
        obtain ⟨i₂, bs₂, ow₂⟩ := Φ₂
        simp only [Frame.instance, Frame.bound, Frame.owner] at hii hb₁ hb₂ how
        rw [hii, hb₁, hb₂, how]
      rw [hΦ]

/-- **What the request supplies of a member over `instS`** (`supp` of `TotG`): at most `rows`, and
nothing unless the member may be supplied. -/
theorem instS_supp (hS : Setup w.ctx A L) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {d : Nat} {D : Definition}
    (hD : w.ctx.prog.definitions[d]? = some D) {l : Nat} {Ty : Ty}
    (hT : w.ctx.prog.memberTy d l = some Ty) :
    ∑ i ∈ instS w A s d, suppLen w.ctx i l ≤ if Ty.Suppliable then L.rows else 0 := by
  have hsr := Ctx.sitesRight w.ctx
  have hsited : ∀ i ∈ instS w A s d, w.ctx.req (i.path ++ [.label l]) ≠ none →
      w.ctx.evidence.site i.path = some d := by
    intro i hi hne
    obtain ⟨p, l', d', D', m', hk, hsite, -⟩ := hS.intake.1 _ hne
    obtain ⟨hp, -⟩ := List.append_inj' hk (by simp)
    subst hp
    have hz : Segment.position 0 ∉ i.path := site_noZero ((hsr _ d').mp hsite)
    have e := (instS_cw hs hi).2.1 _ (Key.matches_self hz) d' hsite
    rw [e, instS_defn s d i hi] at hsite
    exact hsite
  have hkey : ∀ i ∈ instS w A s d, w.ctx.req (i.path ++ [.label l]) ≠ none → Ty.Suppliable := by
    intro i hi hne
    obtain ⟨p, l', d', D', m', hk, hsite, hD', hm', hg, hsup, -⟩ := hS.intake.1 _ hne
    obtain ⟨hp, hl'⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    subst hp
    have h1 := hsited i hi hne
    rw [hsite] at h1
    have h2 : d' = d := Option.some.inj h1
    subst h2
    rw [hD'] at hD
    cases hD
    unfold Program.memberTy at hT
    simp only [hD', Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
    rw [← hT]
    exact hsup
  by_cases hsu : Ty.Suppliable
  · simp only [hsu, ↓reduceIte]
    obtain ⟨ks, hks, hsum⟩ := hS.intake.2.2
    set wt : Key → Nat := fun k => ((w.ctx.req k).map ReqVal.weight).getD 0 with hw
    have h1 : ∑ i ∈ instS w A s d, suppLen w.ctx i l =
        ∑ i ∈ (instS w A s d).filter (fun i => w.ctx.req (i.path ++ [.label l]) ≠ none),
          wt (i.path ++ [.label l]) := by
      rw [Finset.sum_filter_of_ne]
      · rfl
      · intro i _ hne hnone
        apply hne
        simp [hw, hnone]
    rw [h1]
    have hinj : Set.InjOn (fun i : Instance => i.path ++ [Segment.label l])
        ↑((instS w A s d).filter (fun i => w.ctx.req (i.path ++ [.label l]) ≠ none)) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter] at hi hj
      have hci := instS_cw hs hi.1
      have hcj := instS_cw hs hj.1
      exact madeL_paths hS.planned.haccepted.hscope hci.1 hci.2 hcj.1 hcj.2
        (hsited i hi.1 hi.2) (List.append_cancel_right hij)
    rw [← Finset.sum_image (f := wt) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset ?_) hsum
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter] at hi
    exact hks _ hi.2
  · simp only [hsu, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    unfold suppLen
    by_cases hne : w.ctx.req (i.path ++ [.label l]) = none
    · simp [hne]
    · exact absurd (hkey i hi hne) hsu

/-! ## The makers in the nodes of the bound -/

/-- **The maker of a counted instance is a place of the nodes**, lifted, when its instance is one of
`I`. -/
theorem maker_rootPlaces (W : ChWorld w A L) (hsh : Shaped w.ctx.prog A) (N : Nat)
    (I : Nat → Finset Instance) {j : Instance} {Φ : Frame} (h : AppMadeL w A j Φ)
    (hI : Φ.instance ∈ I Φ.instance.definition) :
    ∃ f n args, j = appInstW Φ f n args ∧ LiftSrc w Φ ∧
      (⟨liftF Φ, .apply f n args⟩ : Place) ∈ BoundProof.rootPlaces w.ctx.prog A N (gMemo w A) I := by
  obtain ⟨f, n, args, rfl, hg, hF, -⟩ := h
  have hL := legit_of_lp hF
  have hz := zeroCh_of_legit W.fix (OutcomeChain.goodP_frame hg) hL
  refine ⟨f, n, args, rfl, ⟨hL, hz⟩, ?_⟩
  rcases lift_cover_g hsh W N I hg hL hz (pin_of_lp hF) hI with h | h
  · exact h
  · exact absurd h (not_sizeOf_apply rfl)

/-- The instance an application of `d` makes in the frame a lifted frame is told from. -/
noncomputable def gMk (w : World) (d n : Nat) (args : List (Nat × Expr)) (Φ' : Frame) : Instance :=
  if h : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = Φ' then appInstW h.choose d n args else .mk d [] []

theorem gMk_lift {Φ : Frame} (hΦ : LiftSrc w Φ) (d n : Nat) (args : List (Nat × Expr)) :
    gMk w d n args (liftF Φ) = appInstW Φ d n args := by
  have h : ∃ Φ', LiftSrc w Φ' ∧ liftF Φ' = liftF Φ := ⟨Φ, hΦ, rfl⟩
  unfold gMk
  rw [dite_eq_left_of_eq_true (eq_true h), liftSrc_choose hΦ h]

/-- The instances of `instS` with no maker other than the root: the rows. -/
noncomputable def rowsS (w : World) (A : Annotations) (s : Finset Place) (d : Nat) :
    Finset Instance :=
  (instS w A s d).filter fun j => ¬ (∃ Φ, AppMadeL w A j Φ) ∧ j ≠ .mk w.ctx.prog.root [] []

/-- **The rows of `instS` are rows of a definition whose rows a request may give**, at the
position `0` or a row the request gives. -/
theorem rowsS_cases {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {d : Nat}
    {j : Instance} (hj : j ∈ rowsS w A s d) :
    ∃ q l k, j = .mk d (q ++ [.label l, .position k]) [] ∧ w.ctx.prog.RequestRows A d ∧
      ((k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
          Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) := by
  obtain ⟨hjS, hnm, hnr⟩ := Finset.mem_filter.mp hj
  have hd := instS_defn s d j hjS
  rcases madeL_cases (instS_cw hs hjS).1 with h | ⟨d', q, l, k, rfl, hr, hk⟩ | h
  · exact absurd h hnr
  · simp only [Instance.definition] at hd
    subst hd
    exact ⟨q, l, k, rfl, hr, hk⟩
  · exact absurd h hnm

/-- **The cases of `card_instances_le_gen` for `instS`.** -/
theorem instS_case (W : ChWorld w A L) (hsh : Shaped w.ctx.prog A) (N : Nat) {s : Finset Place}
    (d : Nat) : ∀ j ∈ instS w A s d, (j = .mk w.ctx.prog.root [] [] ∧ d = w.ctx.prog.root) ∨
      (∃ (Φ' : Frame) (n : Nat) (args : List (Nat × Expr)),
        (⟨Φ', .apply d n args⟩ : Place) ∈ BoundProof.rootPlaces w.ctx.prog A N (gMemo w A)
          (instS w A s) ∧ j = gMk w d n args Φ') ∨
      j ∈ rowsS w A s d := by
  intro j hj
  by_cases hm : ∃ Φ, AppMadeL w A j Φ
  · have hsp := Classical.choose_spec hm
    obtain ⟨f, n, args, hj', hL, hπ⟩ :=
      maker_rootPlaces W hsh N (instS w A s) hsp (instS_maker hj hm)
    have hf : f = d := by
      have := instS_defn s d j hj
      rw [hj'] at this
      exact this
    subst hf
    refine Or.inr (Or.inl ⟨_, n, args, hπ, ?_⟩)
    rw [gMk_lift hL]
    exact hj'
  · by_cases hr : j = .mk w.ctx.prog.root [] []
    · refine Or.inl ⟨hr, ?_⟩
      have := instS_defn s d j hj
      rw [hr] at this
      exact this.symm
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hj, hm, hr⟩))

/-- **The arguments of `instS`** (`args` of `TotG`). -/
theorem instS_args (W : ChWorld w A L) (hsh : Shaped w.ctx.prog A) (N : Nat) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) (d l : Nat) :
    ∑ i ∈ instS w A s d, aLenW w A i l ≤
      appSumG w.ctx.prog A N (gMemo w A) (tMemo w A) (instS w A s) d l := by
  refine args_leG hsh (gMemo w A) (tMemo w A) (instS w A s) (aLenW w A) d l (gMk w d) ?_
  intro i hi hne
  by_cases hm : ∃ Φ, AppMadeL w A i Φ
  · obtain ⟨Φ0, hsp, hΦ0⟩ : ∃ Φ0, AppMadeL w A i Φ0 ∧
        Φ0.instance ∈ instS w A s Φ0.instance.definition :=
      ⟨_, Classical.choose_spec hm, instS_maker hi hm⟩
    obtain ⟨f, n, args, hj', hL, hπ⟩ := maker_rootPlaces W hsh N (instS w A s) hsp hΦ0
    have hf : f = d := by
      have := instS_defn s d i hi
      rw [hj'] at this
      exact this
    subst hf
    obtain ⟨p, D, ro, ν, hD, hro, hν, Φ'', hΦ'', heq⟩ := mem_rootPlaces.mp hπ
    obtain ⟨hΦe, hν1⟩ := Place.mk.inj heq
    obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.mp hro
    obtain ⟨k3, hk3⟩ := List.mem_iff_getElem?.mp hν
    refine ⟨p, k2, k3, _, D, ro, ν, n, args, hD, hk2, hk3, hν1.symm, hΦe ▸ hΦ'', ?_, ?_⟩
    · rw [hj']
      simp only [aLenW, Instance.argument, appInstW, Instance.arguments, List.find?_map, argT]
      cases hfd : args.find? (fun x => decide (x.1 = l)) with
      | none => simp [hfd]
      | some a0 => simp [hfd, lenThunkW]
    · rw [gMk_lift hL]
      exact hj'
  · exfalso
    apply hne
    rcases madeL_cases (instS_cw hs hi).1 with h | ⟨d', q, l', k, h, -⟩ | h
    · rw [h]; rfl
    · rw [h]; rfl
    · exact absurd h hm

/-! ## The rows of `instS` -/

/-- **The rows of `instS` are at most `2 * rows`**, and none unless a member open to the request is a
list of them, when every row at the position `0` among them is the representative of its class and
reached: the rows the request gives are at most its weight (`Ctx.Intake`), and the representatives
at most `rowLimit` (`reps_card_le_reached`). -/
theorem rowsS_card (hS : Setup w.ctx A L) (hrl : w.rowLimit = L.rows) {ch : Key → Key}
    (hch : ClassChoice w ch) {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) (d : Nat)
    (hrep0 : ∀ j ∈ rowsS w A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
      ch j.path = j.path ∧ Ren.Reached w j.path d) :
    (rowsS w A s d).card ≤ if w.ctx.prog.RequestRows A d then 2 * L.rows else 0 := by
  by_cases hr : w.ctx.prog.RequestRows A d
  · simp only [hr, ↓reduceIte]
    obtain ⟨ks, hks, hsum⟩ := hS.intake.2.2
    let nk : Key → Nat := fun k => ((w.ctx.req k).map ReqVal.weight).getD 0
    let T0 : Finset Instance := (rowsS w A s d).filter fun j =>
      ∃ q l, j.path = q ++ [.label l, .position 0]
    let T1 : Finset Instance :=
      ks.biUnion fun k => (Finset.range (nk k)).image fun j0 => Instance.mk d (k ++ [.position (j0 + 1)]) []
    have hsub : rowsS w A s d ⊆ T0 ∪ T1 := by
      intro j hj
      obtain ⟨q, l, k, rfl, -, hk⟩ := rowsS_cases hs hj
      rcases hk with ⟨rfl, -, -⟩ | ⟨n, hn, h1, h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, q, l, rfl⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q ++ [.label l],
          hks _ (by rw [hn]; simp), Finset.mem_image.mpr ⟨k - 1, ?_, ?_⟩⟩)
        · have : nk (q ++ [.label l]) = n := by simp [nk, hn, ReqVal.weight]
          rw [Finset.mem_range, this]
          omega
        · have : k - 1 + 1 = k := by omega
          simp [this]
    have h0 : T0.card ≤ L.rows := by
      have hinj : Set.InjOn Instance.path ↑T0 := by
        intro i hi j hj hij
        obtain ⟨q, l, k, rfl, -⟩ := rowsS_cases hs (Finset.mem_filter.mp hi).1
        obtain ⟨q', l', k', rfl, -⟩ := rowsS_cases hs (Finset.mem_filter.mp hj).1
        simp only [Instance.path] at hij
        rw [hij]
      rw [← Finset.card_image_of_injOn hinj, ← hrl]
      refine reps_card_le_reached hch (dd := d) _ fun R hR => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨hjr, q, l, hq⟩ := Finset.mem_filter.mp hj
      obtain ⟨q', l', k', hje, -, hk⟩ := rowsS_cases hs hjr
      obtain ⟨hc, hre⟩ := hrep0 j hjr q l hq
      have hq' := hq
      rw [hje] at hq'
      simp only [Instance.path] at hq'
      rcases hk with ⟨rfl, hroot, hrows⟩ | ⟨n, -, h1, -⟩
      · rw [hje]
        rw [hje] at hc hre
        exact ⟨hroot, hc, hrows, hre⟩
      · exfalso
        have := (List.append_inj' hq' rfl).2
        simp only [List.cons.injEq, Segment.position.injEq] at this
        omega
    have h1 : T1.card ≤ L.rows := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun k _ =>
        Finset.card_image_le.trans (le_of_eq (Finset.card_range _))).trans ?_
      exact hsum
    calc (rowsS w A s d).card ≤ (T0 ∪ T1).card := Finset.card_le_card hsub
      _ ≤ T0.card + T1.card := Finset.card_union_le _ _
      _ ≤ 2 * L.rows := by omega
  · simp only [hr, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨-, -, -, -, hr', -⟩ := rowsS_cases hs hj
    exact hr hr'

/-! ## The count of `instS`, jointly with the nodes, by depth -/

/-- **`instS` has at most `framesOf` instances per definition, and the nodes of `gMemo` over it at
most their frames**, given the rows (`hrows`) and type soundness at the nodes (`hwithin`): by depth
from the leaves, as `count_answer`, with `hn_world` for the nodes. -/
theorem instS_count (W : ChWorld w A L) (hS : Setup w.ctx A L) {s : Finset Place}
    (hs : ∀ π ∈ s, HoldF (CW w A) π.frame)
    (hrows : ∀ d, (rowsS w A s d).card ≤ if w.ctx.prog.RequestRows A d then 2 * L.rows else 0)
    (hwithin : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo w A) (instS w A s d)
        (w.ctx.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    (∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      (instS w A s d).card ≤ w.ctx.prog.framesOf A L.rows d) ∧
    (∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo w A) (instS w A s d)
        (w.ctx.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1) := by
  have hacc := hS.planned.haccepted
  have hsh := hacc.hshaped
  have hn := hn_world W hS (instS w A s) (instS_defn s)
    (fun _ _ hD _ _ hT => instS_supp hS hs hD hT) (fun d l => instS_args W hsh L.rows hs d l)
    hwithin
  have key : ∀ m d D, w.ctx.prog.definitions[d]? = some D →
      w.ctx.prog.definitions.length ≤ w.ctx.prog.dnum A d + m →
      (instS w A s d).card ≤ w.ctx.prog.framesOf A L.rows d := by
    intro m
    induction m with
    | zero =>
      intro d D hD hlen
      have := (List.getElem?_eq_some_iff.mp hD).1
      have := w.ctx.prog.dnum_lt_length hacc.hscope this
      omega
    | succ m ih =>
      intro d D hD hlen
      have hc : ∀ (q : Nat) (D' : Definition), w.ctx.prog.definitions[q]? = some D' →
          w.ctx.prog.dnum A d + 1 ≤ w.ctx.prog.dnum A q →
          (instS w A s q).card ≤ w.ctx.prog.framesOf A L.rows q :=
        fun q D' hD' hq => ih q D' hD' (by omega)
      refine card_instances_le_gen hacc.hscope (.mk w.ctx.prog.root [] []) d (rowsS w A s d)
        (gMk w d) (hrows d) (instS_case W hsh L.rows d) ?_
      intro p D' hD' ro hro ν hν hap
      have hpd : w.ctx.prog.dnum A d + 1 ≤ w.ctx.prog.dnum A p := by
        obtain ⟨o, ho, h1⟩ := rootNodes_occ (gMemo w A) (instS w A s p)
          (w.ctx.prog.framesOf A L.rows p) ro ν hν
        have hr : ro.2 ∈ D'.roots A p := List.mem_map_of_mem hro
        cases hf : ν.1 with
        | apply f n args =>
          have hfd : f = d := by simpa [isApplyOf, projN, hf] using hap
          have := apply_lt hacc.hscope hD' hr 0 ho (f := f) (n := n) (args := args) (h1.trans hf)
          subst hfd
          omega
        | _ => simp [isApplyOf, projN, hf] at hap
      exact hn (w.ctx.prog.dnum A d + 1) hc p D' hD' hpd ro hro ν hν
  have hI : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      (instS w A s d).card ≤ w.ctx.prog.framesOf A L.rows d := fun d D hD =>
    key w.ctx.prog.definitions.length d D hD
      (by have := (List.getElem?_eq_some_iff.mp hD).1; omega)
  exact ⟨hI, fun d D hD => hn 0 (fun q D' hq _ => hI q D' hq) d D hD (Nat.zero_le _)⟩

/-! ## The canonical places of `query` -/

/-- **A set whose finite subsets have at most `n` places is held by a finset of at most `n`.** -/
theorem finLe_of_subsets {S : Set Place} {n : Nat}
    (h : ∀ s : Finset Place, (∀ π ∈ s, π ∈ S) → s.card ≤ n) : FinLe S n := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := h t fun π hπ => ht hπ
    omega
  exact ⟨hfin.toFinset, fun π hπ => hfin.mem_toFinset.mpr hπ,
    h _ fun π hπ => hfin.mem_toFinset.mp hπ⟩

variable {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}

/-- **A finite set of canonical places of the table of `query` has at most `Dc` places**, given the
rows of its instances and type soundness at the nodes. -/
theorem canon_sub_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (s : Finset Place)
    (hsub : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec)
    (hrows : ∀ d, (rowsS (c.widening A L) A s d).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0)
    (hwithin : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo (c.widening A L) A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    s.card ≤ Dc c.prog A L.rows := by
  have E := env_widening hS
  have W := chWorld_widening hS
  have hg0 := answer_good_widening hS (chOf c A L) hT e he
  have hcw : ∀ π ∈ s, GoodP (c.widening A L) A π ∧ HoldF (CW (c.widening A L) A) π.frame :=
    fun π hπ => ids_cw_widening hS hT he hch hrep (hsub π hπ).1
  have hrecL : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Legit (c.widening A L)) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Legit (c.widening A L)) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_legit E.ranked hg hF (hrep σ a ha)
  have hinj := ids_liftP_injOn (k := .query) E hch (changes_widening hS) hrecL hg0
    (entry_legit_widening hS hT he)
  have hinjS : Set.InjOn liftP (↑s : Set Place) :=
    hinj.mono fun π hπ => (hsub π hπ).1
  obtain ⟨hI, hn⟩ := instS_count W hS (fun π hπ => (hcw π hπ).2) hrows hwithin
  have hX : ∀ π ∈ (↑s : Set Place), liftP π ∈ BoundProof.rootPlaces c.prog A L.rows
      (gMemo (c.widening A L) A) (instS (c.widening A L) A s) ∨
      liftP π ∈ sizeOfPlaces c.prog (instS (c.widening A L) A s) := by
    intro π hπ
    obtain ⟨hg, hF⟩ := hcw π hπ
    have hL := legit_of_lp (lp_of_cw hF)
    exact lift_cover_g hS.planned.haccepted.hshaped W L.rows (instS (c.widening A L) A s) hg hL
      (zeroCh_of_legit (changes_widening hS) (OutcomeChain.goodP_frame hg) hL)
      (pin_of_lp (lp_of_cw hF)) (instS_self hπ)
  obtain ⟨t, ht, hc⟩ := finLe_bound c.prog A L.rows (gMemo (c.widening A L) A)
    (instS (c.widening A L) A s) ↑s hinjS hI hn hX
  have hst : s ⊆ t := fun π hπ => ht π hπ
  have := Finset.card_le_card hst
  simp only [Dc, Cm]
  omega

/-- **`canon` of `PlaceCounts` for `query` with the instances built** (`instS`): the canonical places
of the table of `query` are held by a finset of at most `Dc` places when the records of the run are
exact (`hrep`), given, for every finite set of them, the rows of their instances (`hrows`) and type
soundness at the nodes of the bound (`hwithin`). -/
theorem canon_widening_inst (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hrows : ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) →
      ∀ d, (rowsS (c.widening A L) A s d).card ≤ if c.prog.RequestRows A d then 2 * L.rows else 0)
    (hwithin : ∀ s : Finset Place,
      (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) →
      ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo (c.widening A L) A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) :=
  finLe_of_subsets fun s hs =>
    canon_sub_widening hS hT he hch hrep s hs (hrows s hs) (hwithin s hs)

/-- **`canon_widening_inst` with the rows counted** (`rowsS_card`): what is left of the rows is that
every row at the position `0` among the instances of a finite set of canonical places is the
representative of its class and reached (`hrep0`). -/
theorem canon_widening_reps (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hrep0 : ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) →
      ∀ d, ∀ j ∈ rowsS (c.widening A L) A s d, ∀ q l, j.path = q ++ [.label l, .position 0] →
        ch j.path = j.path ∧ Ren.Reached (c.widening A L) j.path d)
    (hwithin : ∀ s : Finset Place,
      (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) →
      ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo (c.widening A L) A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) :=
  canon_widening_inst hS hT he hch hrep
    (fun s hs d => rowsS_card hS rfl hch
      (fun π hπ => (ids_cw_widening hS hT he hch hrep (hs π hπ).1).2) d (hrep0 s hs d))
    hwithin

end Lemma.Link.RoomCount
