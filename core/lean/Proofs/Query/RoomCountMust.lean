module
public import Proofs.Query.RoomCountInst

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-14): **the counted instances of the run of
`must`**, the check `CW` of `RoomCountInst` with `LegitM` in place of `Legit` on the binders.

The entry of `must` is an entry of the answer of `total` (a run of the request `c`); its frame binds
rows of the request at positions `j + 1` over lists that change in the accepting world (`EntryBind`,
`RoomCountLegitMust`), and its instance may be a row the request gives, which the accepting world
(whose request supplies nothing) does not make. So:

- `LPM w w' A`: the regions without their roots (`RegionL w`), `LegitM w w'` and `Pin w A` on the
  binders.
- `MadeLM w w' A`: the root; a row of a definition whose rows a request may give, at the position
  `0` (a root of `w`) or a row the request of `w'` gives; or the instance of an application at a good
  place in a frame of `LPM` whose instance is again made.
- `CWM w w' A`: `MadeLM` and `RegionL w` on the instances, `LPM` on the binders.

The accepting world keeps `CWM` (`worldCheck_cwm`: it gives no request row), the swap of a root keeps
it (`cwm_swap`), so the run keeps it (`keeps_cwm`), and the frame of every entry of the answer
satisfies it (`entry_cwm_accepting`): every place of the table of `must` is good and in a frame of
`CWM` (`ids_cwm_accepting`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

variable {w w' : World} {A : Annotations} {L : Limits}

/-! ## The checks -/

/-- A binder that is not legit in `w` is over a list place that is good in `w'`: a binder of the
answer is over an entry of the answer, good in the widening world. -/
def PinW (w w' : World) (A : Annotations) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  LegitBind w Φ op t j ∨ ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w' A ⟨Φ, l⟩

/-- A binder of `must` the bound counts: in the regions without their roots, legit in `w` or a binder
of the answer (`LegitM`), over a good list at a position other than `0`, and, if not legit in `w`,
over a list place good in `w'` (`PinW`). -/
def LPBindM (w w' : World) (A : Annotations) (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Prop :=
  (RegionL w).bind Φ.instance t ∧ (LegitM w w').bind Φ op t j ∧ (Pin w A).bind Φ op t j ∧
    PinW w w' A Φ op t j

/-- **The check of the frames of the makers of `must`.** -/
def LPM (w w' : World) (A : Annotations) : Check where
  inst i := (RegionL w).inst i
  bind := LPBindM w w' A

/-- **An instance of the run of `must`, with makers whose frames are of `LPM`**: the root; a row of a
definition whose rows a request may give, at the position `0` (a root of `w`) or a row the request
of `w'` gives; or the instance of an application at a good place in a frame of `LPM` whose instance
is made. -/
inductive MadeLM (w w' : World) (A : Annotations) : Instance → Prop where
  | root : MadeLM w w' A (.mk w.ctx.prog.root [] [])
  | row {d : Nat} {q : Key} {l k : Nat} (h : w.ctx.prog.RequestRows A d)
      (hk : (k = 0 ∧ IsRoot w (q ++ [.label l, .position 0]) d ∧
        Key.rows (q ++ [.label l, .position 0]) ≤ w.rowLimit) ∨
        ∃ n, w'.ctx.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ k ∧ k ≤ n) :
      MadeLM w w' A (.mk d (q ++ [.label l, .position k]) [])
  | app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
      (hF : HoldF (LPM w w' A) Φ) (hi : MadeLM w w' A Φ.instance) :
      MadeLM w w' A (appInstW Φ f n args)

/-- **The check of the instances of `must`.** -/
def CWM (w w' : World) (A : Annotations) : Check where
  inst i := MadeLM w w' A i ∧ (RegionL w).inst i
  bind := LPBindM w w' A

theorem lpm_of_cwm {Φ : Frame} (h : HoldF (CWM w w' A) Φ) : HoldF (LPM w w' A) Φ :=
  ReachHold.monoF (C := CWM w w' A) (C' := LPM w w' A) (fun _ h => h.2) (fun _ _ _ _ h => h) h

theorem legitM_of_lpm {Φ : Frame} (h : HoldF (LPM w w' A) Φ) : HoldF (LegitM w w') Φ :=
  ReachHold.monoF (C := LPM w w' A) (C' := LegitM w w') (fun _ _ => trivial)
    (fun _ _ _ _ h => h.2.1) h

theorem pin_of_lpm {Φ : Frame} (h : HoldF (LPM w w' A) Φ) : HoldF (Pin w A) Φ :=
  ReachHold.monoF (C := LPM w w' A) (C' := Pin w A) (fun _ _ => trivial) (fun _ _ _ _ h => h.2.2.1) h

theorem regionF_lpm {Φ : Frame} (h : HoldF (LPM w w' A) Φ) :
    FramesSitedProof.HoldF (RegionL w) Φ :=
  MadeXProof.toRF (C := LPM w w' A) (C' := RegionL w) (fun _ h => h) (fun _ _ _ _ h => h.1) h

theorem regionF_cwm {Φ : Frame} (h : HoldF (CWM w w' A) Φ) :
    FramesSitedProof.HoldF (RegionL w) Φ :=
  regionF_lpm (lpm_of_cwm h)

theorem madeLM_of_cwm {Φ : Frame} (h : HoldF (CWM w w' A) Φ) : MadeLM w w' A Φ.instance :=
  h.instance'.holds.1

/-- **A frame of `LP` is a frame of `LPM`**: a legit binder is a binder of `LegitM`. -/
theorem lpm_of_lp {Φ : Frame} (h : HoldF (LP w A) Φ) : HoldF (LPM w w' A) Φ :=
  ReachHold.monoF (C := LP w A) (C' := LPM w w' A) (fun _ h => h)
    (fun _ _ _ _ h => ⟨h.1, Or.inl h.2.1, h.2.2, Or.inl h.2.1⟩) h

/-- A counted instance of `must` is open to the request at every member with a `given` that no
argument binds (as `open_of_madeL`). -/
theorem open_of_madeLM {i : Instance} (h : MadeLM w w' A i) : OpenAt w A i := by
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

/-- **A world whose request gives no rows keeps `CWM`** (the accepting world), when every key it may
supply is a key of a member. -/
theorem worldCheck_cwm (E : Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hnr : ∀ k, w.ctx.req k = none) : WorldCheck w A (CWM w w' A) where
  root := ⟨.root, (worldCheck_regionL E).root⟩
  app {Φ f n args} hg hF hm :=
    ⟨MadeLM.app hg (lpm_of_cwm hF) (madeLM_of_cwm hF),
      (worldCheck_regionL E).app hg (regionF_cwm hF) hm⟩
  row {Φ l fb D m dd n} _ _ _ _ _ _ hr := by
    rw [hnr] at hr
    cases hr
  sup {Φ l D m dd} hF hb hD hm hT hs hN := by
    refine ⟨?_, (worldCheck_regionL E).sup (regionF_cwm hF) hb hD hm hT hs hN⟩
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    have hroot : IsRoot w (Φ.keyOf l ++ [.position 0]) dd :=
      ⟨Φ, l, D, m, rfl, (regionL_inst (regionF_cwm hF).instance').1, hD, hm, hT, hs⟩
    show MadeLM w w' A (.mk dd (Φ.keyOf l ++ [.position 0]) [])
    rw [hkey] at hroot hN ⊢
    refine MadeLM.row ?_ (Or.inl ⟨rfl, hroot, hN⟩)
    obtain ⟨k, hmk, hk⟩ := unsettled_key E.hyp.setup.intake hO hs
    exact requestRows_of (open_of_madeLM (madeLM_of_cwm hF)) hb hD hm
      (given_of_key (regionL_inst (regionF_cwm hF).instance').1 hk
        (by simpa [Frame.keyOf] using hmk) hD hm) hT
  list {π v ts j t} hg hF hnc hm hv ht op b hbo :=
    ⟨(worldCheck_regionL E).list hg (regionF_cwm hF) hm hv (List.mem_of_getElem? ht),
      (worldCheck_legitM (A := A)).list hg (legitM_of_lpm (lpm_of_cwm hF)) hnc hm hv ht op b hbo,
      worldCheck_pin.list hg (pin_of_lpm (lpm_of_cwm hF)) hnc hm hv ht op b hbo,
      Or.inl ⟨π.expr, b, hbo, Or.inr ⟨j, rfl, hnc, v, ts, hm, hv, ht⟩⟩⟩
  pend {Φ op l b} hbo hmp hF :=
    ⟨(worldCheck_regionL E).pend (regionF_cwm hF),
      (worldCheck_legitM (A := A)).pend hbo hmp (legitM_of_lpm (lpm_of_cwm hF)),
      worldCheck_pin.pend hbo hmp (pin_of_lpm (lpm_of_cwm hF)),
      Or.inl ⟨l, b, hbo, Or.inl ⟨rfl, rfl, hmp⟩⟩⟩

/-! ## The swap of a root keeps the check -/

section Swap

variable {R R' : Key} {dd : Nat}

/-- The swap of a root for a root of its class keeps a binder of `LPM`. -/
theorem lpBindM_swap (E : Env w A L) (hO : OneClass w R R' dd) {Ψ : Frame} {op : Expr} {t : Thunk}
    {j : Nat} (hc : LPBindM w w' A Ψ op t j) (hΨ : oF (Below R R) Ψ) (ht : oT (Below R R) t) :
    LPBindM w w' A (rF (swapK R R') Ψ) op (rT (swapK R R') t) j := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  have hΨ' : oF (Below R R') Ψ := oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hΨ
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hEz : ¬ EntryBind w' Ψ op t j := fun hE =>
    hE.2.1 (below_zero hO (oI_path _ (oF_instance _ hΨ')))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OutcomeChain.rF_instance]
    exact bind_swap hO h1 (oF_instance _ hΨ) ht
  · rcases h2 with h2 | ⟨-, hz, -⟩
    · exact Or.inl (legitBind_swap E hO h2 hΨ')
    · exact (hz (below_zero hO (oI_path _ (oF_instance _ hΨ')))).elim
  · rcases h3 with rfl | ⟨l, b, hb, hg⟩
    · exact Or.inl rfl
    · have hp : oP (Below R R') (⟨Ψ, l⟩ : Place) := hΨ'
      exact Or.inr ⟨l, b, hb, (goodP_iff hW.laws hrw hp).mpr hg⟩
  · rcases h2 with h2 | h2
    · exact Or.inl (legitBind_swap E hO h2 hΨ')
    · exact (hEz h2).elim

/-- **The swap of a root for a root of its class keeps a frame of `LPM`** below the root. -/
theorem lpm_swap (E : Env w A L) (hO : OneClass w R R' dd) {Φ : Frame} (hF : HoldF (LPM w w' A) Φ)
    (ho : oF (Below R R) Φ) : HoldF (LPM w w' A) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := LPM w w' A) (C' := LPM w w' A)
    (fun _ hi hoi => instL_swap E hO hi hoi)
    (fun _ _ _ _ hc hΨ ht => lpBindM_swap E hO hc hΨ ht) hF ho

/-- **The swap of a root for a root of its class keeps an instance of `MadeLM`** below the root,
when no key of the request of `w'` has the position `0`. -/
theorem madeLM_swap (E : Env w A L) (hO : OneClass w R R' dd)
    (hrq : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {i : Instance} (h : MadeLM w w' A i) :
    oI (Below R R) i → MadeLM w w' A (rI (swapK R R') i) := by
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
      refine MadeLM.row hr (Or.inl ⟨rfl, ?_, ?_⟩)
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
      have := regionL_frame (regionF_lpm hF) hn
      rwa [ht] at this
    have hp : oP (Below R R') (⟨Φ, .apply f n args⟩ : Place) :=
      oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hoΦ
    have hsw : rI (swapK R R') (appInstW Φ f n args) =
        appInstW (rF (swapK R R') Φ) f n args := by
      rw [hq] at hpre ⊢
      exact swap_appInstW hpre
    rw [hsw]
    refine MadeLM.app ((goodP_iff hW.laws hrw hp).mpr hg) (lpm_swap E hO hF hoΦ) ?_
    rw [OutcomeChain.rF_instance]
    exact ih (oF_instance _ hoΦ)

/-- **The swap of a root for a root of its class keeps a frame of `CWM`** below the root. -/
theorem cwm_swap (E : Env w A L) (hO : OneClass w R R' dd)
    (hrq : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) {Φ : Frame}
    (hF : HoldF (CWM w w' A) Φ) (ho : oF (Below R R) Φ) : HoldF (CWM w w' A) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R) (C := CWM w w' A) (C' := CWM w w' A)
    (fun _ hi hoi => ⟨madeLM_swap E hO hrq hi.1 hoi, instL_swap E hO hi.2 hoi⟩)
    (fun _ _ _ _ hc hΨ ht => lpBindM_swap E hO hc hΨ ht) hF ho

end Swap

/-- **The run keeps `CWM`** in a world whose request gives no rows. -/
theorem keeps_cwm (E : Env w A L) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    (hnr : ∀ k, w.ctx.req k = none) (hrq : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k) :
    Keeps w A (CWM w w' A) :=
  keeps_of E (worldCheck_cwm E hO hnr) fun hO' _ hF ho => cwm_swap E hO' hrq hF ho

/-! ## The entries and the run in the accepting world -/

/-- **The frame of every entry of the answer of `total` satisfies `CWM`** of the accepting world and
the widening world: the answer makes its instances by applications at good places, by the rows of
the request, and binds rows at positions `j + 1` (binders of the answer, `EntryBind`). -/
theorem entry_cwm_accepting {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (CWM (c.accepting A L) (c.widening A L) A) e.place.frame := by
  have E : Env (c.accepting A L) A L := env_accepting hS
  have hA := hT.1
  have hall := hT.placedIn
  have hgood : ∀ a ∈ es, GoodP (c.accepting A L) A a.place :=
    answer_good_accepting hS (chOfA c A L) hT
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → ts[j]? = some t →
      (CWM (c.accepting A L) (c.widening A L) A).bind Φ op t (j + 1) := by
    intro Φ op l b v ts t j a hE hb ham hap hao hv ht
    obtain ⟨e', he', hep⟩ := hE
    have hpath : Segment.position 0 ∉ Φ.instance.path := by
      have := entry_path hS hA hall he'
      rw [hep] at this
      exact this
    have hga : GoodP (c.accepting A L) A ⟨Φ, l⟩ := by
      have := hgood a ham
      rw [hap] at this
      exact this
    have hgw : GoodP (c.widening A L) A ⟨Φ, l⟩ := by
      have := answer_good_widening hS (chOf c A L) hT a ham
      rw [hap] at this
      exact this
    exact ⟨fun n hn => absurd (MadeXProof.zero_of_rootAt hn) hpath,
      Or.inr ⟨by omega, hpath, answer_legitBind_widening hS hT hb ham hap hao hv ht⟩,
      Or.inr ⟨l, b, hb, hga⟩, Or.inr ⟨l, b, hb, hgw⟩⟩
  have hroot : (CWM (c.accepting A L) (c.widening A L) A).inst (.mk c.prog.root [] []) :=
    ⟨.root, (worldCheck_regionL E).root⟩
  refine (ReachHold.placedIn_holdF (C := CWM (c.accepting A L) (c.widening A L) A)
    (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    have hgx := hgood x hmem
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := CWM (c.accepting A L) (c.widening A L) A) hroot
      (fun f n args hex => ?_) (fun l fb D m dd n hex hD hm hTy hb hr j hj => ?_)
      (fun l b v ts hb hl hv j t ht => ?_) hM hF hs
    · simp only at hex
      subst hex
      exact ⟨MadeLM.app hgx (lpm_of_cwm hF) (madeLM_of_cwm hF),
        MadeXProof.regionL_app E hgx (regionF_cwm hF)⟩
    · have hk : (c.accepting A L).ctx.evidence.KeyOf (c.accepting A L).ctx.prog
          (Φ.instance.path ++ [.label l]) := hS.intake.1 _ (by rw [hr]; simp)
      refine ⟨MadeLM.row ?_ (Or.inr ⟨n, hr, by omega, by omega⟩),
        MadeXProof.regionL_row (regionF_cwm hF) hD hm hTy j⟩
      exact requestRows_of (open_of_madeLM (madeLM_of_cwm hF)) hb hD hm
        (given_of_key (regionL_inst (regionF_cwm hF).instance').1 hk (keyOf_matches hk) hD hm) hTy
    · obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
      exact hbind Φ ex l b v ts t j a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hE hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **Every place of the table of `must` is good and in a frame of `CWM`**, when the records of the
run are exact. -/
theorem ids_cwm_accepting {c : Ctx} {es : List Entry} {e : Entry} {ch : Key → Key}
    {rec : Place → ARec → Prop} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a) {π : Place}
    (h : Ids .must (c.accepting A L) ch e.place rec π) :
    GoodP (c.accepting A L) A π ∧ HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame := by
  have E : Env (c.accepting A L) A L := env_accepting hS
  have H := worldCheck_cwm (w' := c.widening A L) E open_accepting (fun _ => rfl)
  exact ids_hold E (keeps_cwm E open_accepting (fun _ => rfl) (req_noZero hS)) hch
    (fun σ a hg hF ha => rep_hold H E.ranked hg hF (hrep σ a ha))
    (answer_good_accepting hS (chOfA c A L) hT e he) (entry_cwm_accepting hS hT he) h

end Lemma.Link.RoomCount
