module

public import Proofs.QueryOutcomeChainPin

/-! Part OE of goal 5, run 22: **`ChainMadeX` holds** (`OutcomeReach.chainMadeX`, no premise): the
instances of the chains of a reached place are made by the world (`MadeX`), with the sources of one
setup (`SrcC`).

The induction is that of `reachedHoldI` (run 18, `Reaching`), with a `FrameHold` check that the world
keeps (`madeXC`): every instance is made (`MadeX`) and in the regions without their roots (`RegionL`,
run 19), and every binder at a position `j + 1` is the element `j` of a source value (`SrcI`) of the
list place of its operator in the frame outside it, and holds only keys below each root of the path of
its frame. The sources: a list outcome of a good place that does not change in the world; in the
accepting world of the setup also one of its widening world, at a list place in a frame whose
instance path has no position `0` (the frames of the entries of `total`, `entry_path`).

- The world keeps it (`worldCheckX`): `FrameHold.WorldCheck.list` gives the index of the element and
  that the list place does not change (run 22's change of `QueryOutcomeFrameHold`).
- The entries (`entry_holdX`): a binder of an entry frame is an element of a list of the answer at a
  place of the answer, whose value is an outcome of the widening world there (`entries_mayOut_widening`)
  that does not change there (`not_mayBePresent_total`).
- The canonical places (`madeXC_swap`): the swap of a root `R` for its representative `R'` keeps a made
  instance below `R` made: the row at `R` becomes the root `R'` (`MadeX.rootRow`, the definition of the
  row is that of the root, `row_root_def`), a root below `R` a root below `R'` (`isRoot_shift`), and an
  application below `R` is made in a frame of the regions below `R`, whose sources the swap keeps
  (`srcW_swap`: `goodP_iff`, `noChange_ren`, `mayOut_ren`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace MadeXProof

open FrameHold Ren Demand QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The check -/

/-- **The check of the made instances of the widening world** with its own sources (`SrcW`): the
frames of the entries of the answer satisfy it (run 28: a binder of an entry frame of the accepting
world is an element of a list of the widening world, whose frame satisfies it). -/
def madeXW (A : Annotations) (c : Ctx) (L : Limits) : FrameHold.Check :=
  ⟨fun i => MadeX (c.widening A L) A (SrcW (c.widening A L) A) i ∧ (RegionL (c.widening A L)).inst i,
    fun Φ op t j => (RegionL (c.widening A L)).bind Φ.instance t ∧
      ∀ j', j = j' + 1 → ∃ l b v ts, op.bodyOp? = some (l, b) ∧
        SrcW (c.widening A L) A ⟨Φ, l⟩ v ∧ v.asList? = some ts ∧ ts[j']? = some t⟩

/-- **The sources of the induction**: a source of the world, or, in the accepting world of the
setup, a source of its widening world at a list place in a frame whose instance path has no
position `0` and that satisfies the check of the widening world (`madeXW`). -/
def SrcI (w : World) (A : Annotations) (c : Ctx) (L : Limits) (κ : Place) (v : Value) : Prop :=
  SrcW w A κ v ∨ (Segment.position 0 ∉ κ.frame.instance.path ∧ w = c.accepting A L ∧
    SrcW (c.widening A L) A κ v ∧ FrameHold.HoldF (madeXW A c L) κ.frame)

theorem srcC_of_srcI {c : Ctx} {κ : Place} {v : Value} (h : SrcI w A c L κ v) : SrcC w A c L κ v := by
  rcases h with h | ⟨-, hw, h, -⟩
  · exact .inl h
  · exact .inr ⟨hw, h⟩

/-- **The check of the made instances**: an instance is made and in the regions without their roots;
a binder holds only keys below each root on the path of its frame, and at a position `j + 1` it is
the element `j` of a source value of the list place of its operator. -/
def madeXC (w : World) (A : Annotations) (c : Ctx) (L : Limits) : FrameHold.Check :=
  ⟨fun i => MadeX w A (SrcI w A c L) i ∧ (RegionL w).inst i,
    fun Φ op t j => (RegionL w).bind Φ.instance t ∧
      ∀ j', j = j' + 1 → ∃ l b v ts, op.bodyOp? = some (l, b) ∧ SrcI w A c L ⟨Φ, l⟩ v ∧
        v.asList? = some ts ∧ ts[j']? = some t⟩

/-! ## From a `FrameHold` check to a check of `FramesSited` -/

section ToR

variable {C : FrameHold.Check} {C' : FramesSitedProof.Check}

mutual

theorem toRV (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ.instance t) {v : Value}
    (h : FrameHold.HoldV C v) : FramesSitedProof.HoldV C' v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .text s => .text s
  | .range ha hb' => .range (toRV hi hb ha) (toRV hi hb hb')
  | .list ht => .list fun t h' => toRT hi hb (ht t h')
  | .inst hI => .inst (toRI hi hb hI)
  | .keyed hr hv =>
    .keyed (fun r h' => toRI hi hb (hr r h')) (fun r h' p hp => toRV hi hb (hv r h' p hp))
termination_by structural h

theorem toRT (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ.instance t) {t : Thunk}
    (h : FrameHold.HoldT C t) : FramesSitedProof.HoldT C' t :=
  match h with
  | .ready hv => .ready (toRV hi hb hv)
  | .pending hF => .pending (toRF hi hb hF)
termination_by structural h

theorem toRI (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ.instance t) {i : Instance}
    (h : FrameHold.HoldI C i) : FramesSitedProof.HoldI C' i :=
  match h with
  | .mk hc ha => .mk (hi _ hc) fun a h' => toRT hi hb (ha a h')
termination_by structural h

theorem toRF (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ.instance t) {Φ : Frame}
    (h : FrameHold.HoldF C Φ) : FramesSitedProof.HoldF C' Φ :=
  match h with
  | .mk hI hbs hcs =>
    .mk (toRI hi hb hI) (fun b h' => toRT hi hb (hbs b h')) fun b hbm => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hbm
      exact hb _ _ _ _ (hcs k b hk)
termination_by structural h

end

end ToR

variable {c : Ctx}

/-- A frame that satisfies `madeXC` is in the regions without their roots. -/
theorem regionF {Φ : Frame} (h : HoldF (madeXC w A c L) Φ) : FramesSitedProof.HoldF (RegionL w) Φ :=
  toRF (C := madeXC w A c L) (C' := RegionL w) (fun _ h => h.2) (fun _ _ _ _ h => h.1) h

theorem regionI {i : Instance} (h : HoldI (madeXC w A c L) i) : FramesSitedProof.HoldI (RegionL w) i :=
  toRI (C := madeXC w A c L) (C' := RegionL w) (fun _ h => h.2) (fun _ _ _ _ h => h.1) h

/-- The binders of a frame that satisfies `madeXC` are the elements at their positions of sources. -/
theorem idxS_of {Φ : Frame} (h : HoldF (madeXC w A c L) Φ) : IdxS (SrcI w A c L) Φ :=
  fun k _ j _ hk => (h.binds k _ hk).2 j rfl

theorem madeX_of {Φ : Frame} (h : HoldF (madeXC w A c L) Φ) : MadeX w A (SrcI w A c L) Φ.instance :=
  h.instance'.holds.1

/-! ## The regions of what an application and a row make -/

/-- The instance an application at a good place in a frame of the regions makes is in the regions
(`worldCheck_regionL`'s `app`, which uses no outcome of the place). -/
theorem regionL_app (E : Env w A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) (hF : FramesSitedProof.HoldF (RegionL w) Φ) :
    (RegionL w).inst (.mk f (Φ.instance.path ++ [.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ))) := by
  have hI := regionL_inst hF.instance'
  refine ⟨ms_apply E.hyp.setup hg hI.1, fun k hk => ?_⟩
  change RootAt (Φ.instance.path ++ [Segment.application n] ++ Φ.positions.map Segment.position) k at hk
  obtain ⟨hle, hk'⟩ := rootAt_app hk
  have hO := regionL_frame hF hk'
  change oI (Ren.Below ((Φ.instance.path ++ [Segment.application n] ++
    Φ.positions.map Segment.position).take k) ((Φ.instance.path ++ [Segment.application n] ++
    Φ.positions.map Segment.position).take k)) (.mk f (Φ.instance.path ++ [Segment.application n] ++
    Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
  rw [List.append_assoc, List.take_append_of_le_length hle]
  refine (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans
    (List.prefix_append _ _)), fun a ha => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  exact (oT_pending _ _ _).2 hO

/-- A row of a member of an instance of the regions is in the regions (`worldCheck_regionL`'s
`row`, which uses no request value). -/
theorem regionL_row {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {dd : Nat}
    (hF : FramesSitedProof.HoldF (RegionL w) Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) (j : Nat) :
    (RegionL w).inst (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) []) := by
  have hI := regionL_inst hF.instance'
  refine ⟨ms_row hI.1 hD hm hT (j + 1), fun k hk => ?_⟩
  have hle : k ≤ Φ.instance.path.length := by
    rcases rootAt_row hk with h | ⟨h, -⟩
    · exact h.1
    · omega
  change oI (Ren.Below ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k)
    ((Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]).take k))
    (.mk dd (Φ.instance.path ++ [Segment.label l, Segment.position (j + 1)]) [])
  rw [List.take_append_of_le_length hle]
  exact (oI_mk _ _ _ _).2 ⟨Or.inl ((List.take_prefix _ _).trans (List.prefix_append _ _)),
    by simp⟩

/-! ## The world keeps the check -/

/-- A thunk pending at the position `0` in a frame that satisfies `madeXC` satisfies its `bind`
(the field `pend` of `worldCheckX`, which uses neither the operator nor a `present` source). -/
theorem madeXC_pend (E : Env w A L) {Φ : Frame} {op l : Expr} (hF : HoldF (madeXC w A c L) Φ) :
    (madeXC w A c L).bind Φ op (.pending l Φ) 0 :=
  ⟨(worldCheck_regionL E).pend (regionF hF), fun j' hj' => by omega⟩

/-- **The world keeps `madeXC`.** -/
theorem worldCheckX (E : Env w A L) : WorldCheck w A (madeXC w A c L) where
  root := ⟨.root, (worldCheck_regionL E).root⟩
  app {Φ f n args} hg hF hm :=
    ⟨MadeX.app hg (idxS_of hF) (regionF hF) (madeX_of hF), (worldCheck_regionL E).app hg (regionF hF) hm⟩
  row {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj :=
    ⟨MadeX.row (madeX_of hF) (regionF hF).instance' hD hm hT,
      (worldCheck_regionL E).row hg (regionF hF) hD hm hT hb hr j hj⟩
  sup {Φ l D m dd} hF hb hD hm hT hs hN := by
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    refine ⟨?_, (worldCheck_regionL E).sup (regionF hF) hb hD hm hT hs hN⟩
    rw [hkey]
    exact MadeX.row (madeX_of hF) (regionF hF).instance' hD hm hT
  list {π v ts j t} hg hF hnc hm hv ht op b hbo :=
    ⟨(worldCheck_regionL E).list hg (regionF hF) hm hv (List.mem_of_getElem? ht), fun j' hj' => by
      have : j = j' := Nat.succ.inj hj'
      subst this
      exact ⟨π.expr, b, v, ts, hbo, .inl ⟨hg, hnc, hm⟩, hv, ht⟩⟩
  pend {Φ op l b} _ _ hF := madeXC_pend E hF

/-! ## The swap of a root keeps the check -/

section Swap

variable {R R' : Key} {dd : Nat}

theorem srcW_swap (E : Env w A L) (hO : OneClass w R R' dd) {Ψ : Frame} {l : Expr} {v : Value}
    (h : SrcW w A ⟨Ψ, l⟩ v) (ho : oF (Ren.Below R R) Ψ) :
    SrcW w A ⟨rF (swapK R R') Ψ, l⟩ (rV (swapK R R') v) := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Ren.Below R R' k → Key.rows (swapK R R' k) = Key.rows k :=
    fun k hk => rows_swap hO hk
  have ho' : oF (Ren.Below R R') Ψ := oF_mono (fun k hk => hk.elim Or.inl Or.inl) ho
  have hp : oP (Ren.Below R R') (⟨Ψ, l⟩ : Place) := ho'
  obtain ⟨hg, hnc, hm⟩ := h
  exact ⟨(goodP_iff hW.laws hrw hp).mpr hg, noChange_ren hW ho' hnc, (mayOut_ren hW hm hp).2⟩

/-- A frame below a root has the position `0` in its instance path. -/
theorem zero_of_below (hR : IsRoot w R dd) {Ψ : Frame} (ho : oF (Ren.Below R R) Ψ) :
    Segment.position 0 ∈ Ψ.instance.path := by
  have hp : R <+: Ψ.instance.path := (oI_path _ (oF_instance _ ho)).elim id id
  obtain ⟨q, l, rfl⟩ := hR.shape
  exact hp.subset (by simp)

theorem srcI_swap (E : Env w A L) (hR : IsRoot w R dd) (hO : OneClass w R R' dd) {Ψ : Frame}
    {l : Expr} {v : Value} (h : SrcI w A c L ⟨Ψ, l⟩ v) (ho : oF (Ren.Below R R) Ψ) :
    SrcI w A c L ⟨rF (swapK R R') Ψ, l⟩ (rV (swapK R R') v) := by
  rcases h with h | ⟨hpath, -⟩
  · exact .inl (srcW_swap E hO h ho)
  · exact absurd (zero_of_below hR ho) hpath

theorem idxS_swap (E : Env w A L) (hR : IsRoot w R dd) (hO : OneClass w R R' dd) {Φ : Frame}
    (h : IdxS (SrcI w A c L) Φ) (ho : oF (Ren.Below R R) Φ) :
    IdxS (SrcI w A c L) (rF (swapK R R') Φ) := by
  obtain ⟨i, bs, o⟩ := Φ
  have ho' := (oF_iff _ (.mk i bs o)).1 ho
  have e : rF (swapK R R') (.mk i bs o) =
      .mk (rI (swapK R R') i) (bs.map fun b => ((rT (swapK R R') b.1.1, b.1.2), b.2)) o := by
    simp [rF, rBs_eq]
  rw [e]
  intro k t j op hk
  simp only [Frame.bound, List.getElem?_map] at hk
  obtain ⟨b0, hk0, hb0⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨⟨t0, j0⟩, op0⟩ := b0
  simp only [Prod.mk.injEq] at hb0
  obtain ⟨⟨ht0, hj0⟩, hop0⟩ := hb0
  rw [hj0, hop0] at hk0
  rw [← ht0]
  obtain ⟨l, b, v, ts, hb, hv, hts, ht⟩ := h k t0 j op hk0
  have hout : oF (Ren.Below R R) (outside i bs o k) := by
    rw [oF_iff]
    exact ⟨ho'.1, fun b' hb' => ho'.2 b' (List.mem_of_mem_drop hb')⟩
  have hs := srcI_swap E hR hO hv hout
  rw [FrameHold.rF_outside] at hs
  refine ⟨l, b, rV (swapK R R') v, ts.map (rT (swapK R R')), hb, hs, asList_some hts, ?_⟩
  simp [ht]

theorem row_swap_path {p : Key} (hp : R <+: p) (x : Key) :
    swapK R R' (p ++ x) = swapK R R' p ++ x := by
  rw [swap_one hp, swap_one (hp.trans (List.prefix_append _ _)), List.append_assoc,
    List.drop_append_of_le_length hp.length_le]

/-- **The swap of a root for its representative keeps a made instance below the root made.** -/
theorem madeX_swap (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) (hR : IsRoot w R dd)
    (hne : ch R ≠ R) {i : Instance} (h : MadeX w A (SrcI w A c L) i) :
    oI (Ren.Below R R) i → MadeX w A (SrcI w A c L) (rI (swapK R (ch R)) i) := by
  have hO := hch.rep R dd hR
  induction h with
  | root =>
    intro ho
    have hp : R <+: [] := (oI_path _ ho).elim id id
    obtain ⟨q, l, hq⟩ := hR.shape
    rw [List.prefix_nil] at hp
    rw [hp] at hq
    simp at hq
  | @row i l D m dd' k hi hRg hD hm hT ih =>
    intro ho
    have hp : R <+: i.path ++ [.label l, .position k] := (oI_path _ ho).elim id id
    have hrI : ∀ p : Key, rI (swapK R (ch R)) (.mk dd' p []) = .mk dd' (swapK R (ch R) p) [] := by
      intro p
      simp [rI, rArgs_eq]
    rw [hrI]
    rw [show i.path ++ [Segment.label l, Segment.position k] =
      (i.path ++ [.label l]) ++ [.position k] by simp] at hp ⊢
    rcases List.prefix_concat_iff.mp hp with hfull | hp'
    · -- the row is the root
      rw [← hfull, show swapK R (ch R) R = ch R by simpa using swap_below (R1 := R) (R2 := ch R) []]
      have hms : MS w.ctx.evidence dd' R := by
        have := madeX_ms E (.row (k := k) hi hRg hD hm hT)
        rw [show i.path ++ [Segment.label l, Segment.position k] =
          (i.path ++ [.label l]) ++ [.position k] by simp, ← hfull] at this
        exact this
      rw [← row_root_def E hR hms]
      exact MadeX.rootRow hO.root2
    · rcases List.prefix_concat_iff.mp hp' with hmid | hpi
      · exfalso
        have := hR.last
        rw [hmid] at this
        simp at this
      · obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpi
        have hoi : oI (Ren.Below R R) i := by
          have := (regionL_inst hRg).2 _ hn
          rwa [ht] at this
        have e2 : swapK R (ch R) (i.path ++ [.label l] ++ [.position k]) =
            (rI (swapK R (ch R)) i).path ++ [.label l, .position k] := by
          rw [List.append_assoc, row_swap_path hpi, rI_path]
          rfl
        rw [e2]
        refine MadeX.row (ih hoi) ?_ (by rw [rI_definition]; exact hD) hm hT
        exact Demand.hold_rI (fun _ hi' hoi' => instL_swap E hO hi' hoi')
          (fun _ _ hb hoi' hot => bind_swap hO hb hoi' hot) hRg hoi
  | @rootRow R0 dd0 hR0 =>
    intro ho
    have hp : R <+: R0 := (oI_path _ ho).elim id id
    obtain ⟨y, rfl⟩ := hp
    have e : rI (swapK R (ch R)) (.mk dd0 (R ++ y) []) = .mk dd0 (ch R ++ y) [] := by
      simp [rI, rArgs_eq, swap_below]
    rw [e]
    exact MadeX.rootRow (isRoot_shift E hO hR0)
  | @app Φ f n args hg hI hRg _ ih =>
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
    have hoΦ : oF (Ren.Below R R) Φ := by
      have := regionL_frame hRg hn
      rwa [ht] at this
    have hgood : GoodP w A (next ch R ⟨Φ, .apply f n args⟩) ↔ GoodP w A ⟨Φ, .apply f n args⟩ :=
      (next_props E hch (π := ⟨Φ, .apply f n args⟩) hpre (fun _ => ⟨dd, hR⟩) (fun _ => hoΦ)).1
    rw [next_swap hne] at hgood
    have hsw : rI (swapK R (ch R)) (appInstW Φ f n args) =
        appInstW (rF (swapK R (ch R)) Φ) f n args := by
      rw [hq] at hpre ⊢
      exact swap_appInstW hpre
    rw [hsw]
    refine MadeX.app (hgood.mpr hg) (idxS_swap E hR hO hI hoΦ) (regionL_swap E hO hRg hoΦ) ?_
    rw [rF_instance]
    exact ih (oF_instance _ hoΦ)

/-- **The swap of a root for its representative keeps `madeXC`** at a frame below the root. -/
theorem madeXC_swap (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) (hR : IsRoot w R dd)
    (hne : ch R ≠ R) {Φ : Frame} (hF : HoldF (madeXC w A c L) Φ) (ho : oF (Ren.Below R R) Φ) :
    HoldF (madeXC w A c L) (rF (swapK R (ch R)) Φ) := by
  have hO := hch.rep R dd hR
  refine FrameHold.hold_rF (C := madeXC w A c L) (C' := madeXC w A c L) (K := Ren.Below R R)
    (fun _ hi hoi =>
    ⟨madeX_swap E hch hR hne hi.1 hoi, instL_swap E hO hi.2 hoi⟩) (fun Ψ op t j hc hΨ ht => ?_) hF ho
  refine ⟨?_, fun j' hj' => ?_⟩
  · rw [rF_instance]
    exact bind_swap hO hc.1 (oF_instance _ hΨ) ht
  · obtain ⟨l, b, v, ts, hb, hs, hv, htj⟩ := hc.2 j' hj'
    exact ⟨l, b, rV (swapK R (ch R)) v, ts.map (rT (swapK R (ch R))), hb, srcI_swap E hR hO hs hΨ,
      asList_some hv, by simp [htj]⟩

end Swap

/-- Meeting a root keeps `madeXC`. -/
theorem next_madeX (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Ren.Below R R) π)
    (hF : HoldF (madeXC w A c L) π.frame) : HoldF (madeXC w A c L) (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact madeXC_swap E hch hR he hF (hb he)

/-- **Canonicalizing keeps `madeXC`.** -/
theorem canon_madeX (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) {s : Nat}
    {π π' : Place} (h : Canon w ch s π π') (hF : HoldF (madeXC w A c L) π.frame) :
    HoldF (madeXC w A c L) π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_madeX E hch hr hb hF)

/-! ## The entries of `total` -/

theorem zero_of_rootAt {k : Key} {n : Nat} (h : RootAt k n) : Segment.position 0 ∈ k := by
  obtain ⟨-, -, -, h2⟩ := h
  exact List.mem_of_getElem? h2

/-- The sources of the widening world are its own sources (`SrcW`). -/
theorem srcW_of_srcI_wid {κ : Place} {v : Value} (h : SrcI (c.widening A L) A c L κ v) :
    SrcW (c.widening A L) A κ v := by
  rcases h with h | ⟨-, -, h, -⟩ <;> exact h

/-- **`madeXC` of the widening world is its check with its own sources** (`madeXW`). -/
theorem madeXW_of_wid {Φ : Frame} (h : HoldF (madeXC (c.widening A L) A c L) Φ) :
    HoldF (madeXW A c L) Φ := by
  refine HoldF.mono (C := madeXC (c.widening A L) A c L) (C' := madeXW A c L) (fun i hi => ⟨hi.1.mono fun _ _ h => srcW_of_srcI_wid h, hi.2⟩)
    (fun Ψ op t j hb => ⟨hb.1, fun j' hj' => ?_⟩) h
  obtain ⟨l, b, v, ts, hbo, hs, hv, ht⟩ := hb.2 j' hj'
  exact ⟨l, b, v, ts, hbo, srcW_of_srcI_wid hs, hv, ht⟩

theorem madeXC_wid_of_W {Φ : Frame} (h : HoldF (madeXW A c L) Φ) :
    HoldF (madeXC (c.widening A L) A c L) Φ := by
  refine HoldF.mono (C := madeXW A c L) (C' := madeXC (c.widening A L) A c L) (fun i hi => ⟨hi.1.mono fun _ _ h => .inl h, hi.2⟩)
    (fun Ψ op t j hb => ⟨hb.1, fun j' hj' => ?_⟩) h
  obtain ⟨l, b, v, ts, hbo, hs, hv, ht⟩ := hb.2 j' hj'
  exact ⟨l, b, v, ts, hbo, .inl hs, hv, ht⟩

/-- The frame of every entry of the answer of `total` satisfies `madeXC`, given the sources of the
binders of the entry frames. -/
theorem entry_holdG {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hw : w = c.widening A L ∨ w = c.accepting A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hsrc : ∀ (Φ : Frame) (op l : Expr) (v : Value), HasEntry es ⟨Φ, op⟩ →
      Segment.position 0 ∉ Φ.instance.path → SrcW (c.widening A L) A ⟨Φ, l⟩ v →
        SrcI w A c L ⟨Φ, l⟩ v)
    (he : e ∈ es) : HoldF (madeXC w A c L) e.place.frame := by
  have E : Env w A L := by rcases hw with rfl | rfl; exacts [env_widening hS, env_accepting hS]
  have hA := hT.1
  have hall := hT.placedIn
  have hprog : w.ctx.prog = c.prog := by rcases hw with rfl | rfl <;> rfl
  have hgood : ∀ a ∈ es, GoodP w A a.place := by
    rcases hw with rfl | rfl
    · exact QueryDepthW.Rank.answer_good_widening hS (chOf c A L) hT
    · exact QueryDepthW.Rank.answer_good_accepting hS (chOfA c A L) hT
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → ts[j]? = some t →
      (madeXC w A c L).bind Φ op t (j + 1) := by
    intro Φ op l b v ts t j a hE hb ham hap hao hv ht
    obtain ⟨e', he', hep⟩ := hE
    have hpath : Segment.position 0 ∉ Φ.instance.path := by
      have := entry_path hS hA hall he'
      rw [hep] at this
      exact this
    refine ⟨fun n hn => absurd (zero_of_rootAt hn) hpath, fun j' hj' => ?_⟩
    have : j = j' := Nat.succ.inj hj'
    subst this
    obtain ⟨k, hka⟩ := List.mem_iff_getElem?.mp ham
    have hmo : MayOut (c.widening A L) ⟨Φ, l⟩ (.val v) := by
      have := ReachHold.entries_mayOut_widening hS hT k a hka
      rw [hap, hao] at this
      exact this
    have hgw : GoodP (c.widening A L) A ⟨Φ, l⟩ := by
      have := QueryDepthW.Rank.answer_good_widening hS (chOf c A L) hT a ham
      rw [hap] at this
      exact this
    have hnc : ¬ (c.widening A L).Changes ⟨Φ, l⟩ := by
      intro hch
      have hmb := QueryDepthW.Fix.fix_changes (QueryDepthW.Fix.fix_exists hS) hch
      have := not_mayBePresent_total hS hT ham (by rw [hao]; exact val_not_present v)
      rw [hap] at this
      exact this hmb
    have hsw : SrcW (c.widening A L) A ⟨Φ, l⟩ v := ⟨hgw, hnc, hmo⟩
    exact ⟨l, b, v, ts, hb, hsrc Φ op l v ⟨e', he', hep⟩ hpath hsw, hv, ht⟩
  have hroot : (madeXC w A c L).inst (.mk c.prog.root [] []) := by
    rw [← hprog]
    exact ⟨.root, (worldCheck_regionL E).root⟩
  refine (ReachHold.placedIn_holdF (C := madeXC w A c L) (HoldI.mk hroot (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    have hgx := hgood x hmem
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := madeXC w A c L) hroot (fun f n args hex => ?_)
      (fun l fb D m dd n hex hD hm hT _ _ j _ => ?_) (fun l b v ts hb hl hv j t ht => ?_) hM hF hs
    · simp only at hex
      subst hex
      exact ⟨MadeX.app hgx (idxS_of hF) (regionF hF) (madeX_of hF), regionL_app E hgx (regionF hF)⟩
    · rw [← hprog] at hD
      exact ⟨MadeX.row (madeX_of hF) (regionF hF).instance' hD hm hT, regionL_row (regionF hF) hD hm hT j⟩
    · obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
      exact hbind Φ ex l b v ts t j a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := QueryDepthW.Rank.RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hE hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **The frame of every entry of the answer of `total` satisfies `madeXC`**, in the widening world
and in the accepting world of the setup. -/
theorem entry_holdX {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hw : w = c.widening A L ∨ w = c.accepting A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (madeXC w A c L) e.place.frame := by
  rcases hw with rfl | rfl
  · exact entry_holdG hS (.inl rfl) hT (fun _ _ _ _ _ _ hsw => .inl hsw) he
  · refine entry_holdG hS (.inr rfl) hT (fun Φ op l v hE hpath hsw => ?_) he
    obtain ⟨e', he', hep⟩ := hE
    have h := madeXW_of_wid (entry_holdG (w := c.widening A L) hS (.inl rfl) hT
      (fun _ _ _ _ _ _ hsw => .inl hsw) he')
    rw [hep] at h
    exact .inr ⟨hpath, rfl, hsw, h⟩

/-! ## Every reached place -/

/-- **A read after outcomes of the world at a reached place in a frame that satisfies `madeXC` is in
such a frame.** -/
theorem readsAfter_holdX (E : Env w A L) {π σ : Place} (hπ : OutcomeReach.Reached w A π)
    (hF : HoldF (madeXC w A c L) π.frame) (hr : OutcomeReach.ReadsAfter w π σ) :
    HoldF (madeXC w A c L) σ.frame := by
  obtain ⟨hel, hch, M, rs, o, k, hs, hk, hpre⟩ := hr
  have hgood : ∀ r ∈ rs.take k, GoodP w A r := fun r hr => by
    obtain ⟨i, hi, hri⟩ := take_index hr
    exact OutcomeReach.reached_good
      (OutcomeReach.reached_reads hπ (readsAfter_before hel hch hs hpre hi hri))
  have hmay : ∀ r ∈ rs.take k, ∀ o', M r = some o' → MayOut w r o' := fun r hr o' hM => by
    obtain ⟨i, hi, hri⟩ := take_index hr
    exact hpre i hi r o' hri hM
  refine ReachHold.readVia_holdF (worldCheckX E).root (fun l b v ts hb hp hl hv j t ht => ?_)
    (fun r hr hFr o' hM => hold_mayOut (worldCheckX E) E.ranked (hmay r hr o' hM) (hgood r hr) hFr) hF
    (StepPrefix.step_readVia hs hk)
  have hm := hmay _ hp _ hl
  refine ⟨(worldCheck_regionL E).list (π := ⟨π.frame, l⟩) (hgood _ hp) (regionF hF) hm hv
    (List.mem_of_getElem? ht),
    fun j' hj' => ?_⟩
  have : j = j' := Nat.succ.inj hj'
  subst this
  exact ⟨l, b, v, ts, hb, .inl ⟨hgood _ hp, hch l b hb, hm⟩, hv, ht⟩

theorem mustNeeds_holdX (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (madeXC w A c L) π.frame) (h : MustNeeds w π σ) : HoldF (madeXC w A c L) σ.frame :=
  ReachHold.mustNeeds_holdF E (worldCheckX E) hg hF h

/-- **Every frame of a place that the query reaches satisfies `madeXC`**, with the setup of the
place. -/
theorem reachedHoldX {π : Place} (h : OutcomeReach.Reached w A π) :
    ∃ (c : Ctx) (L' : Limits), Setup c A L' ∧ (w = c.widening A L' ∨ w = c.accepting A L') ∧
      HoldF (madeXC w A c L') π.frame := by
  obtain ⟨c, L', es, e, hS, hw, hT, he, hr⟩ := h
  refine ⟨c, L', hS, hw, ?_⟩
  have hreach : ∀ ρ, OutcomeReach.Reaching w e.place ρ → OutcomeReach.Reached w A ρ :=
    fun ρ hρ => ⟨c, L', es, e, hS, hw, hT, he, hρ⟩
  have E : Env w A L' := by
    rcases hw with rfl | rfl
    · exact env_widening hS
    · exact env_accepting hS
  induction hr with
  | entry => exact entry_holdX hS hw hT he
  | demand h hd ih =>
    exact ReachHold.demands_holdF E (worldCheckX E) (OutcomeReach.reached_good (hreach _ h)) ih hd
  | reads h hr ih => exact readsAfter_holdX E (hreach _ h) ih hr
  | canon hch _ hc ih => exact canon_madeX E hch hc ih
  | walk hch _ hm hw' _ =>
    exact ReachHold.walk_holdF E (worldCheckX E) (toRoot_keys (meets_props E hch hm).1) hw'
  | must h hn ih => exact mustNeeds_holdX E (OutcomeReach.reached_good (hreach _ h)) ih hn

end MadeXProof

end OutcomeChain

namespace OutcomeReach

open OutcomeChain OutcomeChain.MadeXProof FrameHold Demand

variable {w : World} {A : Annotations}

/-- **The frames of every chain in what the rule of a reached place takes from its frame or makes
satisfy `madeXC`** of a setup of the world (run 28; `chainMadeX` takes their instances). -/
theorem chainHoldX (π : Place) (M : Memo) (rs : List Place) (o : Outcome) (hπ : Reached w A π)
    (hel : ¬ π.IsElement) (hch : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hs : Step w.ctx M π rs o) (hv : QueryDepthW.Family.Valid w M rs) :
    ∃ (c : Ctx) (L : Limits), Setup c A L ∧ (w = c.widening A L ∨ w = c.accepting A L) ∧
      ChainsHold (fun cs => ∀ ρ ∈ cs, HoldF (madeXC w A c L) ρ.frame) M π := by
  obtain ⟨c, L', hS, hw, hF⟩ := reachedHoldX hπ
  refine ⟨c, L', hS, hw, ?_⟩
  have E : Env w A L' := by rcases hw with rfl | rfl; exacts [env_widening hS, env_accepting hS]
  have H := worldCheckX (c := c) E
  have hg := reached_good hπ
  obtain ⟨L, HT⟩ := RankPrefix.reached_hyp hπ
  have hrd := (QueryDepthW.Rank.stepR HT hs hg (RankPrefix.rkMemo_of HT hv)).1
  have hP : ∀ t cs, ChainT t cs → HoldT (madeXC w A c L') t →
      ∀ ρ ∈ cs, HoldF (madeXC w A c L') ρ.frame :=
    fun t cs hc ht ρ hρ => chainT_hold hc ht ρ hρ
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc ρ hρ => chainI_hold hc hF.instance' ρ hρ
  | binder k => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.binder hv)
  | given l fb => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.instance'.argument hv)
  | apply f n args => exact fun a _ cs hc => hP _ cs hc (HoldT.pending hF)
  | list es ty => exact fun x _ cs hc => hP _ cs hc (HoldT.pending hF)
  | map l b =>
    intro v ts hm hvl j t ht cs hc
    have hl : (⟨Φ, l⟩ : Place) ∈ rs := by cases hs <;> simp
    have hgl := (hrd ⟨Φ, l⟩ hl).1
    have hmo := hv _ hl _ hm
    have hnc : ¬ w.Changes ⟨Φ, l⟩ := hch l b rfl
    have hT : HoldT (madeXC w A c L') t :=
      (hold_mayOut H E.ranked hmo hgl hF).asList_inv hvl t (List.mem_of_getElem? ht)
    exact hP _ cs hc (HoldT.pending (HoldF.extend hF hT (H.list hgl hF hnc hmo hvl ht _ b rfl)))
  | _ => trivial

/-- **`ChainMadeX` holds** (run 22, no premise): the instances of every chain in what the rule of a
reached place takes from its frame or makes are made by the world, with the sources of its setup. -/
theorem chainMadeX : ChainMadeX w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨c, L', hS, hw, hH⟩ := chainHoldX π M rs o hπ hel hch hs hv
  exact ⟨c, L', hS, hw, hH.imp fun cs h ρ hρ =>
    (madeX_of (h ρ hρ)).mono fun _ _ h => srcC_of_srcI h⟩

/-- **`WorldDepth` from the cross pinning and (F2)** (`ChainMadeX` holds, run 22). -/
theorem worldDepth_of_pin (hX : PinCross A) (h2 : ChainF2 w A) : WorldDepth w A :=
  worldDepth_of_madeX chainMadeX hX h2

end OutcomeReach

end Lemma.Ir
