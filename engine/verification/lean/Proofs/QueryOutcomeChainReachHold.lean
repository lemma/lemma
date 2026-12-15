module

public import Proofs.QueryOutcomeChainReachHoldSwap
public import Proofs.QueryOutcomeChainReach
public import Proofs.QueryOutcomeProgressGood
public import Proofs.QueryPinned
public import Proofs.QueryOwner
public import Proofs.QueryRankWorldAnswer
public import Proofs.QueryDemandMust

/-! Part OE of goal 5, run 18: **`ReachedHoldW` holds** (`reachedHoldW`, no premise): every frame of
a place that the query reaches satisfies the provenance check widened by the elements of the widening
world (`provCheckW`), in the widening world and in the accepting world of every setup.

The induction is that of `reached_made` (`Reaching`), with a check that the world keeps
(`provCheckI`): `provCheckW` where an element of the widening world is at a list place in a frame
whose instance path has no position `0`, as the frames of the entries of `total` (`entry_path`).

- The entries (`entry_holdI`): every frame of an entry of `total` satisfies the check, by the
  induction of `PlacedIn` over the answer (`placedIn_holdF`, `FrameHold.step_hold`). A binder of such
  a frame at a position other than `0` is an element of a list of the answer at a place of the answer:
  a good place of both worlds (`answer_good_widening`, `answer_good_accepting`), whose value is an
  outcome of the widening world (`entries_mayOut_widening`: an entry is a step of its rule there, or a
  list operator whose list may change, whose outcome is then a violation, `not_mayBePresent_total`).
  In the widening world it is an element of that world; in the accepting world one of its widening
  world, in a frame with no position `0`.
- What a reached place demands, a walk, what `must` needs (`demands_holdF`, `walk_holdF`,
  `mustNeeds_holdF`): `FrameHold.hold_mayRead`, `FrameHold.hold_aInst`.
- A read after outcomes of the world (`readsAfter_holdI`): the prefix form of `FrameHold.step_hold`
  (`readVia_holdF`); a list read before it has an outcome of the world, at a reached place, so good.
- A canonical place (`canon_provI`): the swap of a root keeps an element of the world (as
  `prov_swap`); a frame that holds only keys below a root has a position `0` in the path of every
  instance in it, so no binder in it is an element of the widening world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace ReachHold

open FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The check -/

/-- **The check of the induction**: `provCheckW`, where an element of the widening world is at a list
place in a frame whose instance path has no position `0`. -/
def provCheckI (w : World) (A : Annotations) : Check :=
  ⟨fun _ => True, fun Φ op t j => j ≠ 0 →
    ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w A ⟨Φ, l⟩ ∧
      (ElemFrom w ⟨Φ, l⟩ t ∨ (Segment.position 0 ∉ Φ.instance.path ∧
        ∃ (c' : Ctx) (L' : Limits), Setup c' A L' ∧ w = c'.accepting A L' ∧
          GoodP (c'.widening A L') A ⟨Φ, l⟩ ∧ ElemFrom (c'.widening A L') ⟨Φ, l⟩ t))⟩

/-- **The world keeps `provCheckI`.** -/
theorem worldCheckI : WorldCheck w A (provCheckI w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := fun hg _ _ hm hv ht _ b hb _ =>
    ⟨_, b, hb, hg, .inl (ElemFrom.list hm hv (List.mem_of_getElem? ht))⟩
  pend := fun _ _ _ hj => absurd rfl hj

/-! ## A stronger check -/

section Mono

variable {C C' : Check}

mutual

theorem monoV (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {v : Value} (h : HoldV C v) :
    HoldV C' v :=
  match h with
  | .bool b => HoldV.bool b
  | .num q => HoldV.num q
  | .amt q m => HoldV.amt q m
  | .text s => HoldV.text s
  | .range ha hb' => HoldV.range (monoV hi hb ha) (monoV hi hb hb')
  | .list ht => HoldV.list fun t h' => monoT hi hb (ht t h')
  | .inst hI => HoldV.inst (monoI hi hb hI)
  | .keyed hr hv =>
    HoldV.keyed (fun r h' => monoI hi hb (hr r h')) (fun r h' p hp => monoV hi hb (hv r h' p hp))
termination_by structural h

theorem monoT (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {t : Thunk} (h : HoldT C t) :
    HoldT C' t :=
  match h with
  | .ready hv => HoldT.ready (monoV hi hb hv)
  | .pending hF => HoldT.pending (monoF hi hb hF)
termination_by structural h

theorem monoI (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {i : Instance} (h : HoldI C i) :
    HoldI C' i :=
  match h with
  | .mk hc ha => HoldI.mk (hi _ hc) fun a h' => monoT hi hb (ha a h')
termination_by structural h

theorem monoF (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {Φ : Frame} (h : HoldF C Φ) :
    HoldF C' Φ :=
  match h with
  | .mk hI hbs hcs =>
    HoldF.mk (monoI hi hb hI) (fun b h' => monoT hi hb (hbs b h')) fun k b hk => hb _ _ _ _ (hcs k b hk)
termination_by structural h

end

end Mono

/-- A frame that satisfies `provCheckI` satisfies `provCheckW`. -/
theorem holdW_of_holdI {Φ : Frame} (h : HoldF (provCheckI w A) Φ) : HoldF (provCheckW w A) Φ :=
  monoF (fun _ _ => trivial) (fun _ _ _ _ hc hj => by
    obtain ⟨l, b, hb, hg, he⟩ := hc hj
    rcases he with he | ⟨-, c', L', hS, hw, hg', he'⟩
    · exact ⟨l, b, hb, hg, .inl he⟩
    · exact ⟨l, b, hb, hg, .inr ⟨c', L', hS, hw, hg', he'⟩⟩) h

/-! ## The entries of `total` -/

/-- **Every entry of the answer of `total` is an outcome of its place in the widening world**: a step
of its rule, or, at a list operator whose list may change there, a violation (its list has a
`present` source: a list of the answer with none would have only that outcome, `pinned_total`). -/
theorem entries_mayOut_widening {c : Ctx} {es : List Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → MayOut (c.widening A L) e.place e.outcome := by
  have hA := hT.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    have hstep := hA.2 i e he
    have hnel := entry_not_element hS hA hT.placedIn hmem
    have hd := answer_depth hS hT e hmem
    obtain ⟨⟨Φ, x⟩, o, rds⟩ := e
    by_cases hc : ∀ l b, x.bodyOp? = some (l, b) → ¬ (c.widening A L).Changes ⟨Φ, l⟩
    · have hs : AStep (c.widening A L) (Memo.ofEntries (es.take i)) ⟨Φ, x⟩ rds o :=
        .step hstep hnel hc hd
      refine .step hs fun r _ o' hm => ?_
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have := ih k hk a hka
      rw [hap, hao] at this
      exact this
    · push Not at hc
      obtain ⟨l, b, hb, hch⟩ := hc
      have hmb : MayBePresent (c.widening A L) ⟨Φ, l⟩ :=
        QueryDepthW.Fix.fix_changes (QueryDepthW.Fix.fix_exists hS) hch
      obtain ⟨ol, -, hM, himp⟩ := hstep.bodyOp_reads hb
      obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hM
      have hol : ol.HasPresent := by
        by_contra hnl
        rw [← hao] at hnl
        have := not_mayBePresent_total hS hT (List.mem_of_getElem? hka) hnl
        rw [hap] at this
        exact this hmb
      have hop := himp hol
      refine MayOut.changing hb hch fun v hv => ?_
      rw [hv] at hop
      obtain ⟨s, hs, -⟩ := hop
      simp [Outcome.sources] at hs

/-- A memo of an answer before an entry keeps `C` when every entry does. -/
theorem soundHold_take {C : Check} {es : List Entry}
    (hstep : ∀ i e, es[i]? = some e → SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame → HoldO C e.outcome) :
    ∀ i, SoundHold C (Memo.ofEntries (es.take i)) := by
  intro i
  induction i with
  | zero =>
    intro π o h
    simp [Memo.ofEntries] at h
  | succ i ih =>
    by_cases hi : i < es.length
    · have he : es[i]? = some es[i] := by simp [hi]
      rw [List.take_add_one, he]
      intro π o hπ hF
      simp only [Option.toList_some] at hπ
      rcases Memo.ofEntries_snoc hπ with h1 | ⟨h1, h2⟩
      · exact ih π o h1 hF
      · subst h1
        subst h2
        exact hstep i es[i] he ih hF
    · have h1 : es.length ≤ i := by omega
      rw [List.take_of_length_le h1] at ih
      rw [List.take_of_length_le (by omega)]
      exact ih

/-- **Frames that satisfy a `FrameHold` check are kept by every way that `PlacedIn` reaches a
place**, when the root instance satisfies it, the rule of each entry keeps it, and `C.bind` holds of
the elements of the list of a list operator of the answer, at their positions. -/
theorem placedIn_holdF {C : Check} {c : Ctx} {es : List Entry} (hroot : HoldI C c.rootInstance)
    (hstep : ∀ i e, es[i]? = some e → SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame → HoldO C e.outcome ∧ ∀ r ∈ e.reads, HoldF C r.frame)
    (helem : ∀ (Φ : Frame) (e l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
      HasEntry es ⟨Φ, e⟩ → HoldF C Φ → e.bodyOp? = some (l, b) →
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → ts[j]? = some t →
      C.bind Φ e t (j + 1)) :
    PlacedInd c es (fun π => HoldF C π.frame) (HoldV C) := by
  have hfull : SoundHold C (Memo.ofEntries es) := by
    have := soundHold_take (fun i e he hM hF => (hstep i e he hM hF).1) es.length
    rwa [List.take_length] at this
  refine
    { root := fun π hr => ?_
      part := fun Φ e p _ hP _ => hP
      element := ?_
      read := fun i e hi hP r hr =>
        (hstep i e hi (soundHold_take (fun i e he hM hF => (hstep i e he hM hF).1) i) hP).2 r hr
      list := fun π ts t e Φ hP hv ht he => by
        subst he
        exact pending_frame ((hfull _ _ hv hP).list_inv _ ht)
      value := fun π v hP hv => hfull _ _ hv hP
      ready := fun ts t v hQ ht hr => by
        subst hr
        cases (hQ.list_inv _ ht) with
        | ready hv => exact hv
      row := fun rows j ks hQ hr => HoldV.inst (hQ.keyed_inv.1 _ hr)
      inst := fun j D m hQ _ _ => hQ.inst_inv.frame _
      size := fun j D t r hQ _ _ _ => hQ.inst_inv.sizeFrame }
  · obtain ⟨D, m, -, -, rfl⟩ := hr
    exact hroot.frame _
  intro Φ e l b v ts t j hE hP hb hl hv ht
  have hV : HoldV C v := hfull ⟨Φ, l⟩ _ hl hP
  exact hP.extend (hV.asList_inv hv t (List.mem_of_getElem? ht))
    (helem Φ e l b v ts t j hE hP hb hl hv ht)

/-- **The frame of every entry of the answer of `total` satisfies `provCheckI`**, in the widening
world and in the accepting world of the setup. -/
theorem entry_holdI {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hw : w = c.widening A L ∨ w = c.accepting A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : HoldF (provCheckI w A) e.place.frame := by
  have hA := hT.1
  have hall := hT.placedIn
  have hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), HasEntry es ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → a ∈ es →
      a.place = ⟨Φ, l⟩ → a.outcome = .val v → v.asList? = some ts → t ∈ ts →
      (provCheckI w A).bind Φ op t j := by
    intro Φ op l b v ts t j a hE hb ham hap hao hv ht _
    obtain ⟨k, hka⟩ := List.mem_iff_getElem?.mp ham
    have hmo : MayOut (c.widening A L) ⟨Φ, l⟩ (.val v) := by
      have := entries_mayOut_widening hS hT k a hka
      rw [hap, hao] at this
      exact this
    have hgw : GoodP (c.widening A L) A ⟨Φ, l⟩ := by
      have := QueryDepthW.Rank.answer_good_widening hS (chOf c A L) hT a ham
      rw [hap] at this
      exact this
    have hel : ElemFrom (c.widening A L) ⟨Φ, l⟩ t := .list hmo hv ht
    rcases hw with rfl | rfl
    · exact ⟨l, b, hb, hgw, .inl hel⟩
    · obtain ⟨e', he', hep⟩ := hE
      have hpath : Segment.position 0 ∉ Φ.instance.path := by
        have := entry_path hS hA hall he'
        rw [hep] at this
        exact this
      have hga : GoodP (c.accepting A L) A ⟨Φ, l⟩ := by
        have := QueryDepthW.Rank.answer_good_accepting hS (chOfA c A L) hT a ham
        rw [hap] at this
        exact this
      exact ⟨l, b, hb, hga, .inr ⟨hpath, c, L, hS, rfl, hgw, hel⟩⟩
  refine (placedIn_holdF (C := provCheckI w A) (HoldI.mk trivial (by simp))
    (fun i x hi hM hF => ?_) (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · have hmem := List.mem_of_getElem? hi
    obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := provCheckI w A) trivial (fun _ _ _ _ => trivial) (by intros; trivial)
      ?_ hM hF hs
    intro l b v ts hb hl hv j t ht
    obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
    exact hbind Φ ex l b v ts t (j + 1) a ⟨_, hmem, rfl⟩ hb (List.mem_of_getElem? hka) hap hao hv
      (List.mem_of_getElem? ht)
  · obtain ⟨k, a, hka, hap, hao⟩ := QueryDepthW.Rank.RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t (j + 1) a hE hb (List.mem_of_getElem? hka) hap hao hv
      (List.mem_of_getElem? ht)

/-! ## What a reached place demands, walks to, and needs -/

theorem walk_holdF {C : Check} (E : Demand.Env w A L) (H : WorldCheck w A C) {K : Key → Prop}
    (hK : Demand.WalkKeys w K) {σ : Place} (h : Demand.WalkDem w K σ) : HoldF C σ.frame := by
  cases h with
  | @app κ i rs n l e hi hk he =>
    exact (hold_aInst H E.ranked hi (fun r hr => ((Demand.chain_good E hi
      (Demand.sited_app (hK _ hk (Demand.boundary_app κ n)))).2.2.2 r hr).1)).1.frameOf _
  | @list κ i rs l j D m hi hk hD hm hr =>
    exact (hold_aInst H E.ranked hi (fun r hr => ((Demand.chain_good E hi
      (Demand.sited_row (hK _ hk (Demand.boundary_row κ l j)))).2.2.2 r hr).1)).1.frame _
  | elem hi _ hD hm hr ht => exact (Demand.walk_elem_ready E hi hD hm hr ht).elim

theorem demands_holdF {C : Check} (E : Demand.Env w A L) (H : WorldCheck w A C) {π σ : Place}
    (hg : GoodP w A π) (hF : HoldF C π.frame) (h : Demand.Demands w π σ) : HoldF C σ.frame := by
  cases h with
  | read h => exact hold_mayRead H E.ranked h hg hF
  | unit hf hw =>
    obtain ⟨dd, hs⟩ := Demand.unitKey_site hf
    exact walk_holdF E H (Demand.toUnit_keys hs) hw

theorem mustNeeds_holdF {C : Check} (E : Demand.Env w A L) (H : WorldCheck w A C) {π σ : Place}
    (hg : GoodP w A π) (hF : HoldF C π.frame) (h : Demand.MustNeeds w π σ) : HoldF C σ.frame := by
  cases h with
  | bound hb => exact pending_frame (hF.instance'.argument hb)
  | «name» _ _ => exact hF.instance'.frame _
  | binder ht _ => exact pending_frame (hF.binder ht)
  | and _ => exact hF
  | or _ => exact hF
  | choose _ => exact hF
  | strict _ => exact hF
  | operand => exact hF
  | member hj _ _ =>
    exact (HoldV.inst_inv (hold_mayOut H E.ranked hj (E.ranked.project hg).1 hF)).frame _

/-! ## The prefix form of `FrameHold.step_hold` -/

section Prefix

variable {c : Ctx} {M : Memo} {C : Check}

theorem instNext_holdF {pre : List Place} {i : Instance} {s : Key} {σ : Place}
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o) (hi : HoldI C i)
    (h : StepPrefix.InstNext c M pre i s σ) : HoldF C σ.frame := by
  cases h with
  | app _ => exact hi.frameOf _
  | list _ _ => exact hi.frame _
  | row _ _ hp hm ht hσ =>
    exact reads_at (HoldV.list_inv (hM _ hp (hi.frame _) _ hm) _ (List.mem_of_getElem? ht)) _ hσ

theorem instanceAt_holdF {pre : List Place} {q : Key} {i : Instance} {rsI : List Place}
    (hroot : C.inst (.mk c.prog.root [] []))
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (h : InstanceAt c M q i rsI) (hrs : ∀ r ∈ rsI, r ∈ pre) : HoldI C i :=
  (instanceAt_sit (sound_restrict hM) hroot (h.congr (eqOn_restrict_sub hrs))).1

/-- **The prefix form of `FrameHold.step_hold`**: a read after `pre` is in a frame that satisfies `C`
when the frame of `π` does, the root satisfies `C.inst`, the outcomes of `pre` in frames that satisfy
`C` satisfy it, and `C.bind` holds of the elements of the lists that `π` reads in its frame in
`pre`. -/
theorem readVia_holdF {pre : List Place} {π σ : Place} (hroot : C.inst (.mk c.prog.root [] []))
    (hbind : ∀ l b v ts, π.expr.bodyOp? = some (l, b) → (⟨π.frame, l⟩ : Place) ∈ pre →
      M ⟨π.frame, l⟩ = some (.val v) → v.asList? = some ts → ∀ (j : Nat) (t : Thunk),
        ts[j]? = some t → C.bind π.frame π.expr t (j + 1))
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (hF : HoldF C π.frame) (h : StepPrefix.ReadVia c M pre π σ) : HoldF C σ.frame := by
  cases h with
  | part _ _ => exact hF
  | size _ _ _ _ => exact hF
  | «name» _ _ _ => exact hF.instance'.frame _
  | binder _ ht hσ => exact reads_at (hF.binder ht) _ hσ
  | arg _ hb hσ => exact reads_at (hF.instance'.argument hb) _ hσ
  | member _ hp hj _ _ => exact (HoldV.inst_inv (hM _ hp hF _ hj)).frame _
  | elem hb hp hl hv ht =>
    have hmem := List.mem_of_getElem? ht
    exact HoldF.extend hF (HoldV.asList_inv (hM _ hp hF _ hl) hv _ hmem)
      (hbind _ _ _ _ hb hp hl hv _ _ ht)
  | pick _ hp hl hv ht hσ => exact reads_at (HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht) _ hσ
  | keyPlace _ hp hl hv ht hj hrt hk hσ =>
    have hT := HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht
    have hJ := HoldV.inst_inv
      (forces_sit (sound_restrict hM) (hj.congr (eqOn_restrict_sub hrt)) hT).1
    exact keyPlaces_sit hJ hk _ hσ
  | unitSize _ _ hp hj => exact (HoldV.inst_inv (hM _ hp hF _ hj)).sizeFrame
  | supplied _ _ _ _ _ hv =>
    cases hv with
    | next _ _ hi hrs hn => exact instNext_holdF hM (instanceAt_holdF hroot hM hi hrs) hn
    | size _ hi hrs => exact (instanceAt_holdF hroot hM hi hrs).sizeFrame

end Prefix

/-- **A read after outcomes of the world at a reached place in a frame that satisfies `provCheckI`
is in such a frame.** -/
theorem readsAfter_holdI (E : Demand.Env w A L) {π σ : Place} (hπ : OutcomeReach.Reached w A π)
    (hF : HoldF (provCheckI w A) π.frame) (hr : OutcomeReach.ReadsAfter w π σ) :
    HoldF (provCheckI w A) σ.frame := by
  obtain ⟨hel, hch, M, rs, o, k, hs, hk, hpre⟩ := hr
  have hgood : ∀ r ∈ rs.take k, GoodP w A r := fun r hr => by
    obtain ⟨i, hi, hri⟩ := take_index hr
    exact OutcomeReach.reached_good
      (OutcomeReach.reached_reads hπ (readsAfter_before hel hch hs hpre hi hri))
  have hmay : ∀ r ∈ rs.take k, ∀ o', M r = some o' → MayOut w r o' := fun r hr o' hM => by
    obtain ⟨i, hi, hri⟩ := take_index hr
    exact hpre i hi r o' hri hM
  refine readVia_holdF trivial (fun l b v ts hb hp hl hv j t ht _ => ?_)
    (fun r hr hFr o' hM => hold_mayOut worldCheckI E.ranked (hmay r hr o' hM) (hgood r hr) hFr) hF
    (StepPrefix.step_readVia hs hk)
  exact ⟨l, b, hb, hgood _ hp, .inl (.list (hmay _ hp _ hl) hv (List.mem_of_getElem? ht))⟩

/-! ## The canonical places -/

open Ren Demand in
/-- **The swap of a root for a root of its class keeps `provCheckI`** at a frame that holds only keys
below the root: an element of the world by `prov_swap`; no binder of such a frame is an element of the
widening world in a frame with no position `0`, since every instance in it is below a root. -/
theorem provI_swap (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd) {Φ : Frame}
    (hF : HoldF (provCheckI w A) Φ) (ho : oF (Below R R) Φ) :
    HoldF (provCheckI w A) (rF (swapK R R') Φ) := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k := fun k hk => rows_swap hO hk
  have ho' : oF (Below R R') Φ := oF_mono (fun k hk => hk.elim Or.inl Or.inl) ho
  refine hold_rF (K := Below R R') (fun _ _ _ => trivial) (fun Ψ op t j hc hΨ _ hj => ?_) hF ho'
  obtain ⟨l, b, hb, hg, he⟩ := hc hj
  have hp : oP (Below R R') (⟨Ψ, l⟩ : Place) := hΨ
  rcases he with he | ⟨hpath, -⟩
  · exact ⟨l, b, hb, (goodP_iff hW.laws hrw hp).mpr hg, .inl (elemFrom_ren hW he hp).2⟩
  · exfalso
    have hpi := oF_instance _ hΨ
    rcases hΨi : Ψ.instance with ⟨d', p', xs'⟩
    rw [hΨi] at hpi hpath
    simp only [oI] at hpi
    simp only [Instance.path] at hpath
    obtain ⟨q1, l1, hR1⟩ := hO.root1.shape
    obtain ⟨q2, l2, hR2⟩ := hO.root2.shape
    rcases hpi.1 with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hpath (by rw [← hs, hR1]; simp)
    · exact hpath (by rw [← hs, hR2]; simp)

open Ren Demand in
/-- Meeting a root keeps `provCheckI`. -/
theorem next_provI (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF (provCheckI w A) π.frame) : HoldF (provCheckI w A) (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact provI_swap E (hch.rep R dd hR) hF (hb he)

open Demand in
/-- **Canonicalizing keeps `provCheckI`.** -/
theorem canon_provI (E : Env w A L) {ch : Key → Key} (hch : ClassChoice w ch) {s : Nat}
    {π π' : Place} (h : Canon w ch s π π') (hF : HoldF (provCheckI w A) π.frame) :
    HoldF (provCheckI w A) π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_provI E hch hr hb hF)

/-! ## Every reached place -/

/-- **Every frame of a place that the query reaches satisfies `provCheckI`.** -/
theorem reachedHoldI {π : Place} (h : OutcomeReach.Reached w A π) :
    HoldF (provCheckI w A) π.frame := by
  obtain ⟨c, L', es, e, hS, hw, hT, he, hr⟩ := h
  have hreach : ∀ ρ, OutcomeReach.Reaching w e.place ρ → OutcomeReach.Reached w A ρ :=
    fun ρ hρ => ⟨c, L', es, e, hS, hw, hT, he, hρ⟩
  have E : Demand.Env w A L' := by
    rcases hw with rfl | rfl
    · exact Demand.env_widening hS
    · exact Demand.env_accepting hS
  induction hr with
  | entry => exact entry_holdI hS hw hT he
  | demand h hd ih =>
    exact demands_holdF E worldCheckI (OutcomeReach.reached_good (hreach _ h)) ih hd
  | reads h hr ih => exact readsAfter_holdI E (hreach _ h) ih hr
  | canon hch _ hc ih => exact canon_provI E hch hc ih
  | walk hch _ hm hw' _ =>
    exact walk_holdF E worldCheckI (Demand.toRoot_keys (Demand.meets_props E hch hm).1) hw'
  | must h hn ih =>
    exact mustNeeds_holdF E worldCheckI (OutcomeReach.reached_good (hreach _ h)) ih hn

end ReachHold

end OutcomeChain

namespace OutcomeReach

open OutcomeChain

variable {w : World} {A : Annotations}

/-- **`ReachedHoldW` holds** (run 18, no premise): every frame of a place that the query reaches, in
the widening world or the accepting world of a setup, satisfies `provCheckW`. -/
theorem reachedHoldW : ReachedHoldW w A :=
  fun _ h => ReachHold.holdW_of_holdI (ReachHold.reachedHoldI h)

end OutcomeReach

end Lemma.Ir
