module

public import Proofs.QueryOutcomeChainAbove
public import Proofs.QueryOutcomeFrameHold

/-! Part OE of goal 5, run 14: **`Prov` as a check that the world keeps** (`provCheck`), so that the
binders of every frame nested in what a reached place takes or makes come from the world, from one
premise on the reached frames (`ReachedHold`) instead of the two of run 11 (`ReachedProv`,
`ElemProv`).

`provCheck` asks of a binder at a position other than `0`, with the frame outside it and its operator,
what `Prov` asks: it is an element of an outcome of the list place of the operator in that frame, a
good place. The world keeps it (`worldCheck_prov`, through `FrameHold.hold_mayOut`): a frame is
extended only at an element of a list that the list place may have (`WorldCheck.list`), or at the
position `0` (`WorldCheck.pend`). A frame that satisfies it has `Prov`, and so has every frame of a
chain in it (`provIn_of_hold`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open FrameHold

variable {w : World} {A : Annotations}

/-- **The check of `Prov`**: a binder at a position other than `0` is an element of an outcome of the
list place of its operator in the frame outside it, a good place. -/
def provCheck (w : World) (A : Annotations) : Check :=
  ⟨fun _ => True, fun Φ op t j => j ≠ 0 →
    ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w A ⟨Φ, l⟩ ∧ ElemFrom w ⟨Φ, l⟩ t⟩

/-- **The world keeps `provCheck`.** -/
theorem worldCheck_prov : WorldCheck w A (provCheck w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := fun hg _ _ hm hv ht _ b hb _ =>
    ⟨_, b, hb, hg, ElemFrom.list hm hv (List.mem_of_getElem? ht)⟩
  pend := fun _ _ _ hj => absurd rfl hj

theorem holdI_arg {C : Check} {d : Nat} {p : Key} {args : List (Nat × Thunk)} {a : Nat × Thunk}
    (h : HoldI C (.mk d p args)) (ha : a ∈ args) : HoldT C a.2 := by
  cases h with
  | mk _ hs => exact hs a ha

mutual

/-- Every place of a chain in a thunk that satisfies `C` is in a frame that satisfies `C`. -/
theorem chainT_hold {C : Check} {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    HoldT C t → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .ready h => fun ht => by
    cases ht with
    | ready hv => exact chainV_hold h hv
  | .pending h => fun ht ρ hρ => by
    have hF := pending_frame ht
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hF
    · exact chainF_hold h hF ρ hρ

theorem chainV_hold {C : Check} {v : Value} {cs : List Place} (h : ChainV v cs) :
    HoldV C v → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .lo h => fun hv => chainV_hold h hv.range_inv.1
  | .hi h => fun hv => chainV_hold h hv.range_inv.2
  | .list ht h => fun hv => chainT_hold h (hv.list_inv _ ht)
  | .inst h => fun hv => chainI_hold h hv.inst_inv
  | .row hr h => fun hv => chainI_hold h (hv.keyed_inv.1 _ hr)
  | .key hr hx h => fun hv => chainV_hold h (hv.keyed_inv.2 _ hr _ hx)

theorem chainI_hold {C : Check} {i : Instance} {cs : List Place} (h : ChainI i cs) :
    HoldI C i → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .arg ha h => fun hi => chainT_hold h (holdI_arg hi ha)

theorem chainF_hold {C : Check} {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    HoldF C Φ → ∀ ρ ∈ cs, HoldF C ρ.frame :=
  match h with
  | .nil => fun _ _ hρ => absurd hρ List.not_mem_nil
  | .inst h => fun hF => chainI_hold h hF.instance'
  | .bind hb _ h => fun hF => chainT_hold h (hF.bound _ hb)

end

/-- A frame that satisfies `provCheck` has its binders from the world. -/
theorem prov_of_hold {Φ : Frame} (h : HoldF (provCheck w A) Φ) : Prov w A Φ :=
  fun k t j op hk hj => h.binds k ((t, j), op) hk hj

/-- A frame that satisfies `provCheck` and every frame of a chain in it have their binders from the
world. -/
theorem provIn_of_hold {Φ : Frame} (h : HoldF (provCheck w A) Φ) : OutcomeReach.ProvIn w A Φ := by
  refine ⟨prov_of_hold h, ?_⟩
  rintro Ψ ⟨cs, ρ, hc, hρ, rfl⟩
  exact prov_of_hold (chainF_hold hc h ρ hρ)

end OutcomeChain

namespace OutcomeReach

open OutcomeChain FrameHold QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the reached frames satisfy `provCheck`)**: the binders at positions other than `0` of
every frame nested in the frame of a reached place, through instances, binders and values, come from
the world. It replaces `ReachedProv` and `ElemProv` (run 11). -/
def ReachedHold (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → HoldF (provCheck w A) π.frame

theorem reachedProv_of_hold (h : ReachedHold w A) : ReachedProv w A :=
  fun π hπ => provIn_of_hold (h π hπ)

/-- **The binders of the chain frames come from the world**, from `ReachedHold`. -/
theorem chainProv_of_hold (hRH : ReachedHold w A) : ChainProv w A := by
  intro π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  have hF := hRH π hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hR := QueryDepthW.Rank.ranked_world H
  have hrd := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).1
  have hP : ∀ t cs, ChainT t cs → HoldT (provCheck w A) t → ∀ ρ ∈ cs, Prov w A ρ.frame :=
    fun t cs hc ht ρ hρ => prov_of_hold (chainT_hold hc ht ρ hρ)
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc ρ hρ => prov_of_hold (chainI_hold hc hF.instance' ρ hρ)
  | binder k => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.binder hv)
  | given l fb => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.instance'.argument hv)
  | apply f n args => exact fun a _ cs hc => hP _ cs hc (HoldT.pending hF)
  | list es ty => exact fun x _ cs hc => hP _ cs hc (HoldT.pending hF)
  | map l b =>
    intro v ts hm hvl j t ht cs hc
    have hl : (⟨Φ, l⟩ : Place) ∈ rs := by cases hs <;> simp
    have hgl := (hrd ⟨Φ, l⟩ hl).1
    have hmo := hv _ hl _ hm
    have hT : HoldT (provCheck w A) t :=
      (hold_mayOut worldCheck_prov hR hmo hgl hF).asList_inv hvl t (List.mem_of_getElem? ht)
    refine hP _ cs hc (HoldT.pending (HoldF.extend hF hT ?_))
    intro _
    exact ⟨l, b, rfl, hgl, .list hmo hvl (List.mem_of_getElem? ht)⟩
  | _ => trivial

/-- **`ChainSlots` from the premises left** (run 14): the reached frames satisfy `provCheck`
(`ReachedHold`), the elements of good places nest only frames whose levels are below them
(`ElemsBelow`), and Claim B (`ChainFrames`). -/
theorem chainSlots_of_hold (hRH : ReachedHold w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (hB : ChainFrames w A) : ChainSlots w A :=
  chainSlots_of (chainNoFork_of_prov (chainProv_of_hold hRH) h2) hB

/-- **`WorldDepth` from the premises left** (run 14). -/
theorem worldDepth_of_hold (hRH : ReachedHold w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (hB : ChainFrames w A) : WorldDepth w A :=
  worldDepth_of_chainSlots (chainSlots_of_hold hRH h2 hB)

end OutcomeReach

/-! ## Run 18: the provenance check widened by the elements of the widening world

In the accepting world of a setup, the frames of the entries of the answer of `total` bind elements of
the concrete lists of the answer (rows of the request and what the list operators make of them), which
no outcome of the accepting world holds (runs 15a and 17). They are elements of the widening world of
the same setup, at list places that are good there. `ElemW` admits them; `provCheckW` and `ProvW` are
`provCheck` and `Prov` with `ElemW`. `NoFork` follows as before: the elements of the widening world
have their element types (`TS.elemFrom_ok` in the widening world, of the same program), and nest only
frames whose levels are below their list place in `μ` of the widening world (`ElemsBelowWiden`), which
is `μ` of the accepting world at the level of a list operator (`mu_lt_accepting`). -/

namespace OutcomeChain

open FrameHold

variable {w : World} {A : Annotations}

/-- **An element of `κ` in the world `w`, or, when `w` is the accepting world of a setup, in the
widening world of that setup at a place that is good there.** -/
def ElemW (w : World) (A : Annotations) (κ : Place) (t : Thunk) : Prop :=
  ElemFrom w κ t ∨ ∃ (c' : Ctx) (L' : Limits), Setup c' A L' ∧ w = c'.accepting A L' ∧
    GoodP (c'.widening A L') A κ ∧ ElemFrom (c'.widening A L') κ t

/-- **The binders of `Φ` come from the world or from the widening world** (`ElemW`). -/
def ProvW (w : World) (A : Annotations) (Φ : Frame) : Prop := ProvE (ElemW w A) w A Φ

/-- **The check of `ProvW`.** -/
def provCheckW (w : World) (A : Annotations) : Check :=
  ⟨fun _ => True, fun Φ op t j => j ≠ 0 →
    ∃ l b, op.bodyOp? = some (l, b) ∧ GoodP w A ⟨Φ, l⟩ ∧ ElemW w A ⟨Φ, l⟩ t⟩

/-- **The world keeps `provCheckW`.** -/
theorem worldCheck_provW : WorldCheck w A (provCheckW w A) where
  root := trivial
  app := fun _ _ _ => trivial
  row := fun _ _ _ _ _ _ _ _ _ => trivial
  sup := fun _ _ _ _ _ _ _ => trivial
  list := fun hg _ _ hm hv ht _ b hb _ =>
    ⟨_, b, hb, hg, .inl (ElemFrom.list hm hv (List.mem_of_getElem? ht))⟩
  pend := fun _ _ _ hj => absurd rfl hj

theorem provW_of_hold {Φ : Frame} (h : HoldF (provCheckW w A) Φ) : ProvW w A Φ :=
  fun k t j op hk hj => h.binds k ((t, j), op) hk hj

/-- The widening world and the accepting world of one request are twins: one program, one row limit,
and every leaf of the accepting world is one of the widening world. -/
theorem twin_wa (c : Ctx) (A : Annotations) (L : Limits) :
    QueryDepthW.Rank.RKA.Twin (c.widening A L) (c.accepting A L) where
  prog := rfl
  rows := rfl
  leaf := fun _ h => by
    rcases h with h | ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, Or.inr ?_⟩
      rcases hr with ⟨n, hn⟩ | hr
      · exact absurd hn (by simp [Ctx.accepting, Ctx.acceptingCh])
      · exact hr
  leaf2 := fun _ h hn => by
    rcases h with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -, hD, hm, hty, -⟩
    · exact absurd (Or.inl ⟨f, n, args, he⟩) hn
    · rcases hty with hty | hty
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩

/-- A list operator is no leaf. -/
theorem not_leaf_of_bodyOp {w' : World} {X : Frame} {op l b : Expr} (hb : op.bodyOp? = some (l, b)) :
    ¬ LeafW w' ⟨X, op⟩ := by
  rintro (⟨f, n, args, he⟩ | ⟨l', fb, D, m, dd, he, -⟩) <;>
  · simp only at he
    rw [he] at hb
    simp [Expr.bodyOp?] at hb

/-- **The order of a list operator below a place carries from the widening world to the accepting
world.** -/
theorem mu_lt_accepting {c : Ctx} {L : Limits} {X : Frame} {op : Expr} {κ : Place}
    (hop : ∃ l b, op.bodyOp? = some (l, b))
    (h : μ (c.widening A L) A ⟨X, op⟩ < μ (c.widening A L) A κ) :
    μ (c.accepting A L) A ⟨X, op⟩ < μ (c.accepting A L) A κ := by
  have T := twin_wa c A L
  obtain ⟨l, b, hb⟩ := hop
  have hρ : LeafW (c.accepting A L) ⟨X, op⟩ ↔ LeafW (c.widening A L) ⟨X, op⟩ :=
    iff_of_false (not_leaf_of_bodyOp hb) (not_leaf_of_bodyOp hb)
  by_cases hk : LeafW (c.widening A L) κ
  · exfalso
    have hn : ¬ LeafW (c.widening A L) ⟨X, op⟩ := not_leaf_of_bodyOp hb
    unfold μ at h
    simp [hk, hn, Prod.Lex.toLex_lt_toLex] at h
  · have hk' : ¬ LeafW (c.accepting A L) κ := fun h' => hk (T.leaf _ h')
    rw [QueryDepthW.Rank.RKA.mu_eq T hρ, QueryDepthW.Rank.RKA.mu_eq T (iff_of_false hk' hk)]
    exact h

end OutcomeChain

namespace OutcomeReach

open OutcomeChain FrameHold QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (run 18: the reached frames satisfy `provCheckW`).** -/
def ReachedHoldW (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → HoldF (provCheckW w A) π.frame

/-- **`ChainProv` with `ProvW`.** -/
def ChainProvW (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, ProvW w A ρ.frame) M π

/-- **Premise shape (the elements of the widening world nest only frames whose levels are below)**:
when `w` is the accepting world of a setup, `ElemsBelow` at every good place of its widening world. -/
def ElemsBelowWiden (w : World) (A : Annotations) : Prop :=
  ∀ (c' : Ctx) (L' : Limits), Setup c' A L' → w = c'.accepting A L' →
    ∀ κ, GoodP (c'.widening A L') A κ → ElemsBelow (c'.widening A L') A κ

/-- **The binders of the chain frames come from `ElemW`**, from `ReachedHoldW`. -/
theorem chainProvW_of_hold (hRH : ReachedHoldW w A) : ChainProvW w A := by
  intro π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  have hF := hRH π hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hR := QueryDepthW.Rank.ranked_world H
  have hrd := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).1
  have hP : ∀ t cs, ChainT t cs → HoldT (provCheckW w A) t → ∀ ρ ∈ cs, ProvW w A ρ.frame :=
    fun t cs hc ht ρ hρ => provW_of_hold (chainT_hold hc ht ρ hρ)
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc ρ hρ => provW_of_hold (chainI_hold hc hF.instance' ρ hρ)
  | binder k => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.binder hv)
  | given l fb => exact fun v hv cs hc => hP _ cs (.ready hc) (hF.instance'.argument hv)
  | apply f n args => exact fun a _ cs hc => hP _ cs hc (HoldT.pending hF)
  | list es ty => exact fun x _ cs hc => hP _ cs hc (HoldT.pending hF)
  | map l b =>
    intro v ts hm hvl j t ht cs hc
    have hl : (⟨Φ, l⟩ : Place) ∈ rs := by cases hs <;> simp
    have hgl := (hrd ⟨Φ, l⟩ hl).1
    have hmo := hv _ hl _ hm
    have hT : HoldT (provCheckW w A) t :=
      (hold_mayOut worldCheck_provW hR hmo hgl hF).asList_inv hvl t (List.mem_of_getElem? ht)
    refine hP _ cs hc (HoldT.pending (HoldF.extend hF hT ?_))
    intro _
    exact ⟨l, b, rfl, hgl, .inl (.list hmo hvl (List.mem_of_getElem? ht))⟩
  | _ => trivial

/-- **Part 2 of `ChainSlots` from `ChainProvW`**, `ElemsBelow` at good places and `ElemsBelowWiden`
(`AboveInsideE` holds: `aboveInsideE_of_hyp`, in the world of the reached place). -/
theorem chainNoFork_ofW (hP : ChainProvW w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (h2w : ElemsBelowWiden w A) : ChainNoFork w A := by
  intro π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hO := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).2
  have hE : ∀ κ t, ElemW w A κ t → QueryDepthW.TS.ElOK w A κ t := by
    rintro κ t (ht | ⟨c', L', hS', rfl, -, ht⟩)
    · exact QueryDepthW.TS.elemFrom_ok H ht
    · exact QueryDepthW.TS.elemFrom_ok (QueryDepthW.TS.hyp_widening hS' _) ht
  have h2E : ∀ κ t, GoodP w A κ → ElemW w A κ t → ∀ Ψ, InT t Ψ → LevelsBelowOp w A κ Ψ := by
    rintro κ t hgκ (ht | ⟨c', L', hS', rfl, hgw, ht⟩) Ψ hΨ
    · exact (h2 κ hgκ t ht Ψ hΨ).op
    · intro ys β op R hb hop
      rcases h2w c' L' hS' rfl κ hgw t ht Ψ hΨ ys β op R hb with h | h | h
      · exact Or.inl (mu_lt_accepting hop h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  exact ((hP π M rs o hπ hel hch hs hv).and (chainsHold_good_of hg hO hs)).imp
    fun _ hc ρ hρ => noFork_of_provE h2E (aboveInsideE_of_hyp H hE) _ ρ.frame rfl (hc.1 ρ hρ)
      ⟨ρ.frame, ρ.expr, [], hc.2 ρ hρ, rfl, rfl, rfl⟩

/-- **`ChainSlots` from `ReachedHoldW`** (run 18), `ElemsBelow` at good places, `ElemsBelowWiden`
and Claim B (`ChainFrames`). -/
theorem chainSlots_of_holdW (hRH : ReachedHoldW w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (h2w : ElemsBelowWiden w A) (hB : ChainFrames w A) : ChainSlots w A :=
  chainSlots_of (chainNoFork_ofW (chainProvW_of_hold hRH) h2 h2w) hB

/-- **`WorldDepth` from `ReachedHoldW`** (run 18). -/
theorem worldDepth_of_holdW (hRH : ReachedHoldW w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (h2w : ElemsBelowWiden w A) (hB : ChainFrames w A) : WorldDepth w A :=
  worldDepth_of_chainSlots (chainSlots_of_holdW hRH h2 h2w hB)

end OutcomeReach

end Lemma.Ir
