module

public import Proofs.QueryOutcomeChainCount

/-! Part OE of goal 5, run 11: **the places of the chains that `ChainSlots` counts are good**, so
tied (`TiedW`), the first of the three parts of `ChainSlots`.

At a reached place (good, `reached_good`), a step over outcomes of the world gives an outcome below
the place (`stepR`, `OutRk`): its values are good. What the rule takes from its frame (its instance,
a ready binder, a ready argument) is in a good frame; what it makes (the arguments of an application,
the elements of a list, the bodies of `map` at the elements of its list) is in the outcome of the
step, so good. Every place of a chain in a good thing is good (`chainT_good_of` and the others), and
a good place is tied.

`ChainSlots` is split into its three parts (`chainSlots_of`): the tiedness, proven here
(`chainsHold_tied`), and `ChainNoFork` and `ChainFrames`, the parts left. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations}

/-- `ChainsHold` of two properties is `ChainsHold` of both. -/
theorem ChainsHold.and {Q₁ Q₂ : List Place → Prop} {M : Memo} {π : Place}
    (h₁ : ChainsHold Q₁ M π) (h₂ : ChainsHold Q₂ M π) :
    ChainsHold (fun cs => Q₁ cs ∧ Q₂ cs) M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc => ⟨h₁ cs hc, h₂ cs hc⟩
  | binder k => exact fun v hv cs hc => ⟨h₁ v hv cs hc, h₂ v hv cs hc⟩
  | given l fb => exact fun v hv cs hc => ⟨h₁ v hv cs hc, h₂ v hv cs hc⟩
  | apply f k args => exact fun a ha cs hc => ⟨h₁ a ha cs hc, h₂ a ha cs hc⟩
  | list es ty => exact fun x hx cs hc => ⟨h₁ x hx cs hc, h₂ x hx cs hc⟩
  | map l b =>
    exact fun v ts hm hv j t ht cs hc =>
      ⟨h₁ v ts hm hv j t ht cs hc, h₂ v ts hm hv j t ht cs hc⟩
  | _ => trivial

/-- A pending thunk that a good value below `κ` holds as an element is at a good place. -/
theorem goodV_list_pending {κ : Place} {ts : List Thunk} {e : Expr} {Ψ : Frame}
    (h : GoodV w A κ (.list ts)) (ht : Thunk.pending e Ψ ∈ ts) : GoodT w A κ (.pending e Ψ) := by
  cases h with
  | list h => exact h _ ht

/-- **The places of every chain that the rule of a good place takes from its frame or makes, in a
step whose outcome is below the place, are good.** -/
theorem chainsHold_good_of {M : Memo} {π : Place} {o : Outcome} (hg : GoodP w A π)
    (hO : OutRk w A π o) {rs : List Place} (hst : Step w.ctx M π rs o) :
    ChainsHold (fun cs => ∀ ρ ∈ cs, GoodP w A ρ) M π := by
  have hF := goodP_frame hg
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc => chainI_good hc (goodF_inst hF)
  | binder k =>
    intro v hv cs hc
    simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨⟨⟨t, j⟩, op⟩, hk, ht⟩ := hv
    simp only at ht
    subst ht
    obtain ⟨i, bs, ow⟩ := Φ
    cases hF with
    | mk hi hb =>
      have hB := hb k _ j op hk
      cases hB with
      | pos _ _ ht =>
        cases ht with
        | ready hv => exact chainV_good hc hv
  | given l fb =>
    intro v hv cs hc
    obtain ⟨e', Ψ, he, -⟩ := RKP.goodI_arg (goodF_inst hF) hv
    cases he
  | apply f n args =>
    intro a ha cs hc
    cases hst with
    | apply =>
      have hv := hO _ rfl
      cases hv with
      | inst hi =>
        cases hi with
        | mk _ hargs =>
          have hA := hargs (a.1, Thunk.pending a.2 Φ) (List.mem_map.mpr ⟨a, ha, rfl⟩)
          cases hA with
          | mk hgp _ => exact chainT_good_of hc (GoodT.pending hgp le_rfl)
  | list es ty =>
    intro x hx cs hc
    cases hst with
    | list =>
      exact chainT_good_of hc (goodV_list_pending (hO _ rfl) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  | map l b =>
    intro v ts hm hv j t ht cs hc
    cases hst with
    | map hl hv' =>
      rw [hm] at hl
      cases hl
      rw [hv] at hv'
      cases hv'
      refine chainT_good_of hc (goodV_list_pending (hO _ rfl) ?_)
      exact List.mem_iff_getElem?.mpr ⟨j, by simp [List.getElem?_mapIdx, ht]⟩
    | mapNone hl hn =>
      rw [hm] at hl
      cases hl
      exact absurd rfl (hn v)
  | _ => trivial

end OutcomeChain

namespace OutcomeReach

open OutcomeChain QueryDepthW QueryDepthW.Rank QueryDepthW.Family Demand

variable {w : World} {A : Annotations}

/-- **Part 1 of `ChainSlots`**: at a reached place, for a step of its rule over outcomes of the
world, every place of a chain in what the rule takes from its frame or makes is good, so tied. -/
theorem chainsHold_tied {π : Place} {M : Memo} {rs : List Place} {o : Outcome}
    (hπ : Reached w A π) (hs : Step w.ctx M π rs o) (hv : Valid w M rs) :
    ChainsHold (fun cs => ∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l) M π := by
  have hg := reached_good hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hO := (stepR H hs hg (RankPrefix.rkMemo_of H hv)).2
  have h := chainsHold_good_of hg hO hs
  obtain ⟨Φ, e⟩ := π
  have hT : ∀ cs : List Place, (∀ ρ ∈ cs, GoodP w A ρ) → ∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l :=
    fun cs hc ρ hρ => by
      cases hc ρ hρ with
      | mk ht _ => exact ht
  cases e with
  | self => exact fun cs hc => hT cs (h cs hc)
  | binder k => exact fun v hv cs hc => hT cs (h v hv cs hc)
  | given l fb => exact fun v hv cs hc => hT cs (h v hv cs hc)
  | apply f k args => exact fun a ha cs hc => hT cs (h a ha cs hc)
  | list es ty => exact fun x hx cs hc => hT cs (h x hx cs hc)
  | map l b => exact fun v ts hm hv' j t ht cs hc => hT cs (h v ts hm hv' j t ht cs hc)
  | _ => trivial

/-- **Part 2 of `ChainSlots` (premise)**: at a reached place, for a step of its rule over outcomes
of the world, no place of a chain in what the rule takes from its frame or makes is in a frame from
which a place of a chain in it forks (`NoFork`). -/
def ChainNoFork (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, NoFork ρ.frame) M π

/-- **Part 3 of `ChainSlots` (premise, Claim B)**: at a reached place, for a step of its rule over
outcomes of the world, every chain in what the rule takes from its frame or makes holds at most
`framesOf d` instances of each definition `d`. -/
def ChainFrames (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => FramesOn w.ctx.prog A w.rowLimit cs) M π

/-- **`ChainSlots` is its three parts**: the tiedness (proven) and the two premises. -/
theorem chainSlots_of (hN : ChainNoFork w A) (hB : ChainFrames w A) : ChainSlots w A :=
  fun π M rs o hπ hel hch hs hv =>
    (chainsHold_tied hπ hs hv).and ((hN π M rs o hπ hel hch hs hv).and (hB π M rs o hπ hel hch hs hv))

/-- **`ChainSlots` from its parts**, the converse: the three parts are exactly `ChainSlots`. -/
theorem chainSlots_iff : ChainSlots w A ↔ ChainNoFork w A ∧ ChainFrames w A := by
  refine ⟨fun h => ⟨fun π M rs o hπ hel hch hs hv => ?_, fun π M rs o hπ hel hch hs hv => ?_⟩,
    fun h => chainSlots_of h.1 h.2⟩
  · have h' := h π M rs o hπ hel hch hs hv
    obtain ⟨Φ, e⟩ := π
    cases e with
    | self => exact fun cs hc => (h' cs hc).2.1
    | binder k => exact fun v hv cs hc => (h' v hv cs hc).2.1
    | given l fb => exact fun v hv cs hc => (h' v hv cs hc).2.1
    | apply f k args => exact fun a ha cs hc => (h' a ha cs hc).2.1
    | list es ty => exact fun x hx cs hc => (h' x hx cs hc).2.1
    | map l b => exact fun v ts hm hv' j t ht cs hc => (h' v ts hm hv' j t ht cs hc).2.1
    | _ => trivial
  · have h' := h π M rs o hπ hel hch hs hv
    obtain ⟨Φ, e⟩ := π
    cases e with
    | self => exact fun cs hc => (h' cs hc).2.2
    | binder k => exact fun v hv cs hc => (h' v hv cs hc).2.2
    | given l fb => exact fun v hv cs hc => (h' v hv cs hc).2.2
    | apply f k args => exact fun a ha cs hc => (h' a ha cs hc).2.2
    | list es ty => exact fun x hx cs hc => (h' x hx cs hc).2.2
    | map l b => exact fun v ts hm hv' j t ht cs hc => (h' v ts hm hv' j t ht cs hc).2.2
    | _ => trivial

end OutcomeReach

end Lemma.Ir
