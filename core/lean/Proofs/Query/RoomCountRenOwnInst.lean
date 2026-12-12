module
public import Proofs.Query.RoomCountRenOwn
public import Proofs.QueryOutcomeChainPin

/-! Instances in the own region of a root are determined by their paths. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.OutcomeChain

variable {w : World} {A : Annotations} {L : Limits}

/-- The legit binders at positive positions in a counted frame come from pinned list outcomes. -/
theorem idxS_of_lp {Φ : Frame} (hF : HoldF (LP w A) Φ) : IdxS (SrcW w A) Φ := by
  intro k t j op hb
  obtain ⟨-, hB, hP⟩ := hF.binds k _ hb
  change LegitBind w (outside Φ.instance Φ.bound Φ.owner k) op t (j + 1) at hB
  change (j + 1 = 0 ∨ ∃ l b, op.bodyOp? = some (l, b) ∧
    GoodP w A ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩) at hP
  obtain ⟨l, b, hop, hB⟩ := hB
  rcases hB with ⟨hz, -⟩ | ⟨j', he, hn, v, ts, hmo, hv, ht⟩
  · omega
  · have hj : j = j' := by omega
    subst j'
    rcases hP with hz | ⟨l', b', hop', hg⟩
    · omega
    · rw [hop] at hop'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hop')
      exact ⟨l, b, v, ts, hop, ⟨hg, hn, hmo⟩, hv, ht⟩

/-- At the root itself the counted instance is the argument-free row of that root. -/
theorem madeL_at_row {i : Instance} (hi : MadeL w A i) {q : Key} {l k : Nat}
    (hp : i.path = q ++ [.label l, .position k]) : i = .mk i.definition i.path [] := by
  cases hi with
  | root => simp [Instance.path] at hp
  | row => rfl
  | app =>
    rw [appInstW_path] at hp
    exact (row_ne_app _ _ _ _ _ _ hp.symm).elim

/-- Applications in the own region have unambiguous frames, since their parent paths, occurrence
names and binder positions determine the maker. -/
theorem madeL_own_path (E : Env w A L) (hpin : OutcomeChain.PinW w A)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) :
    ∀ (i : Instance), MadeL w A i → InOwn R i →
      ∀ {i' : Instance}, MadeL w A i' → InOwn R i' → i.path = i'.path → i = i' := by
  intro i
  induction i using WellFounded.induction (measure (fun i : Instance => i.path.length)).wf with
  | h i ih =>
    intro hi ho i' hi' ho' hp
    rcases own_cases hz hR hi ho with ⟨hr, hroot⟩ | ⟨hlt, hm, hmo⟩
    · rcases own_cases hz hR hi' ho' with ⟨hr', hroot'⟩ | ⟨hlt', -, -⟩
      · obtain ⟨q, l, hq⟩ := hR
        have hd := Option.some.inj ((isRoot_site E hroot).symm.trans (isRoot_site E hroot'))
        calc
          i = .mk i.definition i.path [] := madeL_at_row hi (hr.trans hq)
          _ = .mk i'.definition i'.path [] := by rw [hd, hp]
          _ = i' := (madeL_at_row hi' (hr'.trans hq)).symm
      · rw [← hp, hr] at hlt'
        exact (Nat.lt_irrefl _ hlt').elim
    · rcases own_cases hz hR hi' ho' with ⟨hr', -⟩ | ⟨hlt', hm', hmo'⟩
      · rw [hp, hr'] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      · obtain ⟨f, n, args, he, hg, hF, hmi⟩ := Classical.choose_spec hm
        obtain ⟨f', n', args', he', hg', hF', hmi'⟩ := Classical.choose_spec hm'
        have hpath := hp
        rw [he, he', appInstW_path, appInstW_path] at hpath
        obtain ⟨hparent, hn, hpos⟩ := app_path_inj hpath
        subst n'
        have hltM : (Classical.choose hm).instance.path.length < i.path.length := by
          have ep := congrArg Instance.path he
          rw [appInstW_path] at ep
          rw [ep]
          simp
        have hii := ih (Classical.choose hm).instance hltM hmi hmo hmi' hmo' hparent
        obtain ⟨Γ, ns, ops, a, hocc⟩ := tied_apply hg
        obtain ⟨Γ', ns', ops', a', hocc'⟩ := tied_apply hg'
        rw [hii] at hocc
        obtain ⟨howner, hops, rfl, rfl⟩ :=
          apply_key_unique E.scope hocc hocc'
        have hframe := frame_pin (pinS_of_pinW hpin) hg.inv.2 hg'.inv.2
          (idxS_of_lp hF) (idxS_of_lp hF') hii howner hops hpos
        change Classical.choose hm = Classical.choose hm' at hframe
        rw [he, he', hframe]

/-- The actual own-region instances in the table are bounded by the planner's frame count. -/
theorem ownInsts_card (E : Env w A L) (hpin : OutcomeChain.PinW w A)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, HoldF (CW w A) π.frame) {R : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) (N g : Nat) :
    ((instS w A s g).filter (InOwn R)).card ≤ ownFrames w.ctx.prog A N dd g := by
  have hinj : Set.InjOn Instance.path ((instS w A s g).filter (InOwn R)) := by
    intro i hi i' hi' hp
    obtain ⟨hi, ho⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    obtain ⟨hi', ho'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi')
    exact madeL_own_path E hpin hz hR i (instS_cw hs hi).1 ho (instS_cw hs hi').1 ho' hp
  rw [← Finset.card_image_of_injOn hinj]
  exact ownPaths_card E hz hs hR hdd N g

end Lemma.Link.RoomCount
