module

public import Proofs.QueryOutcomeChainMade
public import Proofs.QueryOutcomeStepPrefix
public import Proofs.QueryOutcomeReach
public import Proofs.QueryDemandRegionDem

/-! Part OE of goal 5, run 8: **every place that the query reaches is good, in a frame made by the
world** (`reached_made`), the first lemma of the count of one chain.

By induction on `Reaching`: the entry (`entry_made_*`, `answer_good_*`); what a place demands
(`demands_props`, `demands_hold`); a canonical place (`canon_props`, and `Made` is kept by the swap
of a root, `made_swap`: a root key ends in a label and the position `0`, so it is a prefix of the
path of the frame of the application that made an instance below it, and the swap commutes with
`appInstW`); a walk to a root (`walk_props`, `walk_hold`); what `must` needs (`mustNeeds_props`,
`mustNeeds_made`); a read after outcomes of the world (`ReadsAfter`): its frame by the prefix form
of `step_hold` (`StepPrefix.step_hold_prefix`; the reads before it have outcomes of the world, so
`made_mayOut` at good places), and its goodness, and that of the reads before it, from the premise
`ReadsGood`, the goodness half of the prefix form of `RankedWorld.step`
(which OE run 6 needs for `ReadsBelow` too; both from `StepPrefix.step_readVia`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank Demand OutcomeReach StepPrefix

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- **Premise (the goodness of the reads after outcomes of the world)**: a place that the rule of a
reached place may read after outcomes of the world is good. -/
def ReadsGood (w : World) (A : Annotations) : Prop :=
  ∀ π σ, OutcomeReach.Reached w A π → ReadsAfter w π σ → GoodP w A σ

/-! ## `Made` and the swap of a root -/

/-- A key that ends in a label and the position `0` (a root) and is a prefix of the path of an
instance that an application makes is a prefix of the path of the frame of the application. -/
theorem root_prefix_app {q p : Key} {l n : Nat} {ps : List Nat}
    (h : q ++ [.label l, .position 0] <+: p ++ ([.application n] ++ ps.map Segment.position)) :
    q ++ [.label l, .position 0] <+: p := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨a', hp, -⟩ | ⟨c', hR, hs⟩
  · exact ⟨a', hp.symm⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using hR⟩
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      have hs : ps.map Segment.position = c'' ++ t := by simpa using hs
      have hpos : ∀ y ∈ c'', ∃ j, y = Segment.position j := by
        intro y hy
        have : y ∈ ps.map Segment.position := by rw [hs]; exact List.mem_append_left _ hy
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp this
        exact ⟨j, rfl⟩
      have hrev := congrArg List.reverse hR
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.append_assoc] at hrev
      rcases hc : c''.reverse with _ | ⟨y1, _ | ⟨y2, rest⟩⟩
      · rw [hc] at hrev
        simp at hrev
      · rw [hc] at hrev
        simp at hrev
      · rw [hc] at hrev
        simp only [List.cons_append, List.cons.injEq] at hrev
        obtain ⟨j, hj⟩ := hpos y2 (List.mem_reverse.mp (by rw [hc]; simp))
        rw [hj] at hrev
        exact absurd hrev.2.1 (by simp)

/-- The swap of a root commutes with the instance that an application makes in a frame below it. -/
theorem swap_appInstW {q R' : Key} {l : Nat} {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hR : q ++ [.label l, .position 0] <+: Φ.instance.path) :
    rI (swapK (q ++ [.label l, .position 0]) R') (appInstW Φ f n args) =
      appInstW (rF (swapK (q ++ [.label l, .position 0]) R') Φ) f n args := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨d, p, xs⟩ := i
  simp only [Frame.instance, Instance.path] at hR
  have h2 : ∀ X, q ++ [.label l, .position 0] <+: p ++ [.application n] ++ X :=
    fun X => (hR.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  simp only [appInstW, rI, rF, Frame.instance, Instance.path, swap_one hR,
    rArgs_eq, List.map_map, Frame.positions, Frame.bound, rBs_eq]
  rw [swap_one (h2 _), List.append_assoc p, List.drop_append_of_le_length hR.length_le]
  simp [Function.comp_def, rT, rF, rI, swap_one hR, rArgs_eq, rBs_eq]

/-- **`Made` is kept by the swap of a root for its representative**, at a frame below the root. -/
theorem made_swap (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {dd : Nat} {Φ : Frame}
    (hR : IsRoot w R dd) (hne : ch R ≠ R) (hF : HoldF (Made w A) Φ) (ho : oF (Below R R) Φ) :
    HoldF (Made w A) (rF (swapK R (ch R)) Φ) := by
  obtain ⟨Ψ, l, D, m, hRk, -, -, -, -, -⟩ := id hR
  have hRk' : R = Ψ.instance.path ++ [.label l, .position 0] := by
    rw [hRk]; simp [Frame.keyOf]
  refine hold_rF (fun i hi hoi => ?_) (fun _ _ _ _ _ => trivial) hF ho
  rcases hi with hnil | ⟨Φ', f, n, args, hg, rfl⟩
  · left
    obtain ⟨d, p, xs⟩ := i
    simp only [Instance.arguments] at hnil
    subst hnil
    simp [rI, rArgs, Instance.arguments]
  · cases args with
    | nil =>
      left
      simp [appInstW, Instance.arguments]
    | cons a rest =>
      right
      -- the frame of the application is below the root: its arguments are pending in it
      have hoΦ' : oF (Below R R) Φ' := by
        simp only [appInstW, oI, List.map_cons] at hoi
        exact hoi.2.1
      have hpre : R <+: Φ'.instance.path := by
        have hp := oF_instance _ hoΦ'
        rcases hΦi : Φ'.instance with ⟨d', p', xs'⟩
        rw [hΦi] at hp
        simp only [oI] at hp
        rcases hp.1 with h | h <;> exact h
      have hgood : GoodP w A (next ch R ⟨Φ', .apply f n (a :: rest)⟩) ↔
          GoodP w A ⟨Φ', .apply f n (a :: rest)⟩ :=
        (next_props E hch (π := ⟨Φ', .apply f n (a :: rest)⟩) hpre
          (fun _ => ⟨dd, hR⟩) (fun _ => hoΦ')).1
      rw [next_swap hne] at hgood
      refine ⟨rF (swapK R (ch R)) Φ', f, n, a :: rest, hgood.mpr hg, ?_⟩
      rw [hRk'] at hpre ⊢
      exact swap_appInstW hpre

/-- Meeting a root keeps `Made`. -/
theorem next_made (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF (Made w A) π.frame) : HoldF (Made w A) (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact made_swap E hch hR he hF (hb he)

/-- **Canonicalizing keeps `Made`.** -/
theorem canon_made (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hF : HoldF (Made w A) π.frame) : HoldF (Made w A) π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_made E hch hr hb hF)

/-- **What `must` needs at a good place in a `Made` frame is in a `Made` frame.** -/
theorem mustNeeds_made (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (Made w A) π.frame) (h : MustNeeds w π σ) : HoldF (Made w A) σ.frame := by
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
    exact (HoldV.inst_inv
      (hold_mayOut worldCheck_made E.ranked hj (E.ranked.project hg).1 hF)).frame _

/-! ## The reads after outcomes of the world -/

theorem take_index {rs : List Place} {j : Nat} {r : Place} (h : r ∈ rs.take j) :
    ∃ i < j, rs[i]? = some r := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at hi
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte] at hi
    exact ⟨i, hij, hi⟩
  · simp [hij] at hi

/-- A read before a read after outcomes of the world is read after outcomes of the world. -/
theorem readsAfter_before {π : Place} {M : Memo} {rs : List Place} {o : Outcome} {k i : Nat}
    {r : Place} (hel : ¬ π.IsElement)
    (hch : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hs : Step w.ctx M π rs o)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o') (hi : i < k)
    (hr : rs[i]? = some r) : ReadsAfter w π r :=
  ⟨hel, hch, M, rs, o, i, hs, hr, fun j hj => hpre j (lt_trans hj hi)⟩

/-- **A read after outcomes of the world at a reached place in a `Made` frame is good and in a
`Made` frame**, given that such reads are good (`ReadsGood`). -/
theorem readsAfter_made (E : Env w A L) (hRG : ReadsGood w A) {π σ : Place}
    (hπ : OutcomeReach.Reached w A π) (hF : HoldF (Made w A) π.frame) (hr : ReadsAfter w π σ) :
    GoodP w A σ ∧ HoldF (Made w A) σ.frame := by
  refine ⟨hRG π σ hπ hr, ?_⟩
  obtain ⟨hel, hch, M, rs, o, k, hs, hk, hpre⟩ := hr
  refine step_hold_prefix (Or.inl rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun r hr hFr o' hM => ?_)
    hF hs hk
  obtain ⟨i, hi, hri⟩ := take_index hr
  exact made_mayOut E.ranked (hpre i hi r o' hri hM)
    (hRG π r hπ (readsAfter_before hel hch hs hpre hi hri)) hFr

/-! ## Every reached place -/

/-- **The places reached from a good place in a `Made` frame are good and in `Made` frames**, when
they are reached places. -/
theorem reaching_made (E : Env w A L) (hRG : ReadsGood w A) {π₀ π : Place}
    (h0 : GoodP w A π₀) (hF0 : HoldF (Made w A) π₀.frame)
    (hreach : ∀ ρ, Reaching w π₀ ρ → OutcomeReach.Reached w A ρ) (h : Reaching w π₀ π) :
    GoodP w A π ∧ HoldF (Made w A) π.frame := by
  induction h with
  | entry => exact ⟨h0, hF0⟩
  | demand _ hd ih =>
    exact ⟨(demands_props E ih.1 hd).1, demands_hold E worldCheck_made ih.1 ih.2 hd⟩
  | reads h hr ih => exact readsAfter_made E hRG (hreach _ h) ih.2 hr
  | canon hch _ hc ih => exact ⟨(canon_props E hch hc).1.mpr ih.1, canon_made E hch hc ih.2⟩
  | walk hch _ hm hw ih =>
    have hK := toRoot_keys (meets_props E hch hm).1
    exact ⟨(walk_props E hK hw).1, walk_hold E worldCheck_made hK hw⟩
  | must _ hn ih => exact ⟨(mustNeeds_props E ih.1 hn).1, mustNeeds_made E ih.1 ih.2 hn⟩

/-- **`reached_made`: every place that the query reaches is good, and its frame is made by the
world** (`Made`), given that the reads after outcomes of the world at reached places are good
(`ReadsGood`). -/
theorem reached_made (hRG : ReadsGood w A) {π : Place} (h : OutcomeReach.Reached w A π) :
    GoodP w A π ∧ HoldF (Made w A) π.frame := by
  obtain ⟨c, L', es, e, hS, hw, hT, he, hr⟩ := h
  have hreach : ∀ ρ, Reaching w e.place ρ → OutcomeReach.Reached w A ρ :=
    fun ρ hρ => ⟨c, L', es, e, hS, hw, hT, he, hρ⟩
  rcases hw with rfl | rfl
  · exact reaching_made (env_widening hS) hRG (answer_good_widening hS _ hT e he)
      (entry_made_widening hS hT he) hreach hr
  · exact reaching_made (env_accepting hS) hRG (answer_good_accepting hS _ hT e he)
      (entry_made_accepting hS hT he) hreach hr

end OutcomeChain

end Lemma.Ir
