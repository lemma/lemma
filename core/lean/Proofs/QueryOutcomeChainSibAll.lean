module
public import Proofs.QueryOutcomeChainSibNoHold

/-! Part OE of goal 5, run 28, steps (c) and (d): **the argument case** (`OutcomeSib.sib_arg`),
**`SibG` of every frame of the world** (`OutcomeSib.sib_all`) and **`ChainSibling` holds**
(`OutcomeReach.chainSibling`, no premise).

The argument case: an argument of the instance of `K` (made by an application in a frame `Φ`) is
pending in `Φ`; if it holds a frame of a sibling `i'` with the owner of `K`, `i'` is made in the
accepting world, by an application in a frame `M'` whose path has the skeleton of that of `Φ`. They
have one definition (`madeX_def`), so one owner and operators (`apply_key_unique`); `Φ` holds a frame
of `M'` with its owner, so `M'` has the path of `Φ` (`SibG Φ`, smaller) and its instance
(`madeX_unique`); then `Φ` holds an instance on the path of an application made in a frame parallel
to it, which `NoHold Φ` (`noHold_all`) rules out.

`ChainSibling`: of two places of a chain with one skeleton slot, the later is in a chain in the frame
of the earlier (`ChainTails`), which so holds its frame with its owner (`chainF_own`), and the frame
of the earlier satisfies `madeXC` (`chainHoldX`) and is good: `SibG` gives one path. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand QueryFinitePattern
  OutcomeReach

variable {w : World} {A : Annotations} {c : Ctx} {L : Limits}

/-- **The argument case of `sib_step` holds**: no argument of the instance of `K` holds a frame of a
sibling of it with the owner of `K`. -/
theorem sib_arg (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) {K : Frame}
    (hF : FrameHold.HoldF (madeXC w A c L) K)
    (IH : ∀ K' : Frame, sizeOf K' < sizeOf K → FrameHold.HoldF (madeXC w A c L) K' →
      GoodF w A K' → SibG c A L K') :
    ∀ i', skelI i' = skelI K.instance → ∀ a ∈ K.instance.arguments,
      ¬ FrameOwn.HoldT (avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) i' K.owner) a.2 →
        i'.path = K.instance.path := by
  intro i' hsk a ha hna
  exfalso
  obtain ⟨i, bs, o⟩ := K
  have hmx : MadeX w A (SrcI w A c L) i := madeX_of hF
  change a ∈ i.arguments at ha
  change skelI i' = skelI i at hsk
  change ¬ FrameOwn.HoldT (avoidO _ A _ i' o) a.2 at hna
  cases hmx with
  | root => simp [Instance.arguments] at ha
  | row => simp [Instance.arguments] at ha
  | rootRow => simp [Instance.arguments] at ha
  | @app Φ f n args hg2 hI2 hRg2 hi2 =>
    have hIa : FrameHold.HoldT (madeXC w A c L) a.2 := holdI_arg hF.instance' ha
    have hsa := List.sizeOf_lt_of_mem ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    have hH : ¬ FrameOwn.HoldF (avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) i' o) Φ :=
      fun h => hna (.pending h)
    have hF2 : FrameHold.HoldF (madeXC w A c L) Φ := by
      cases hIa with
      | pending h => exact h
    have hlt : sizeOf Φ < sizeOf (Frame.mk (appInstW Φ f n args) bs o) := by
      simp only [appInstW, Instance.arguments, Frame.mk.sizeOf_spec, Instance.mk.sizeOf_spec,
        Prod.mk.sizeOf_spec, Thunk.pending.sizeOf_spec] at hsa ⊢
      omega
    have hgA : GoodP (c.accepting A L) A ⟨Φ, .apply f n args⟩ := by
      rcases hw with rfl | rfl
      · exact goodP_wa hg2
      · exact hg2
    have hΦacc := madeX_acc hS hw hi2
    have hmade : MadeX (c.accepting A L) A (SrcC (c.accepting A L) A c L) i' := by
      by_contra hnm
      apply hH
      refine holdF_io (C := lift (madeXC w A c L)) (fun J _ X M hA hMi => ?_)
        (fun _ _ _ _ _ => trivial) (fun i0 o0 hi0 _ h1 => ?_) (liftF hF2)
      · obtain ⟨_, _, _, -, -, -, hmM⟩ := hA.1
        exact hnm (hMi.1 ▸ hmM)
      · exact hnm (h1.1 ▸ madeX_acc hS hw hi0.1)
    have hz : finPZero i'.path =
        finPZero Φ.instance.path ++ .application n :: List.replicate Φ.positions.length (.position 0) := by
      have := congrArg Prod.snd hsk
      simp only [skelI] at this
      rw [this, appInstW_path, finPZero_app_path]
    cases hmade with
    | root =>
      have := congrArg List.length hz
      simp [finPZero, Instance.path] at this
    | @row i₂ l₂ D₂ m₂ dd₂ k₂ _ _ _ _ _ =>
      change finPZero (i₂.path ++ [.label l₂, .position k₂]) = _ at hz
      rw [finPZero_row_path] at hz
      exact app_ne_trail hz.symm
    | @rootRow R₂ d₂ hR₂ =>
      obtain ⟨q, l, hq⟩ := hR₂.shape
      change finPZero R₂ = _ at hz
      rw [hq, finPZero_row_path] at hz
      exact app_ne_trail hz.symm
    | @app M' f' n' args' hg' hI' hRg' hi' =>
      change finPZero (M'.instance.path ++ [.application n'] ++ M'.positions.map Segment.position) = _
        at hz
      rw [finPZero_app_path] at hz
      obtain ⟨hzz, hn', -⟩ := trail_eq (by simp) (by simp) _ _ hz
      simp only [Segment.application.injEq] at hn'
      subst hn'
      have hd := madeX_def (env_accepting hS) hi' hΦacc hzz
      obtain ⟨Γ₁, ns₁, ops₁, a₁, ho₁⟩ := tied_apply hg'
      obtain ⟨Γ₂, ns₂, ops₂, a₂, ho₂⟩ := tied_apply hgA
      rw [hd] at ho₁
      obtain ⟨hown, hops, -, -⟩ := apply_key_unique (env_accepting hS).scope ho₁ ho₂
      have hMk : MakerOf (c.accepting A L) A (SrcC (c.accepting A L) A c L)
          (appInstW M' f' n' args') M' := ⟨f', n', args', rfl, hg', hI', hi'⟩
      have hHeld : HeldO c A L Φ M'.instance Φ.owner := by
        intro h
        apply hH
        refine holdF_io (C := avoidO (c.accepting A L) A (SrcC (c.accepting A L) A c L) M'.instance
          Φ.owner) (fun J hJ X M hA hMi => ?_) (fun _ _ _ _ _ => trivial)
          (fun i0 o0 hi0 _ h1 => ?_) h
        · have hpre : (appInstW M' f' n' args').path <+: J.path := by
            rw [← hMi.1]
            exact (prefix_of_makerOf hA.1).trans hA.2
          exact hJ _ M' ⟨hMk, hpre⟩ ⟨rfl, hown⟩
        · exact hi0 _ M' ⟨hMk, by rw [h1.1]⟩ ⟨rfl, hown⟩
      have hpath := IH Φ hlt hF2 (goodP_frame hg2) M'.instance hHeld (Prod.ext hd hzz)
      have hMeq : M'.instance = Φ.instance :=
        madeX_unique (env_accepting hS) (pinS_srcC hS (.inr rfl) pinCross) hi' hΦacc hpath
      have hNH := noHold_all hS hw Φ hF2 (goodP_frame hg2) _ M' [] M'.bound hMk hMeq hown rfl hops
      apply hH
      refine holdF_io (C := avoidI (appInstW M' f' n' args')) (fun J hJ X M hA hMi => ?_)
        (fun _ _ _ _ _ => trivial) (fun i0 o0 hi0 _ h1 => ?_) hNH
      · exact hJ (by rw [← hMi.1]; exact (prefix_of_makerOf hA.1).trans hA.2)
      · exact hi0 (by rw [h1.1])

/-- **`SibG` of every frame of the world that satisfies `madeXC` and is good.** -/
theorem sib_all (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) (K : Frame)
    (hF : FrameHold.HoldF (madeXC w A c L) K) (hg : GoodF w A K) : SibG c A L K := by
  suffices h : ∀ n (K : Frame), sizeOf K < n → FrameHold.HoldF (madeXC w A c L) K →
      GoodF w A K → SibG c A L K from h _ K (Nat.lt_succ_self _) hF hg
  intro n
  induction n with
  | zero => intro K h; omega
  | succ n ih =>
    intro K hlt hF hg
    have IH : ∀ K' : Frame, sizeOf K' < sizeOf K → FrameHold.HoldF (madeXC w A c L) K' →
        GoodF w A K' → SibG c A L K' := fun K' h' => ih K' (by omega)
    exact sib_step hS hw hF hg IH (sib_arg hS hw hF IH)

/-! ## A frame holds the frames of the chains in it -/

mutual

theorem chainT_own {C : FrameOwn.Check} {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    FrameOwn.HoldT C t → ∀ ρ ∈ cs, FrameOwn.HoldF C ρ.frame :=
  match h with
  | .ready h => fun ht => by
    cases ht with
    | ready hv => exact chainV_own h hv
  | .pending h => fun ht ρ hρ => by
    cases ht with
    | pending hF =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact hF
      · exact chainF_own h hF ρ hρ

theorem chainV_own {C : FrameOwn.Check} {v : Value} {cs : List Place} (h : ChainV v cs) :
    FrameOwn.HoldV C v → ∀ ρ ∈ cs, FrameOwn.HoldF C ρ.frame :=
  match h with
  | .lo h => fun hv => chainV_own h hv.range_inv.1
  | .hi h => fun hv => chainV_own h hv.range_inv.2
  | .list ht h => fun hv => chainT_own h (hv.list_inv _ ht)
  | .inst h => fun hv => chainI_own h hv.inst_inv
  | .row hr h => fun hv => by
    cases hv with
    | keyed h1 _ => exact chainI_own h (h1 _ hr)
  | .key hr hx h => fun hv => by
    cases hv with
    | keyed _ h2 => exact chainV_own h (h2 _ hr _ hx)

theorem chainI_own {C : FrameOwn.Check} {i : Instance} {cs : List Place} (h : ChainI i cs) :
    FrameOwn.HoldI C i → ∀ ρ ∈ cs, FrameOwn.HoldF C ρ.frame :=
  match h with
  | .arg ha h => fun hi => by
    cases hi with
    | mk _ hs => exact chainT_own h (hs _ ha)

/-- **A frame that satisfies a check with owners holds the frames of the chains in it.** -/
theorem chainF_own {C : FrameOwn.Check} {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    FrameOwn.HoldF C Φ → ∀ ρ ∈ cs, FrameOwn.HoldF C ρ.frame :=
  match h with
  | .nil => fun _ _ hρ => absurd hρ List.not_mem_nil
  | .inst h => fun hF => chainI_own h hF.instance'
  | .bind hb _ h => fun hF => chainT_own h (hF.bound _ hb)

end

/-- Two members of a list are one, or one is before the other. -/
theorem mem_order {α : Type} {x y : α} :
    ∀ {cs : List α}, x ∈ cs → y ∈ cs → x = y ∨ (∃ xs ys, cs = xs ++ x :: ys ∧ y ∈ ys) ∨
      (∃ xs ys, cs = xs ++ y :: ys ∧ x ∈ ys)
  | [], hx, _ => absurd hx List.not_mem_nil
  | z :: cs, hx, hy => by
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨[], cs, rfl, hy'⟩)
    · exact Or.inr (Or.inr ⟨[], cs, rfl, hx'⟩)
    · rcases mem_order hx' hy' with h | ⟨xs, ys, he, h⟩ | ⟨xs, ys, he, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨z :: xs, ys, by rw [he]; rfl, h⟩)
      · exact Or.inr (Or.inr ⟨z :: xs, ys, by rw [he]; rfl, h⟩)

end OutcomeSib

namespace OutcomeReach

open OutcomeChain OutcomeChain.MadeXProof OutcomeSib

variable {w : World} {A : Annotations}

/-- **`ChainSibling` holds** (run 28, no premise): two places of a chain in what the rule of a
reached place takes from its frame or makes with one skeleton slot have one path. -/
theorem chainSibling : ChainSibling w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨c, L', hS, hw, hH⟩ := chainHoldX π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  obtain ⟨L, HT⟩ := RankPrefix.reached_hyp hπ
  have hO := (QueryDepthW.Rank.stepR HT hs hg (RankPrefix.rkMemo_of HT hv)).2
  refine ((hH.and (chainsHold_good_of hg hO hs)).and (chainsHold_tails M π)).imp
    fun cs ⟨⟨hF, hgd⟩, hcs⟩ => ?_
  have key : ∀ xs ρ ys σ, cs = xs ++ ρ :: ys → σ ∈ ys → sslot ρ = sslot σ →
      σ.frame.instance.path = ρ.frame.instance.path := by
    intro xs ρ ys σ he hσ hsl
    have hρ : ρ ∈ cs := by rw [he]; simp
    have hown : ρ.frame.owner = σ.frame.owner := congrArg (fun x => x.2.1) hsl
    have hheld : HeldO c A L' ρ.frame σ.frame.instance ρ.frame.owner := fun hA =>
      (chainF_own (hcs xs ρ ys he) hA σ hσ).owns ⟨rfl, hown.symm⟩
    exact sib_all hS hw ρ.frame (hF ρ hρ) (goodP_frame (hgd ρ hρ)) σ.frame.instance hheld
      (congrArg Prod.fst hsl).symm
  intro ρ hρ σ hσ hsl
  rcases mem_order hρ hσ with rfl | ⟨xs, ys, he, h⟩ | ⟨xs, ys, he, h⟩
  · rfl
  · exact (key xs ρ ys σ he h hsl).symm
  · exact key xs σ ys ρ he h hsl.symm

/-- **`WorldDepth` holds** (run 28, no premise). -/
theorem worldDepth : WorldDepth w A :=
  worldDepth_of_sibling chainSibling

/-- **What the demand of the query rests on holds** (run 28, no premise). -/
theorem reachedThrough : ReachedThrough w A :=
  reachedThrough_of_sibling chainSibling

end OutcomeReach

end Lemma.Ir
