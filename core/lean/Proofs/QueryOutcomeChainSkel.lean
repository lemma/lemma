module

public import Proofs.QueryOutcomeChainMadeX
public import Proofs.QueryOutcomePinCross
public import Proofs.QueryFinitePatternBase
public import Proofs.QueryOutcomeProgressWorld

/-! Part OE of goal 5, run 25: **the chains counted by skeletons** (`worldDepth_of_sibling`).

Run 24a showed that one chain may hold two instances made by one application at one maker instance
at two positions (`QueryOutcomeChainF2SelfCex`, program `PX`), so that no closure of the instances of
a chain has one instance per maker and key (`Closure.one`, `ClosureP.one`, (F2) are false there).
The count of a chain is therefore made one level coarser: an instance is counted by its skeleton, its
definition and its path with every position forgotten (`skelI`, `QueryFinitePattern.finPZero`).

- The skeletons of the instances on the way to the instances of a chain (`closS`) are at most
  `framesOf d` of each definition `d` (`card_skel_le`): an application skeleton is told by the skeleton
  of its maker instance and the key of the application (the positions of its path are forgotten, and
  their number is that of the operators of the key), so the count of `card_le_framesOfP` carries over
  with no premise on the paths of the chain (no (F1), no (F2), no maker chosen).
- A chain whose places are told apart by their skeleton slot (`sslot`: the skeleton of the instance,
  the owner, the operators and the expression) has at most `Program.bound` places
  (`length_le_boundK`), as `length_le_bound`.

So `WorldDepth` follows from `ChainSkel` (the places of a chain are told apart by `sslot`), and
`ChainSkel` from (F1) (`chainMadeX`, `pinCross`), Claim A (`chainNoFork_reached`) and one premise,
`ChainSibling`: two places of a chain with one skeleton slot have one path. In `PX` the two places of
the chain in `K_1` and `K_2` have other keys (`r` and `u` of `E`), so `ChainSibling` holds there. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open BoundProof Ren Demand FramesSitedProof QueryFinitePattern

variable {w : World} {A : Annotations}

/-! ## Skeletons -/

/-- The skeleton of an instance: its definition and its path with every position forgotten. -/
def skelI (i : Instance) : Nat × Key := (i.definition, finPZero i.path)

/-- The skeleton slot of a place: the skeleton of its instance, the owner, the operators and the
expression. -/
def sslot (ρ : Place) : (Nat × Key) × Option Nat × List Expr × Expr :=
  (skelI ρ.frame.instance, ρ.frame.owner, ρ.frame.operators, ρ.expr)

theorem finPZero_append (p q : Key) : finPZero (p ++ q) = finPZero p ++ finPZero q := by
  simp [finPZero]

theorem finPZero_positions (ps : List Nat) :
    finPZero (ps.map Segment.position) = List.replicate ps.length (.position 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [show (Segment.position p :: ps.map Segment.position) =
      [Segment.position p] ++ ps.map Segment.position from rfl, finPZero_append, ih]
    rfl

/-- The skeleton of an application instance is told by the skeleton of the path of its maker, the
application and the number of the operators of the maker frame. -/
theorem skelI_app (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)) :
    skelI (appInstW Φ f n args) = (f, finPZero Φ.instance.path ++ [.application n] ++
      List.replicate Φ.positions.length (.position 0)) := by
  simp only [skelI, appInstW_path, finPZero_append, finPZero_positions]
  rfl

/-! ## A closure without the one-per-slot condition -/

/-- **A closure of instances by the paths of the makers**, without `ClosureP.one`. -/
structure ClosureK (w : World) (A : Annotations) (N : Nat) (S T : Finset Instance) : Prop where
  rows : ∀ d, (T.filter (·.definition = d)).card ≤
    if w.ctx.prog.RequestRows A d then 2 * N else 0
  cases : ∀ j ∈ S, j = .mk w.ctx.prog.root [] [] ∨ j ∈ T ∨
    ∃ ρ, MakesIn w A j ρ ∧ ∃ I ∈ S, I.path = ρ.frame.instance.path ∧
      I.definition = ρ.frame.instance.definition

/-- The maker slot of a skeleton of `S` that some application instance of `S` has: the skeleton of
an instance of `S` with the path and definition of the maker instance, the owner, the operators and
the expression of the maker. -/
def SkMaker (w : World) (A : Annotations) (S : Finset Instance) (x : Nat × Key)
    (y : (Nat × Key) × Option Nat × List Expr × Expr) : Prop :=
  ∃ j ∈ S, skelI j = x ∧ ∃ ρ I, MakerIn w A S j ρ I ∧
    y = (skelI I, ρ.frame.owner, ρ.frame.operators, ρ.expr)

noncomputable def skMaker (w : World) (A : Annotations) (S : Finset Instance) (x : Nat × Key) :
    (Nat × Key) × Option Nat × List Expr × Expr :=
  if h : ∃ y, SkMaker w A S x y then Classical.choose h else (x, none, [], .self)

theorem skMaker_spec {S : Finset Instance} {x : Nat × Key} (h : ∃ y, SkMaker w A S x y) :
    SkMaker w A S x (skMaker w A S x) := by
  simp only [skMaker, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Two application skeletons with one maker slot are one. -/
theorem skMaker_inj {S : Finset Instance} {x₁ x₂ : Nat × Key} {y : (Nat × Key) × Option Nat × List Expr × Expr}
    (h₁ : SkMaker w A S x₁ y) (h₂ : SkMaker w A S x₂ y) : x₁ = x₂ := by
  obtain ⟨j₁, -, rfl, ρ₁, I₁, ⟨⟨f₁, n₁, args₁, he₁, -, rfl⟩, -, hp₁, hd₁⟩, rfl⟩ := h₁
  obtain ⟨j₂, -, rfl, ρ₂, I₂, ⟨⟨f₂, n₂, args₂, he₂, -, rfl⟩, -, hp₂, hd₂⟩, hy⟩ := h₂
  simp only [Prod.mk.injEq] at hy
  obtain ⟨hsk, -, hop, hex⟩ := hy
  rw [he₁, he₂] at hex
  cases hex
  have hz : finPZero ρ₁.frame.instance.path = finPZero ρ₂.frame.instance.path := by
    have := congrArg Prod.snd hsk
    simp only [skelI] at this
    rw [← hp₁, ← hp₂]
    exact this
  have hlen : ρ₁.frame.positions.length = ρ₂.frame.positions.length := by
    have := congrArg List.length hop
    simpa [Frame.positions, Frame.operators] using this
  rw [skelI_app, skelI_app, hz, hlen]

/-- **The skeletons of a closure are at most `framesOf d` of each definition `d`.** -/
theorem card_skel_le (hsc : Scoped w.ctx.prog A) {N : Nat} {S T : Finset Instance}
    (hC : ClosureK w A N S T) :
    ∀ d, ((S.image skelI).filter (·.1 = d)).card ≤ w.ctx.prog.framesOf A N d := by
  suffices H : ∀ m d, w.ctx.prog.definitions.length - w.ctx.prog.dnum A d = m →
      ((S.image skelI).filter (·.1 = d)).card ≤ w.ctx.prog.framesOf A N d from
    fun d => H _ d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hm
  rw [framesOf_eq hsc N d]
  unfold stepFrames
  let T1 : Finset (Nat × Key) := if d = w.ctx.prog.root then {(w.ctx.prog.root, [])} else ∅
  let T2 : Finset (Nat × Key) := ((S.image skelI).filter (·.1 = d)).filter
    fun x => ∃ y, SkMaker w A S x y
  let T3 : Finset (Nat × Key) := (T.filter (·.definition = d)).image skelI
  have hsub : (S.image skelI).filter (·.1 = d) ⊆ T1 ∪ T2 ∪ T3 := by
    intro x hx
    have hxd := (Finset.mem_filter.mp hx).2
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    rcases hC.cases j hjS with rfl | hT | ⟨ρ, hM, I, hI, hIp, hId⟩
    · have : d = w.ctx.prog.root := hxd.symm
      simp [T1, this, skelI, finPZero, Instance.definition, Instance.path]
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hT, hxd⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hx, _, j, hjS, rfl, ρ, I, ⟨hM, hI, hIp, hId⟩, rfl⟩))
  have h1 : T1.card ≤ if d = w.ctx.prog.root then 1 else 0 := by
    by_cases h : d = w.ctx.prog.root <;> simp [T1, h]
  have h3 : T3.card ≤ if w.ctx.prog.RequestRows A d then 2 * N else 0 :=
    Finset.card_image_le.trans (hC.rows d)
  let Ls : List ((Nat × Key) × Option Nat × List Expr × Expr) :=
    (w.ctx.prog.definitions.zipIdx).flatMap fun pD =>
      ((S.image skelI).filter (·.1 = pD.2)).toList.flatMap fun s =>
        (keysApply A pD.2 pD.1 d).map fun k => (s, k)
  have hinj : (T2.toList.map (skMaker w A S)).Nodup := by
    refine List.Nodup.map_on (fun x₁ h₁ x₂ h₂ he => ?_) (Finset.nodup_toList T2)
    rw [Finset.mem_toList] at h₁ h₂
    have s₁ := skMaker_spec (Finset.mem_filter.mp h₁).2
    have s₂ := skMaker_spec (Finset.mem_filter.mp h₂).2
    rw [he] at s₁
    exact skMaker_inj s₁ s₂
  have hsubL : T2.toList.map (skMaker w A S) ⊆ Ls := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [Finset.mem_toList] at hx
    have hxd := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    obtain ⟨j, -, rfl, ρ, I, ⟨⟨f, n, args, he, hg, hj'⟩, hIS, -, hId⟩, hs⟩ :=
      skMaker_spec (Finset.mem_filter.mp hx).2
    have hf : f = d := by rw [← hxd, hj']; rfl
    subst hf
    obtain ⟨-, -, p, Γ, ns, ops, a, hp, ho, -, -⟩ := (by cases hg with | mk ht _ => exact ht :
      ∃ r l, TiedW w A ρ r l)
    obtain ⟨D, hD, hk⟩ := occR_key ho
    subst hp
    rw [hs]
    refine List.mem_flatMap.mpr ⟨(D, ρ.frame.instance.definition),
      List.mem_zipIdx_iff_getElem?.mpr hD, List.mem_flatMap.mpr ⟨skelI I, ?_,
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hk, ?_⟩, rfl⟩⟩⟩
    · rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I, hIS, rfl⟩, hId⟩
    · simp only [he, isApplyE, decide_true]
  have hLs : Ls.length ≤ ((w.ctx.prog.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (w.ctx.prog.framesOf A N p.2) r.2 r.1).filter (isApplyOf d)).map
          (·.2.1)).flatten.sum).sum := by
    simp only [Ls]
    rw [List.length_flatMap]
    refine sum_le_sum_of_le fun pD hpD => ?_
    rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, Finset.length_toList,
      smul_eq_mul]
    obtain ⟨D, p⟩ := pD
    have hD : w.ctx.prog.definitions[p]? = some D := List.mem_zipIdx_iff_getElem?.mp hpD
    by_cases hK : keysApply A p D d = []
    · rw [hK]
      simp
    · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hK
      obtain ⟨r, hr, o, ho, n, args, hof⟩ := keysApply_occ hk
      have hlt := BoundProof.apply_lt hsc hD hr 0 ho hof
      have hpL : p < w.ctx.prog.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
      have hpn := w.ctx.prog.dnum_lt_length hsc hpL
      have hSp := ih (w.ctx.prog.definitions.length - w.ctx.prog.dnum A p) (by omega) p rfl
      exact (Nat.mul_le_mul_right _ hSp).trans (keysApply_frames_le A p D d _)
  have h2 : T2.card ≤ ((w.ctx.prog.definitions.zipIdx).map fun p =>
      ((p.1.roots A p.2).map fun r =>
        ((Expr.occ (w.ctx.prog.framesOf A N p.2) r.2 r.1).filter (isApplyOf d)).map
          (·.2.1)).flatten.sum).sum := by
    have := (List.subperm_of_subset hinj hsubL).length_le
    rw [List.length_map, Finset.length_toList] at this
    exact this.trans hLs
  calc ((S.image skelI).filter (·.1 = d)).card ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card + T3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-! ## The closure of a chain, without (F1) and (F2) -/

/-- **The closure of a chain whose instances are made is a closure by paths without
`ClosureP.one`** (the fields `rows` and `cases` of `closureP_of_paths`, which use no `PathsOK`). -/
theorem closureK_of {c : Ctx} {N : Nat} (hI : c.Intake N) {cs : List Place} {σ : Place}
    (hlast : ∃ zs, cs = zs ++ [σ]) (hcs : ChainTails cs)
    (hF : ∀ ρ ∈ cs, HoldF (madeC w A c.req) ρ.frame)
    (hN : Key.rows σ.frame.instance.path ≤ N) :
    ClosureK w A N (closS w A c.req cs) (closT w A c.req cs) where
  rows d := by
    refine closure_rows hI hlast hcs (fun ρ hρ => regionL_of_madeC (hF ρ hρ)) hN
      (fun j hj => (Finset.mem_filter.mp hj).2) (fun j hj => ?_) d
    exact (ancs_props (fun ρ hρ => (hF ρ hρ).instance'.holds.2)
      (mem_closS (Finset.mem_filter.mp hj).1).1).1
  cases j hj := by
    have hM : ∀ ρ ∈ cs, MadeI w A c.req ρ.frame.instance := fun ρ hρ => (hF ρ hρ).instance'.holds.2
    obtain ⟨hja, -⟩ := mem_closS hj
    obtain ⟨-, hmj, hsub⟩ := ancs_props hM hja
    cases hmj with
    | root => exact Or.inl rfl
    | row hr hk =>
      exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hj, by unfold RowOf; exact ⟨_, _, _, _, rfl, hr, hk⟩⟩))
    | @app Φ f n args hg hR hi =>
      refine Or.inr (Or.inr ?_)
      have h : ∃ Φ', AppMade w A c.req (appInstW Φ f n args) Φ' :=
        ⟨Φ, by unfold AppMade; exact ⟨f, n, args, rfl, hg, hR, hi⟩⟩
      obtain ⟨f', n', args', he, hg', -, -⟩ := Classical.choose_spec h
      have hmem : (Classical.choose h).instance ∈ ancs w A c.req cs := by
        refine hsub ?_
        rw [anc_eq, dite_eq_left_of_eq_true (eq_true h)]
        exact List.mem_cons_of_mem _ (self_mem_anc _ _)
      refine ⟨⟨Classical.choose h, .apply f' n' args'⟩, by unfold MakesIn; exact ⟨f', n', args', rfl, hg', he⟩, _,
        rep_mem_closS hmem, ?_⟩
      obtain ⟨-, h2, h3⟩ := rep_spec (w := w) (A := A) (rq := c.req) (cs := cs) ⟨_, hmem, rfl, rfl⟩
      exact ⟨h2, h3⟩

/-- The skeleton of an instance of a chain is a skeleton of its closure (the instance of the closure
with its path and definition). -/
theorem chain_skel_mem {rq : Key → Option ReqVal} {cs : List Place} {ρ : Place} (hρ : ρ ∈ cs) :
    skelI ρ.frame.instance ∈ (closS w A rq cs).image skelI := by
  have hm := inst_mem_ancs (w := w) (A := A) (rq := rq) hρ
  obtain ⟨-, h2, h3⟩ := rep_spec (w := w) (A := A) (rq := rq) (cs := cs) ⟨_, hm, rfl, rfl⟩
  refine Finset.mem_image.mpr ⟨_, rep_mem_closS hm, ?_⟩
  simp only [skelI, h2, h3]

/-! ## The count of one chain by skeleton slots -/

/-- The skeletons of the definition `d` of the instances of the places of `cs`. -/
noncomputable def skOn (cs : List Place) (d : Nat) : Finset (Nat × Key) :=
  ((cs.map fun ρ => skelI ρ.frame.instance).filter (·.1 = d)).toFinset

/-- The pairs of a counted skeleton of a definition and a key of it. -/
noncomputable def slotsK (P : Program) (A : Annotations) (cs : List Place) :
    List ((Nat × Key) × Option Nat × List Expr × Expr) :=
  (P.definitions.zipIdx).flatMap fun p => (skOn cs p.2).toList.flatMap fun s =>
    (keysOf A p.2 p.1).map fun k => (s, k)

theorem slotsK_length_le {P : Program} {A : Annotations} {N : Nat} {cs : List Place}
    (hB : ∀ d, (skOn cs d).card ≤ P.framesOf A N d) : (slotsK P A cs).length ≤ P.bound A N := by
  unfold slotsK Program.bound
  rw [List.length_flatMap, ← List.sum_map_add]
  refine sum_le_sum_of_le fun p _ => ?_
  rw [List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, Finset.length_toList,
    smul_eq_mul]
  rw [keysOf_length A p.2 p.1 (P.framesOf A N p.2), Nat.mul_add]
  refine Nat.add_le_add ?_ ?_
  · refine (Nat.mul_le_mul_right _ (hB p.2)).trans ?_
    exact sum_mul_le_sum
  · exact Nat.mul_le_mul_right _ (hB p.2)

/-- **The count of one chain by skeleton slots**: a duplicate-free list of tied places told apart by
their skeleton slots, with at most `framesOf d` skeletons of each definition `d`, has at most
`Program.bound` places. -/
theorem length_le_boundK {N : Nat} {cs : List Place} (hn : cs.Nodup)
    (ht : ∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l) (hA : ∀ ρ ∈ cs, ∀ σ ∈ cs, sslot ρ = sslot σ → ρ = σ)
    (hB : ∀ d, (skOn cs d).card ≤ w.ctx.prog.framesOf A N d) :
    cs.length ≤ w.ctx.prog.bound A N := by
  have hinj : (cs.map sslot).Nodup :=
    List.Nodup.map_on (fun ρ hρ σ hσ he => hA ρ hρ σ hσ he) hn
  have hsub : cs.map sslot ⊆ slotsK w.ctx.prog A cs := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, l, d, Γ, ns, ops, a, hd, ho, -, -⟩ := ht ρ hρ
    obtain ⟨D, hD, hk⟩ := occR_key ho
    subst hd
    refine List.mem_flatMap.mpr ⟨(D, ρ.frame.instance.definition),
      List.mem_zipIdx_iff_getElem?.mpr hD, List.mem_flatMap.mpr ⟨skelI ρ.frame.instance, ?_,
        List.mem_map.mpr ⟨_, hk, rfl⟩⟩⟩
    rw [Finset.mem_toList]
    unfold skOn
    rw [List.mem_toFinset]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ρ, hρ, rfl⟩, by simp [skelI]⟩
  have := (List.subperm_of_subset hinj hsub).length_le
  rw [List.length_map] at this
  exact this.trans (slotsK_length_le hB)

/-- The skeletons of a chain are at most those of its closure. -/
theorem skOn_le (hsc : Scoped w.ctx.prog A) {N : Nat} {rq : Key → Option ReqVal} {cs : List Place}
    (hC : ClosureK w A N (closS w A rq cs) (closT w A rq cs)) (d : Nat) :
    (skOn cs d).card ≤ w.ctx.prog.framesOf A N d := by
  refine (Finset.card_le_card ?_).trans (card_skel_le hsc hC d)
  intro x hx
  unfold skOn at hx
  rw [List.mem_toFinset] at hx
  obtain ⟨hx, hxd⟩ := List.mem_filter.mp hx
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
  exact Finset.mem_filter.mpr ⟨chain_skel_mem hρ, by simpa using hxd⟩

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the places of a chain are told apart by their skeleton slots)**: at a reached place
that is no unknown element and no list operator whose list may change, for a step of its rule over
outcomes of the world, two places of a chain in what the rule takes from its frame or makes with one
skeleton slot are one. -/
def ChainSkel (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, ∀ σ ∈ cs, sslot ρ = sslot σ → ρ = σ) M π

/-- **`WorldDepth` from the skeleton slots of the chains.** -/
theorem worldDepth_of_skel (h : ChainSkel w A) : WorldDepth w A := by
  refine worldDepth_of_chainRoom ?_
  intro π M rs o hπ hel hch hs hv
  rw [reached_depthLimit hπ]
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hsc := H.setup.planned.haccepted.hscope
  have hg := reached_good hπ
  have hO := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).2
  obtain ⟨c, L', hS, hw, hmade⟩ := chainsHold_madeC hπ hs hv
  have hrl : w.rowLimit = L'.rows := by rcases hw with rfl | rfl <;> rfl
  refine chainCounts_of_hold ((((h π M rs o hπ hel hch hs hv).and hmade).and
    (chainsHold_good_of hg hO hs)).and (chainsHold_tails M π)) ?_
  intro cs hn _ ⟨⟨⟨hA, hF⟩, hgd⟩, hcs⟩
  have ht : ∀ ρ ∈ cs, ∃ r l, TiedW w A ρ r l := fun ρ hρ => by
    cases hgd ρ hρ with | mk ht _ => exact ht
  rcases List.eq_nil_or_concat cs with rfl | ⟨zs, σ, rfl⟩
  · simp
  · have hσ : σ ∈ zs.concat σ := by simp
    have hN : Key.rows σ.frame.instance.path ≤ L'.rows := by
      have := QueryDepthW.Rank.RKR.goodI_rows (goodF_inst (goodP_frame (hgd σ hσ)))
      rwa [hrl] at this
    rw [hrl]
    exact length_le_boundK hn ht hA
      (skOn_le hsc (closureK_of hS.intake ⟨zs, by simp⟩ hcs hF hN))

/-- **Premise (siblings)**: at a reached place that is no unknown element and no list operator whose
list may change, for a step of its rule over outcomes of the world, two places of a chain in what the
rule takes from its frame or makes with one skeleton slot (one definition, owner, operators and
expression, and paths equal up to their positions) have one path. -/
def ChainSibling (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, ∀ σ ∈ cs, sslot ρ = sslot σ →
      ρ.frame.instance.path = σ.frame.instance.path) M π

/-- **`ChainSkel` from the siblings**: one path and definition give one instance ((F1), from
`chainMadeX` and `pinCross`), and one instance, owner, operators and expression give one place
(Claim A, `chainNoFork_reached`). -/
theorem chainSkel_of_sibling (h : ChainSibling w A) : ChainSkel w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨c, L', hS, hw, hM⟩ := chainMadeX π M rs o hπ hel hch hs hv
  have E : Env w A L' := by rcases hw with rfl | rfl; exacts [env_widening hS, env_accepting hS]
  refine (((hM.and (h π M rs o hπ hel hch hs hv)).and (chainNoFork_reached π M rs o hπ hel hch hs hv)).and
    (chainsHold_tails M π)).imp fun cs ⟨⟨⟨hm, hsib⟩, hnf⟩, hcs⟩ => ?_
  intro ρ hρ σ hσ he
  have hF1 := pathsOK₁_of_madeX E (pinS_srcC hS hw pinCross) hm
  have hp := hsib ρ hρ σ hσ he
  simp only [sslot, skelI, Prod.mk.injEq] at he
  obtain ⟨⟨hd, -⟩, ho, hop, hex⟩ := he
  exact oneSlot_of_noFork hcs hnf ρ hρ σ hσ (hF1 ρ hρ σ hσ hp hd) ho hop hex

/-- **`WorldDepth` from the siblings.** -/
theorem worldDepth_of_sibling (h : ChainSibling w A) : WorldDepth w A :=
  worldDepth_of_skel (chainSkel_of_sibling h)

/-- **What the demand of the query rests on, from the siblings** (`reachedThrough_of_depth`). -/
theorem reachedThrough_of_sibling (h : ChainSibling w A) : ReachedThrough w A :=
  reachedThrough_of_depth (worldDepth_of_sibling h)

end OutcomeReach

end Lemma.Ir
