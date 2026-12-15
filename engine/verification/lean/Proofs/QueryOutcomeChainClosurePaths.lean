module

public import Proofs.QueryOutcomeChainClosureRows
public import Proofs.QueryOutcomeChainClosureReach
public import Proofs.QueryOutcomeChainReachHoldEnd

/-! Part OE of goal 5, run 20: **Claim B from the paths of the chains** (`chainFrames_of_paths`,
`worldDepth_of_paths`), with no choice of makers.

Run 19 found that a no-argument instance does not determine its maker, so that a closure built from
any maker of it may hold two instances made at one slot. This file counts one level up by the path
and the definition of the maker instead of the maker instance (`ClosureP`): every instance of `S` is
the root, a row of `T`, or made by an application at a good place whose instance has the path and the
definition of an instance of `S`; and two instances of `S` made at places with one path, definition,
owner, operators and expression (`pslot`) are one. The count of `card_le_framesOf` carries over
(`card_le_framesOfP`).

Such a closure exists for every chain whose instances satisfy `PathsOK` (`closureP_of_paths`):

- (F1) two instances of the chain with one path and one definition are one;
- (F2) the paths of two instances of the chain do not branch in the positions that follow one
  application after one key.

It is built with no choice that matters: the instances that `MadeI` makes on the way to each instance of
the chain (`anc`, the maker of each application instance taken by `Classical.choose`), with one of
them for each path and definition (`rep`, an instance of the chain when there is one). The rows are
counted by `closure_rows`. Two instances made at places with one `pslot` have one path by (F2), so
they are one (one instance per path and definition).

What is left is the premise `ChainPaths` (`PathsOK` for every chain at a reached place). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open BoundProof Ren Demand FramesSitedProof

variable {w : World} {A : Annotations}

/-! ## A closure counted by the paths of the makers -/

/-- The slot of a place by the path of its instance: the path and the definition of the instance of
its frame, the owner, the operators and the expression. -/
def pslot (ρ : Place) : Key × Nat × Option Nat × List Expr × Expr :=
  (ρ.frame.instance.path, ρ.frame.instance.definition, ρ.frame.owner, ρ.frame.operators, ρ.expr)

/-- **A closure of instances by the paths of the makers**: every instance of `S` is the root, one
of the rows `T` (at most `2 * N` of each definition, none unless a member open to the request is a
list of them), or made by an application at a good place whose instance has the path and the
definition of an instance of `S`; and two instances of `S` made at places with one `pslot` are one. -/
structure ClosureP (w : World) (A : Annotations) (N : Nat) (S T : Finset Instance) : Prop where
  rows : ∀ d, (T.filter (·.definition = d)).card ≤
    if w.ctx.prog.RequestRows A d then 2 * N else 0
  cases : ∀ j ∈ S, j = .mk w.ctx.prog.root [] [] ∨ j ∈ T ∨
    ∃ ρ, MakesIn w A j ρ ∧ ∃ I ∈ S, I.path = ρ.frame.instance.path ∧
      I.definition = ρ.frame.instance.definition
  one : ∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ ρ₁ ρ₂, MakesIn w A j₁ ρ₁ → MakesIn w A j₂ ρ₂ →
    pslot ρ₁ = pslot ρ₂ → j₁ = j₂

/-- A maker of an instance of `S` whose instance has the path and definition of an instance of `S`. -/
def MakerIn (w : World) (A : Annotations) (S : Finset Instance) (j : Instance) (ρ : Place)
    (I : Instance) : Prop :=
  MakesIn w A j ρ ∧ I ∈ S ∧ I.path = ρ.frame.instance.path ∧
    I.definition = ρ.frame.instance.definition

/-- The slot of a maker of an instance of `S`, at the instance of `S` with its path and definition. -/
noncomputable def makerSlotP (w : World) (A : Annotations) (S : Finset Instance) (j : Instance) :
    Instance × Option Nat × List Expr × Expr :=
  if h : ∃ ρ I, MakerIn w A S j ρ I then
    ((Classical.choose (Classical.choose_spec h)), (Classical.choose h).frame.owner,
      (Classical.choose h).frame.operators, (Classical.choose h).expr)
  else (j, none, [], .self)

theorem makerSlotP_spec {S : Finset Instance} {j : Instance} (h : ∃ ρ I, MakerIn w A S j ρ I) :
    ∃ ρ I, MakerIn w A S j ρ I ∧
      makerSlotP w A S j = (I, ρ.frame.owner, ρ.frame.operators, ρ.expr) := by
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h), ?_⟩
  simp only [makerSlotP, h, ↓reduceDIte]

/-- **A closure by paths has at most `framesOf d` instances of each definition `d`.** -/
theorem card_le_framesOfP (hsc : Scoped w.ctx.prog A) {N : Nat} {S T : Finset Instance}
    (hC : ClosureP w A N S T) :
    ∀ d, (S.filter (·.definition = d)).card ≤ w.ctx.prog.framesOf A N d := by
  suffices H : ∀ m d, w.ctx.prog.definitions.length - w.ctx.prog.dnum A d = m →
      (S.filter (·.definition = d)).card ≤ w.ctx.prog.framesOf A N d from
    fun d => H _ d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hm
  rw [framesOf_eq hsc N d]
  unfold stepFrames
  let T1 : Finset Instance := if d = w.ctx.prog.root then {.mk w.ctx.prog.root [] []} else ∅
  let T2 : Finset Instance := (S.filter (·.definition = d)).filter
    fun j => ∃ ρ I, MakerIn w A S j ρ I
  let T3 : Finset Instance := T.filter (·.definition = d)
  have hsub : S.filter (·.definition = d) ⊆ T1 ∪ T2 ∪ T3 := by
    intro j hj
    have hjS := (Finset.mem_filter.mp hj).1
    have hjd := (Finset.mem_filter.mp hj).2
    rcases hC.cases j hjS with rfl | hT | ⟨ρ, hM, I, hI, hIp, hId⟩
    · have : d = w.ctx.prog.root := hjd.symm
      simp [T1, this]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hjd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hj, ρ, I, hM, hI, hIp, hId⟩))
  have h1 : T1.card ≤ if d = w.ctx.prog.root then 1 else 0 := by
    by_cases h : d = w.ctx.prog.root <;> simp [T1, h]
  let Ls : List (Instance × Option Nat × List Expr × Expr) :=
    (w.ctx.prog.definitions.zipIdx).flatMap fun pD =>
      (S.filter (·.definition = pD.2)).toList.flatMap fun mI =>
        (keysApply A pD.2 pD.1 d).map fun k => (mI, k)
  have hinj : (T2.toList.map (makerSlotP w A S)).Nodup := by
    refine List.Nodup.map_on (fun j₁ h₁ j₂ h₂ he => ?_) (Finset.nodup_toList T2)
    rw [Finset.mem_toList] at h₁ h₂
    obtain ⟨ρ₁, I₁, ⟨hm₁, -, hp₁, hd₁⟩, hs₁⟩ := makerSlotP_spec (Finset.mem_filter.mp h₁).2
    obtain ⟨ρ₂, I₂, ⟨hm₂, -, hp₂, hd₂⟩, hs₂⟩ := makerSlotP_spec (Finset.mem_filter.mp h₂).2
    rw [hs₁, hs₂] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, ho, hop, hex⟩ := he
    refine hC.one j₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
      j₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1 ρ₁ ρ₂ hm₁ hm₂ ?_
    simp only [pslot, Prod.mk.injEq]
    exact ⟨hp₁.symm.trans hp₂, hd₁.symm.trans hd₂, ho, hop, hex⟩
  have hsubL : T2.toList.map (makerSlotP w A S) ⊆ Ls := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [Finset.mem_toList] at hj
    have hjd := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    obtain ⟨ρ, I, ⟨⟨f, n, args, he, hg, hj'⟩, hIS, -, hId⟩, hs⟩ :=
      makerSlotP_spec (Finset.mem_filter.mp hj).2
    have hf : f = d := by rw [← hjd, hj']; rfl
    subst hf
    obtain ⟨-, -, p, Γ, ns, ops, a, hp, ho, -, -⟩ := (by cases hg with | mk ht _ => exact ht :
      ∃ r l, TiedW w A ρ r l)
    obtain ⟨D, hD, hk⟩ := occR_key ho
    subst hp
    rw [hs]
    refine List.mem_flatMap.mpr ⟨(D, ρ.frame.instance.definition),
      List.mem_zipIdx_iff_getElem?.mpr hD, List.mem_flatMap.mpr ⟨I, ?_,
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hk, ?_⟩, rfl⟩⟩⟩
    · rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨hIS, hId⟩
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
  calc (S.filter (·.definition = d)).card ≤ (T1 ∪ T2 ∪ T3).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card + T3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add h1 h2) (hC.rows d)

/-- **Claim B from a closure by paths.** -/
theorem framesOn_of_closureP (hsc : Scoped w.ctx.prog A) {N : Nat} {S T : Finset Instance}
    (hC : ClosureP w A N S T) {cs : List Place} (hin : ∀ ρ ∈ cs, ρ.frame.instance ∈ S) :
    FramesOn w.ctx.prog A N cs := by
  intro d
  refine (Finset.card_le_card ?_).trans (card_le_framesOfP hsc hC d)
  intro j hj
  unfold instOn at hj
  rw [List.mem_toFinset] at hj
  obtain ⟨hj, hjd⟩ := List.mem_filter.mp hj
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hj
  exact Finset.mem_filter.mpr ⟨hin ρ hρ, by simpa using hjd⟩

/-! ## The instances made on the way to an instance -/

/-- The instance `i` is made by an application at a good place in the frame `Φ`, of the regions,
whose instance is made (`MadeI.app`). -/
def AppMade (w : World) (A : Annotations) (rq : Key → Option ReqVal) (i : Instance) (Φ : Frame) :
    Prop :=
  ∃ f n args, i = appInstW Φ f n args ∧ GoodP w A ⟨Φ, .apply f n args⟩ ∧ HoldF (RegionL w) Φ ∧
    MadeI w A rq Φ.instance

theorem appInstW_path (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)) :
    (appInstW Φ f n args).path =
      Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position := rfl

theorem appMade_lt {rq : Key → Option ReqVal} {i : Instance} {Φ : Frame}
    (h : AppMade w A rq i Φ) : Φ.instance.path.length < i.path.length := by
  obtain ⟨f, n, args, rfl, -⟩ := h
  rw [appInstW_path]
  simp

theorem appMade_prefix {rq : Key → Option ReqVal} {i : Instance} {Φ : Frame}
    (h : AppMade w A rq i Φ) : Φ.instance.path <+: i.path := by
  obtain ⟨f, n, args, rfl, -⟩ := h
  rw [appInstW_path, List.append_assoc]
  exact List.prefix_append _ _

/-- **The instances made on the way to `i`**: `i`, then those on the way to the instance of a frame
whose application made `i` (one taken by `Classical.choose`), until the root or a row. -/
noncomputable def anc (w : World) (A : Annotations) (rq : Key → Option ReqVal) (i : Instance) :
    List Instance :=
  if h : ∃ Φ, AppMade w A rq i Φ then i :: anc w A rq (Classical.choose h).instance else [i]
termination_by i.path.length
decreasing_by exact appMade_lt (Classical.choose_spec h)

theorem anc_eq (rq : Key → Option ReqVal) (i : Instance) :
    anc w A rq i = if h : ∃ Φ, AppMade w A rq i Φ then
      i :: anc w A rq (Classical.choose h).instance else [i] := by
  rw [anc]

theorem self_mem_anc (rq : Key → Option ReqVal) (i : Instance) : i ∈ anc w A rq i := by
  rw [anc_eq]
  split <;> simp

/-- What is on the way to `i`, with what is on the way to it: made (`MadeI`) when `i` is, with a path
that is a prefix of that of `i`, and with what is on the way to it. -/
theorem anc_props (rq : Key → Option ReqVal) : ∀ (m : Nat) (i : Instance), i.path.length = m →
    ∀ x ∈ anc w A rq i, x.path <+: i.path ∧ (MadeI w A rq i → MadeI w A rq x) ∧
      anc w A rq x ⊆ anc w A rq i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hm x hx
  rw [anc_eq] at hx
  split at hx
  · rename_i h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨List.prefix_refl _, id, List.Subset.refl _⟩
    · have hsp := Classical.choose_spec h
      obtain ⟨hp, hM, hsub⟩ := ih _ (by rw [← hm]; exact appMade_lt hsp) _ rfl x hx
      refine ⟨hp.trans (appMade_prefix hsp), fun _ => ?_, ?_⟩
      · obtain ⟨-, -, -, -, -, -, hi⟩ := hsp
        exact hM hi
      · intro y hy
        rw [anc_eq rq i, dite_eq_left_of_eq_true (eq_true h)]
        exact List.mem_cons_of_mem _ (hsub hy)
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨List.prefix_refl _, id, List.Subset.refl _⟩

/-! ## The paths of a chain -/

/-- **The paths of the instances of a chain**: (F1) two instances of the chain with one path and one
definition are one; (F2) the paths of two instances of the chain do not branch in the positions that
follow one application after one key. -/
def PathsOK (cs : List Place) : Prop :=
  (∀ ρ ∈ cs, ∀ σ ∈ cs, ρ.frame.instance.path = σ.frame.instance.path →
    ρ.frame.instance.definition = σ.frame.instance.definition →
      ρ.frame.instance = σ.frame.instance) ∧
  (∀ ρ ∈ cs, ∀ σ ∈ cs, ∀ (Y : Key) (n : Nat) (ps₁ ps₂ : List Nat),
    Y ++ [.application n] ++ ps₁.map Segment.position <+: ρ.frame.instance.path →
    Y ++ [.application n] ++ ps₂.map Segment.position <+: σ.frame.instance.path →
    ps₁.length = ps₂.length → ps₁ = ps₂)

/-! ## The closure of a chain -/

section Build

variable (w A) (rq : Key → Option ReqVal) (cs : List Place)

/-- The instances on the way to the instances of the chain. -/
noncomputable def ancs : List Instance :=
  cs.flatMap fun ρ => anc w A rq ρ.frame.instance

/-- The instance of the chain, or else on the way to one, with the path `Y` and the definition `p`
(the first of the instances of the chain, then of `ancs`). -/
noncomputable def rep (Y : Key) (p : Nat) : Instance :=
  ((cs.map (·.frame.instance) ++ ancs w A rq cs).find? fun i => i.path = Y ∧ i.definition = p).getD
    (.mk p Y [])

/-- **The closure of the chain**: one instance for each path and definition on the way to the
instances of the chain. -/
noncomputable def closS : Finset Instance :=
  ((ancs w A rq cs).map fun i => rep w A rq cs i.path i.definition).toFinset

/-- The rows of the closure. -/
noncomputable def closT : Finset Instance :=
  (closS w A rq cs).filter (RowOf w A rq)

end Build

variable {rq : Key → Option ReqVal} {cs : List Place}

theorem inst_mem_ancs {ρ : Place} (hρ : ρ ∈ cs) : ρ.frame.instance ∈ ancs w A rq cs :=
  List.mem_flatMap.mpr ⟨ρ, hρ, self_mem_anc rq _⟩

theorem rep_spec {Y : Key} {p : Nat} (h : ∃ i ∈ ancs w A rq cs, i.path = Y ∧ i.definition = p) :
    rep w A rq cs Y p ∈ ancs w A rq cs ∧ (rep w A rq cs Y p).path = Y ∧
      (rep w A rq cs Y p).definition = p := by
  obtain ⟨i, hi, hiY, hip⟩ := h
  unfold rep
  have hsome : (List.find? (fun i => decide (i.path = Y ∧ i.definition = p))
      (cs.map (·.frame.instance) ++ ancs w A rq cs)).isSome := by
    rw [List.find?_isSome]
    exact ⟨i, List.mem_append_right _ hi, by simp [hiY, hip]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  rw [hx, Option.getD_some]
  have hxm := List.mem_of_find?_eq_some hx
  have hxp := List.find?_some hx
  simp only [decide_eq_true_eq] at hxp
  refine ⟨?_, hxp.1, hxp.2⟩
  rcases List.mem_append.mp hxm with hxm | hxm
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hxm
    exact inst_mem_ancs hσ
  · exact hxm

/-- With (F1), the instance of the closure with the path and definition of an instance of the chain
is that instance. -/
theorem rep_chain (hP : PathsOK cs) {ρ : Place} (hρ : ρ ∈ cs) :
    rep w A rq cs ρ.frame.instance.path ρ.frame.instance.definition = ρ.frame.instance := by
  unfold rep
  rw [List.find?_append]
  have hsome : (List.find? (fun i => decide (i.path = ρ.frame.instance.path ∧
      i.definition = ρ.frame.instance.definition)) (cs.map (·.frame.instance))).isSome := by
    rw [List.find?_isSome]
    exact ⟨ρ.frame.instance, List.mem_map.mpr ⟨ρ, hρ, rfl⟩, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  rw [hx, Option.some_or, Option.getD_some]
  have hxm := List.mem_of_find?_eq_some hx
  have hxp := List.find?_some hx
  simp only [decide_eq_true_eq] at hxp
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hxm
  exact hP.1 σ hσ ρ hρ hxp.1 hxp.2

theorem mem_closS {j : Instance} (hj : j ∈ closS w A rq cs) :
    j ∈ ancs w A rq cs ∧ j = rep w A rq cs j.path j.definition := by
  unfold closS at hj
  rw [List.mem_toFinset] at hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  obtain ⟨h1, h2, h3⟩ := rep_spec (w := w) (A := A) (rq := rq) (cs := cs) ⟨i, hi, rfl, rfl⟩
  exact ⟨h1, by rw [h2, h3]⟩

theorem rep_mem_closS {i : Instance} (hi : i ∈ ancs w A rq cs) :
    rep w A rq cs i.path i.definition ∈ closS w A rq cs := by
  unfold closS
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

/-- An instance on the way to an instance of the chain has a path that is a prefix of the path of an
instance of the chain, and is made when the instances of the chain are; what is on the way to it is
on the way to an instance of the chain. -/
theorem ancs_props (hM : ∀ ρ ∈ cs, MadeI w A rq ρ.frame.instance) {x : Instance}
    (hx : x ∈ ancs w A rq cs) :
    (∃ ρ ∈ cs, x.path <+: ρ.frame.instance.path) ∧ MadeI w A rq x ∧
      anc w A rq x ⊆ ancs w A rq cs := by
  obtain ⟨ρ, hρ, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨hp, hm, hs⟩ := anc_props rq _ _ rfl x hx
  exact ⟨⟨ρ, hρ, hp⟩, hm (hM ρ hρ), fun y hy => List.mem_flatMap.mpr ⟨ρ, hρ, hs hy⟩⟩

/-- **The closure of a chain whose instances are made and whose paths are right is a closure by
paths.** -/
theorem closureP_of_paths {c : Ctx} {N : Nat} (hI : c.Intake N) (hP : PathsOK cs) {σ : Place}
    (hlast : ∃ zs, cs = zs ++ [σ]) (hcs : ChainTails cs)
    (hF : ∀ ρ ∈ cs, HoldF (madeC w A c.req) ρ.frame)
    (hN : Key.rows σ.frame.instance.path ≤ N) :
    ClosureP w A N (closS w A c.req cs) (closT w A c.req cs) where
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
  one j₁ h₁ j₂ h₂ ρ₁ ρ₂ hm₁ hm₂ he := by
    have hM : ∀ ρ ∈ cs, MadeI w A c.req ρ.frame.instance := fun ρ hρ => (hF ρ hρ).instance'.holds.2
    obtain ⟨f₁, n₁, args₁, he₁, -, rfl⟩ := hm₁
    obtain ⟨f₂, n₂, args₂, he₂, -, rfl⟩ := hm₂
    simp only [pslot, Prod.mk.injEq] at he
    obtain ⟨hpath, hdef, -, hops, hex⟩ := he
    rw [he₁, he₂] at hex
    cases hex
    have hlen : ρ₁.frame.positions.length = ρ₂.frame.positions.length := by
      have := congrArg List.length hops
      simpa [Frame.positions, Frame.operators] using this
    obtain ⟨ha₁, -⟩ := mem_closS h₁
    obtain ⟨ha₂, -⟩ := mem_closS h₂
    obtain ⟨⟨σ₁, hσ₁, hp₁⟩, -, -⟩ := ancs_props hM ha₁
    obtain ⟨⟨σ₂, hσ₂, hp₂⟩, -, -⟩ := ancs_props hM ha₂
    rw [appInstW_path] at hp₁ hp₂
    rw [hpath] at hp₁
    have hpos := hP.2 σ₁ hσ₁ σ₂ hσ₂ _ _ _ _ hp₁ hp₂ hlen
    have hpe : (appInstW ρ₁.frame f₁ n₁ args₁).path = (appInstW ρ₂.frame f₁ n₁ args₁).path := by
      rw [appInstW_path, appInstW_path, hpath, hpos]
    have hde : (appInstW ρ₁.frame f₁ n₁ args₁).definition =
        (appInstW ρ₂.frame f₁ n₁ args₁).definition := rfl
    exact (mem_closS h₁).2.trans (by rw [hpe, hde]; exact (mem_closS h₂).2.symm)

/-- The instances of the chain are in its closure, by (F1). -/
theorem chain_mem_closS (hP : PathsOK cs) {ρ : Place} (hρ : ρ ∈ cs) :
    ρ.frame.instance ∈ closS w A rq cs := by
  have h := rep_mem_closS (w := w) (A := A) (rq := rq) (inst_mem_ancs (cs := cs) hρ)
  rwa [rep_chain hP hρ] at h

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **Premise (the paths of the chains)**: at a reached place that is no unknown element and no list
operator whose list may change, for a step of its rule over outcomes of the world, the instances of
every chain in what the rule takes from its frame or makes satisfy `PathsOK`. -/
def ChainPaths (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs → ChainsHold PathsOK M π

/-- Every chain has its tails. -/
theorem chainsHold_tails (M : Memo) (π : Place) : ChainsHold ChainTails M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc => chainI_tails hc
  | binder k => exact fun v _ cs hc => chainV_tails hc
  | given l fb => exact fun v _ cs hc => chainV_tails hc
  | apply f k args => exact fun a _ cs hc => chainT_tails hc
  | list es ty => exact fun x _ cs hc => chainT_tails hc
  | map l b => exact fun v ts _ _ j t _ cs hc => chainT_tails hc
  | _ => trivial

/-- **Claim B from the paths of the chains.** -/
theorem chainFrames_of_paths (h : ChainPaths w A) : ChainFrames w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hsc := H.setup.planned.haccepted.hscope
  have hg := reached_good hπ
  have hO := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).2
  obtain ⟨c, L', hS, hw, hmade⟩ := chainsHold_madeC hπ hs hv
  have hrl : w.rowLimit = L'.rows := by rcases hw with rfl | rfl <;> rfl
  refine ((((h π M rs o hπ hel hch hs hv).and hmade).and (chainsHold_good_of hg hO hs)).and
    (chainsHold_tails M π)).imp fun cs ⟨⟨⟨hP, hF⟩, hgd⟩, hcs⟩ => ?_
  rcases List.eq_nil_or_concat cs with rfl | ⟨zs, σ, rfl⟩
  · intro d
    simp [instOn]
  · have hσ : σ ∈ zs.concat σ := by simp
    have hN : Key.rows σ.frame.instance.path ≤ L'.rows := by
      have := QueryDepthW.Rank.RKR.goodI_rows (goodF_inst (goodP_frame (hgd σ hσ)))
      rwa [hrl] at this
    rw [hrl]
    exact framesOn_of_closureP hsc (closureP_of_paths hS.intake hP ⟨zs, by simp⟩ hcs hF hN)
      fun ρ hρ => chain_mem_closS hP hρ

/-- **`WorldDepth` from the paths of the chains.** -/
theorem worldDepth_of_paths (h : ChainPaths w A) : WorldDepth w A :=
  worldDepth_of_frames (chainFrames_of_paths h)

end OutcomeReach

end Lemma.Ir
