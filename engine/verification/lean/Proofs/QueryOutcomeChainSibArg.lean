module
public import Proofs.QueryOutcomeChainSibDef
public import Proofs.QueryOutcomeChainReachHoldEnd

/-! Step (c), second part: **a frame holds nothing made on the path of an
application of a frame parallel to it** (`OutcomeSib.noHold_all`).

`NoHold F`: for an application instance `Y` made (`MakerOf`, the makers of the accepting world) in a
frame `G` with the instance and the owner of `F` whose binders end in binders `R` with the operators of
`F` (a frame parallel to `F`, nested deeper by `zs`), `F` holds no instance on whose path `Y` is
(`avoidI Y`). By induction on the size of `F`, in a world of a setup, for the frames that satisfy
`madeXC` and are good:

- the instance of `F`: the path of `Y` is longer than that of the instance of `F`;
- an argument of the instance of `F`, made by an application in a frame `M`: `M` holds an instance
  on whose path the instance of `F` is, and `M` made it (`NoHold M`, smaller);
- a binder at the position `0`: the list place in the frame outside it (`NoHold` of that frame, with
  `G` nested deeper);
- a binder at a position `j + 1`: an element of a source list at the list place `κ` in the frame
  outside, which satisfies the check of `κ` (`sib_hold`, `sib_hold_wa`); for the instance it holds,
  `Y` is made in `G` on its path (`Anc`), so either the frame of `κ` holds it (`AncHeld`, the frame
  outside, smaller), or every level of `G` is below `κ` (`LevelsBelow`), which is false
  (`levels_false`): where the binders of `G` outside the operator of the binder first differ from
  those of the frame of `κ` (a fork), the operator there is above `κ` (`AboveInsideE`), is not `κ`
  (length), and the level is no level of the frame of `κ` (one binder per operator) or of a place of
  a chain in it (`NoFork`); with no fork, the operator of the binder is above its list operand `κ`
  (`operand_lt`), is not `κ`, and its level is no level of the frame of `κ` (length) or of a smaller
  frame of a chain in it (size). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank OutcomeChain OutcomeChain.MadeXProof Demand QueryFinitePattern
  OutcomeReach

variable {w : World} {A : Annotations}

/-! ## A check whose owner part uses its instance part -/

theorem holdI_self {C : FrameOwn.Check} {i : Instance} (h : FrameOwn.HoldI C i) : C.inst i := by
  cases h with
  | mk hc _ => exact hc

mutual

theorem holdV_io {C C' : FrameOwn.Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.inst i → C.own i o → C'.own i o) {v : Value} (h : FrameOwn.HoldV C v) :
    FrameOwn.HoldV C' v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb' => .range (holdV_io hi hb ho ha) (holdV_io hi hb ho hb')
  | .list hs => .list fun t ht => holdT_io hi hb ho (hs t ht)
  | .inst h => .inst (holdI_io hi hb ho h)
  | .keyed hr hk => .keyed (fun r h => holdI_io hi hb ho (hr r h))
      (fun r h p hp => holdV_io hi hb ho (hk r h p hp))
termination_by structural h

theorem holdT_io {C C' : FrameOwn.Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.inst i → C.own i o → C'.own i o) {t : Thunk} (h : FrameOwn.HoldT C t) :
    FrameOwn.HoldT C' t :=
  match h with
  | .ready h => .ready (holdV_io hi hb ho h)
  | .pending h => .pending (holdF_io hi hb ho h)
termination_by structural h

theorem holdI_io {C C' : FrameOwn.Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.inst i → C.own i o → C'.own i o) {i : Instance} (h : FrameOwn.HoldI C i) :
    FrameOwn.HoldI C' i :=
  match h with
  | .mk hc hs => .mk (hi _ hc) (fun a ha => holdT_io hi hb ho (hs a ha))
termination_by structural h

/-- **`mono` whose owner part may use the instance part.** -/
theorem holdF_io {C C' : FrameOwn.Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.inst i → C.own i o → C'.own i o) {Φ : Frame} (h : FrameOwn.HoldF C Φ) :
    FrameOwn.HoldF C' Φ :=
  match h with
  | .mk hO hI hs hc => .mk (ho _ _ (holdI_self hI) hO) (holdI_io hi hb ho hI)
      (fun b h => holdT_io hi hb ho (hs b h)) (fun k b h => hb _ _ _ _ (hc k b h))
termination_by structural h

end

/-! ## What a frame holds on the path of an instance -/

/-- The ways a frame may fail `avoidI`. -/
theorem not_holdF_avoidI {Y : Instance} {K : Frame} (h : ¬ FrameOwn.HoldF (avoidI Y) K) :
    Y.path <+: K.instance.path ∨
    (∃ a ∈ K.instance.arguments, ¬ FrameOwn.HoldT (avoidI Y) a.2) ∨
    (∃ (k : Nat) (b : (Thunk × Nat) × Expr), K.bound[k]? = some b ∧
      ¬ FrameOwn.HoldT (avoidI Y) b.1.1) := by
  by_contra hn
  simp only [not_or, not_exists, not_and] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨⟨d, p, args⟩, bs, ow⟩ := K
  apply h
  refine FrameOwn.HoldF.mk trivial (FrameOwn.HoldI.mk h1 fun a ha => ?_) (fun b hb => ?_)
    (fun _ _ _ => trivial)
  · by_contra hna
    exact h2 a ha hna
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    by_contra hnb
    exact h3 k b hk hnb

/-! ## The makers of the accepting world -/

variable {c : Ctx} {L : Limits}

theorem madeX_acc (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) {i : Instance}
    (h : MadeX w A (SrcI w A c L) i) : MadeX (c.accepting A L) A (SrcC (c.accepting A L) A c L) i := by
  rcases hw with rfl | rfl
  · exact madeX_wa hS h
  · exact MadeX.mono (fun _ _ hv => srcC_of_srcI hv) h

theorem makerOf_acc (hS : Setup c A L) (hw : w = c.widening A L ∨ w = c.accepting A L) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)} (hg : GoodP w A ⟨Φ, .apply f n args⟩)
    (hI : IdxS (SrcI w A c L) Φ) (hi : MadeX w A (SrcI w A c L) Φ.instance) :
    MakerOf (c.accepting A L) A (SrcC (c.accepting A L) A c L) (appInstW Φ f n args) Φ := by
  rcases hw with rfl | rfl
  · exact ⟨f, n, args, rfl, goodP_wa hg, idxS_wa hI, madeX_wa hS hi⟩
  · exact ⟨f, n, args, rfl, hg, idxS_srcC hI, MadeX.mono (fun _ _ hv => srcC_of_srcI hv) hi⟩

/-- **A frame that satisfies `madeXC` has its binders from the world or the widening world.** -/
theorem provW_madeXC (hS : Setup c A L) {Φ : Frame} (h : FrameHold.HoldF (madeXC w A c L) Φ) :
    ProvW w A Φ := by
  intro k t j op hk hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, b, v, ts, hbo, hsrc, hv, htj⟩ := (h.binds k _ hk).2 j' rfl
  have hmem := List.mem_of_getElem? htj
  rcases hsrc with ⟨hg, -, hmo⟩ | ⟨-, hwa, hsw, -⟩
  · exact ⟨l, b, hbo, hg, .inl (.list hmo hv hmem)⟩
  · subst hwa
    exact ⟨l, b, hbo, goodP_wa hsw.1, .inr ⟨c, L, hS, rfl, hsw.1, .list hsw.2.2 hv hmem⟩⟩

/-! ## Forks and sizes -/

/-- Two lists with one list of second parts that differ fork: they end in one tail after parts with
one second part and different first parts. -/
theorem fork_of_ne {α β : Type} :
    ∀ {xs ys : List (α × β)}, xs.map (·.2) = ys.map (·.2) → xs ≠ ys →
      ∃ (a b : List (α × β)) (x y : α) (o : β) (rest : List (α × β)),
        xs = a ++ (x, o) :: rest ∧ ys = b ++ (y, o) :: rest ∧ x ≠ y
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (x, o) :: xs, (y, o') :: ys, h, hne => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases ht : xs = ys
    · subst ht
      exact ⟨[], [], x, y, o, xs, rfl, rfl, fun hxy => hne (by rw [hxy])⟩
    · obtain ⟨a, b, x', y', o2, rest, h1, h2, h3⟩ := fork_of_ne h ht
      exact ⟨(x, o) :: a, (y, o) :: b, x', y', o2, rest, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩

theorem sizeOf_append_le {γ : Type} [SizeOf γ] (u v : List γ) : sizeOf v ≤ sizeOf (u ++ v) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.cons_append, List.cons.sizeOf_spec]
    omega

/-- A frame with the instance and the owner of `Φ` whose binders end in more than those of `Φ` is
larger. -/
theorem sizeOf_lt_of_suffix {Ψ Φ : Frame} (hi : Ψ.instance = Φ.instance) (ho : Ψ.owner = Φ.owner)
    {u : List ((Thunk × Nat) × Expr)} {b : (Thunk × Nat) × Expr} (hb : Ψ.bound = u ++ b :: Φ.bound) :
    sizeOf Φ < sizeOf Ψ := by
  obtain ⟨i, bs, o⟩ := Ψ
  obtain ⟨i', bs', o'⟩ := Φ
  simp only [Frame.instance, Frame.owner, Frame.bound] at hi ho hb
  subst hi ho hb
  have h1 := sizeOf_append_le u (b :: bs')
  simp only [List.cons.sizeOf_spec] at h1
  simp only [Frame.mk.sizeOf_spec]
  omega

theorem ne_of_bodyOp {op l b : Expr} (h : op.bodyOp? = some (l, b)) : op ≠ l := by
  intro he
  have hs := congrArg sizeOf he
  cases op <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp at hs <;> omega

/-- **No place of a chain forks from a frame whose binders come from the world or the widening
world**, with a good place in it. -/
theorem noFork_world {L0 : Limits} (H : TS.Hyp w A L0) {Φ : Frame} (hP : ProvW w A Φ) {e : Expr}
    (hg : GoodP w A ⟨Φ, e⟩) : NoFork Φ := by
  have hE : ∀ κ t, ElemW w A κ t → QueryDepthW.TS.ElOK w A κ t := by
    rintro κ t (ht | ⟨c', L', hS', rfl, -, ht⟩)
    · exact QueryDepthW.TS.elemFrom_ok H ht
    · exact QueryDepthW.TS.elemFrom_ok (QueryDepthW.TS.hyp_widening hS' _) ht
  have h2 := elemsBelow_of_ranked (ranked_world H)
  have h2E : ∀ κ t, GoodP w A κ → ElemW w A κ t → ∀ Ψ, InT t Ψ → LevelsBelowOp w A κ Ψ := by
    rintro κ t hgκ (ht | ⟨c', L', hS', rfl, hgw, ht⟩) Ψ hΨ
    · exact (h2 κ hgκ t ht Ψ hΨ).op
    · intro ys β op R hb hop
      rcases elemsBelowWiden c' L' hS' rfl κ hgw t ht Ψ hΨ ys β op R hb with h | h | h
      · exact Or.inl (mu_lt_accepting hop h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  exact noFork_of_provE h2E (aboveInsideE_of_hyp H hE) _ Φ rfl hP ⟨Φ, e, [], hg, rfl, rfl, rfl⟩

/-! ## The levels of a parallel frame are not below a list place -/

/-- **A frame `G` with the instance and the owner of the frame `Fo` of the list place `⟨Fo, l⟩` of
the operator `op`, whose binders end in `(β, op)` and binders `R'` with the operators of those of
`Fo`, does not have its levels below that list place.** -/
theorem levels_false {w0 : World} {L0 : Limits} (H0 : TS.Hyp w0 A L0) {Fo G : Frame} {l b op : Expr}
    (hbo : op.bodyOp? = some (l, b)) (hgκ : GoodP w0 A ⟨Fo, l⟩) (hP : ProvW w0 A Fo)
    (hGi : G.instance = Fo.instance) (hGo : G.owner = Fo.owner)
    {xs R' : List ((Thunk × Nat) × Expr)} {β : Thunk × Nat} (hGb : G.bound = xs ++ (β, op) :: R')
    (hR : R'.map (·.2) = Fo.bound.map (·.2))
    (hT : R' = Fo.bound → ∃ r l', TiedW w0 A ⟨Fo, op⟩ r l')
    (hLB : LevelsBelow w0 A ⟨Fo, l⟩ G) : False := by
  have hE : ∀ κ t, ElemW w0 A κ t → QueryDepthW.TS.ElOK w0 A κ t := by
    rintro κ t (ht | ⟨c', L', hS', rfl, -, ht⟩)
    · exact QueryDepthW.TS.elemFrom_ok H0 ht
    · exact QueryDepthW.TS.elemFrom_ok (QueryDepthW.TS.hyp_widening hS' _) ht
  have hAI := aboveInsideE_of_hyp H0 hE
  have hNF : NoFork Fo := noFork_world H0 hP hgκ
  by_cases hfe : R' = Fo.bound
  · subst hfe
    rcases hLB xs β op Fo.bound hGb with hlt | ⟨-, hol⟩ | ⟨G2, hG2, hi2, ho2, hsuf⟩
    · have hFo : Frame.mk G.instance Fo.bound G.owner = Fo := by
        rw [hGi, hGo]; cases Fo; rfl
      rw [hFo] at hlt
      exact lt_asymm hlt (operand_lt H0 hbo (hT rfl) (not_leaf_of_bodyOp hbo)).2
    · exact ne_of_bodyOp hbo hol
    · rcases hG2 with hG2 | ⟨cs, ρ, hc, hρ, hρf⟩
      · have hG2' : G2 = Fo := hG2
        rw [hG2'] at hsuf
        have := hsuf.length_le
        simp at this
      · obtain ⟨u, hu⟩ := hsuf
        have h1 := (chainF_desc hc).1 ρ hρ
        rw [hρf] at h1
        change sizeOf G2 < sizeOf Fo at h1
        have h2 := sizeOf_lt_of_suffix (Ψ := G2) (Φ := Fo) (by rw [hi2, hGi]) (by rw [ho2, hGo])
          (u := u) (b := (β, op)) hu.symm
        omega
  · obtain ⟨a, b', β1, β2, op1, rest, hR'e, hFoe, hne⟩ := fork_of_ne hR hfe
    have hGb' : G.bound = (xs ++ (β, op) :: a) ++ (β1, op1) :: rest := by
      rw [hGb, hR'e]; simp
    rcases hLB _ β1 op1 rest hGb' with hlt | ⟨hf, -⟩ | ⟨G2, hG2, hi2, ho2, hsuf⟩
    · rw [hGi, hGo] at hlt
      exact hAI ⟨Fo, l⟩ (Frame.mk Fo.instance rest Fo.owner) op1 hgκ hP (Or.inl ⟨rfl, rfl, b', β2, hFoe⟩)
        ⟨Fo, l, b', β2, hgκ, rfl, rfl, hFoe⟩ hlt
    · have h1 : rest = Fo.bound := congrArg Frame.bound hf
      rw [hFoe] at h1
      have := congrArg List.length h1
      simp at this
      omega
    · rcases hG2 with hG2 | ⟨cs, ρ, hc, hρ, hρf⟩
      · have hG2' : G2 = Fo := hG2
        rw [hG2'] at hsuf
        have hs2 : (β2, op1) :: rest <:+ Fo.bound := by
          rw [hFoe]; exact List.suffix_append _ _
        have := suffix_eq_of_length hsuf hs2 rfl
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
        exact hne this
      · obtain ⟨u, hu⟩ := hsuf
        exact hNF cs hc ρ hρ ⟨by rw [hρf, hi2, hGi], by rw [hρf, ho2, hGo], b', u, rest, β2, β1, op1,
          hFoe, by rw [hρf, ← hu], fun h => hne h.symm⟩

/-- **An element of a list place that satisfies its check and holds an instance on the path of an
application made in a parallel frame `G`: the frame of the list place holds it.** -/
theorem elem_ancHeld {w0 : World} {L0 : Limits} (H0 : TS.Hyp w0 A L0)
    (hTw : ∀ π r l, TiedW (c.accepting A L) A π r l → TiedW w0 A π r l) {B : FrameHold.Check}
    {Fo : Frame} {l b op : Expr} {t : Thunk} (hbo : op.bodyOp? = some (l, b))
    (hgκ : GoodP w0 A ⟨Fo, l⟩) (hP : ProvW w0 A Fo)
    (ht : FrameOwn.HoldT (relCheck w0 A (SrcC (c.accepting A L) A c L) (c.accepting A L) B
      (Rk w0 A) ⟨Fo, l⟩) t)
    {Y : Instance} {G : Frame} (hM : MakerOf (c.accepting A L) A (SrcC (c.accepting A L) A c L) Y G)
    (hGi : G.instance = Fo.instance) (hGo : G.owner = Fo.owner)
    {xs R' : List ((Thunk × Nat) × Expr)} {β : Thunk × Nat} (hGb : G.bound = xs ++ (β, op) :: R')
    (hR : R'.map (·.2) = Fo.bound.map (·.2)) (hn : ¬ FrameOwn.HoldT (avoidI Y) t) :
    ¬ FrameOwn.HoldF (avoidI Y) Fo := by
  obtain ⟨J, hJ, hpre⟩ : ∃ J, (relCheck w0 A (SrcC (c.accepting A L) A c L) (c.accepting A L) B
      (Rk w0 A) ⟨Fo, l⟩).inst J ∧ Y.path <+: J.path := by
    by_contra hno
    push Not at hno
    exact hn (FrameOwn.HoldT.mono (fun J hJ => hno J hJ) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial) ht)
  rcases hJ.2 Y G ⟨hM, hpre⟩ with ⟨hLB, -⟩ | hA
  · exfalso
    refine levels_false H0 hbo hgκ hP hGi hGo hGb hR (fun hfe => ?_) hLB
    obtain ⟨f, n, args, -, hgG, -⟩ := hM
    subst hfe
    obtain ⟨⟨r, l', h⟩, -⟩ := tied_of_level hgG hGi hGo hGb
    exact ⟨r, l', hTw _ _ _ h⟩
  · exact hA

end OutcomeSib

end Lemma.Ir
