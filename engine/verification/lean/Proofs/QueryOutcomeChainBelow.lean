module

public import Proofs.QueryOutcomeChainHold

/-! **`ElemsBelow` at every good place** (the premise
`∀ κ, GoodP w A κ → ElemsBelow w A κ`), from `RankedWorld` alone.

For a place `κ`, `belowCheck κ` asks of a binder (the frame `Φ` outside it, its operator `op`, its
thunk and its position) what `LevelsBelow` asks of a level: the place `⟨Φ, op⟩` is below `κ` in `μ`, or
is `κ`, or the level is held by the frame of `κ` or by a frame of a chain in it (`LevelIn`).

- The frame of a good place satisfies its own check (`self_hold`): every frame nested in it is the
  frame itself, a frame of a chain in it, or a frame outside a binder at the position `0` of one of
  those (`GoodB.zero`), and each of its levels is a level of one of those.
- A check of a place `r` below `κ` gives the check of `κ` in a frame that satisfies the check of `κ`
  (`bind_transfer`): a level below `r` or made by `r` is below `κ`, and a level held by the frame of
  `r` or a frame of a chain in it is a level of a frame that satisfies the check of `κ`.
- By strong induction on `μ` (`below_all`), the outcomes and the elements of a good place satisfy its
  check: what the rule of `κ` makes extends its own frame by its own expression (made by `κ`), and
  what it reads is below it (`RankedWorld`), whose outcomes and elements satisfy their checks, so the
  check of `κ` (transfer). This is `FrameHold.hold_mayOut` with the recursion through the reads
  replaced by the induction (`Below`); `FrameHold.step_hold` is used as it is.
- The elements then satisfy `ElemsBelow` (`elemsBelow_of_ranked`): every frame of a chain in an
  element satisfies the check (`chainT_hold`), so every one of its levels is below `κ`, made by `κ`,
  or held by the frame of `κ`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

open FrameHold QueryDepth QueryDepthW.Rank QueryDepthW.Fix

variable {w : World} {A : Annotations}

/-! ## The check -/

/-- **The check of the levels below `κ`**: the place of the operator of a binder in the frame outside
it is below `κ` in `μ`, or is `κ`, or the level is held by the frame of `κ` or a frame of a chain in
it. -/
def belowCheck (w : World) (A : Annotations) (κ : Place) : Check :=
  ⟨fun _ => True, fun Φ op t j => μ w A ⟨Φ, op⟩ < μ w A κ ∨ (Φ = κ.frame ∧ op = κ.expr) ∨
    LevelIn κ.frame Φ.instance Φ.owner (((t, j), op) :: Φ.bound)⟩

/-! ## A check that asks less -/

mutual

theorem HoldV.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {v : Value} (h : HoldV C v) :
    HoldV C' v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb' => .range (HoldV.mono hi hb ha) (HoldV.mono hi hb hb')
  | .list hs => .list fun t ht => HoldT.mono hi hb (hs t ht)
  | .inst h => .inst (HoldI.mono hi hb h)
  | .keyed hr hk => .keyed (fun r h => HoldI.mono hi hb (hr r h))
      (fun r h p hp => HoldV.mono hi hb (hk r h p hp))
termination_by structural h

theorem HoldT.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {t : Thunk} (h : HoldT C t) :
    HoldT C' t :=
  match h with
  | .ready h => .ready (HoldV.mono hi hb h)
  | .pending h => .pending (HoldF.mono hi hb h)
termination_by structural h

theorem HoldI.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {i : Instance} (h : HoldI C i) :
    HoldI C' i :=
  match h with
  | .mk hc hs => .mk (hi _ hc) (fun a ha => HoldT.mono hi hb (hs a ha))
termination_by structural h

theorem HoldF.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {Φ : Frame} (h : HoldF C Φ) :
    HoldF C' Φ :=
  match h with
  | .mk hI hs hc => .mk (HoldI.mono hi hb hI) (fun b h => HoldT.mono hi hb (hs b h))
      (fun k b h => hb _ _ _ _ (hc k b h))
termination_by structural h

end

theorem HoldO.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j) {o : Outcome} (h : HoldO C o) :
    HoldO C' o := by
  cases o with
  | val v => exact HoldV.mono hi hb h
  | violation => trivial

/-! ## Chains in chains -/

mutual

theorem spliceT {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    ∀ {ρ : Place} {ds : List Place}, ρ ∈ cs → ChainF ρ.frame ds →
      ∃ cs', ChainT t cs' ∧ ∀ x ∈ ds, x ∈ cs' :=
  match h with
  | .ready h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceV h hρ hd; ⟨cs', .ready h1, h2⟩
  | @ChainT.pending e Φ cs h => fun hρ hd => by
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨_, .pending hd, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨cs', h1, h2⟩ := spliceF h hρ hd
      exact ⟨_, .pending h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩
termination_by structural h

theorem spliceV {v : Value} {cs : List Place} (h : ChainV v cs) :
    ∀ {ρ : Place} {ds : List Place}, ρ ∈ cs → ChainF ρ.frame ds →
      ∃ cs', ChainV v cs' ∧ ∀ x ∈ ds, x ∈ cs' :=
  match h with
  | .lo h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceV h hρ hd; ⟨cs', .lo h1, h2⟩
  | .hi h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceV h hρ hd; ⟨cs', .hi h1, h2⟩
  | .list ht h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceT h hρ hd; ⟨cs', .list ht h1, h2⟩
  | .inst h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceI h hρ hd; ⟨cs', .inst h1, h2⟩
  | .row hr h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceI h hρ hd; ⟨cs', .row hr h1, h2⟩
  | .key hr hx h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceV h hρ hd; ⟨cs', .key hr hx h1, h2⟩
termination_by structural h

theorem spliceI {i : Instance} {cs : List Place} (h : ChainI i cs) :
    ∀ {ρ : Place} {ds : List Place}, ρ ∈ cs → ChainF ρ.frame ds →
      ∃ cs', ChainI i cs' ∧ ∀ x ∈ ds, x ∈ cs' :=
  match h with
  | .arg ha h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceT h hρ hd; ⟨cs', .arg ha h1, h2⟩
termination_by structural h

theorem spliceF {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    ∀ {ρ : Place} {ds : List Place}, ρ ∈ cs → ChainF ρ.frame ds →
      ∃ cs', ChainF Φ cs' ∧ ∀ x ∈ ds, x ∈ cs' :=
  match h with
  | .nil => fun hρ _ => absurd hρ List.not_mem_nil
  | .inst h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceI h hρ hd; ⟨cs', .inst h1, h2⟩
  | .bind hb hj h => fun hρ hd => let ⟨cs', h1, h2⟩ := spliceT h hρ hd; ⟨cs', .bind hb hj h1, h2⟩
termination_by structural h

end

/-- A frame of a chain in a frame of a chain in `Φ` is a frame of a chain in `Φ`. -/
theorem inF_trans {Φ Ψ Ψ' : Frame} (h1 : InF Φ Ψ) (h2 : InF Ψ Ψ') : InF Φ Ψ' := by
  obtain ⟨cs, ρ, hc, hρ, rfl⟩ := h1
  obtain ⟨ds, ρ', hd, hρ', rfl⟩ := h2
  obtain ⟨cs', hc', hsub⟩ := spliceF hc hρ hd
  exact ⟨cs', ρ', hc', hsub _ hρ', rfl⟩

/-! ## The frame of a good place satisfies its own check -/

/-- `G` is the frame `K` or a frame of a chain in it, and good. -/
def Up (w : World) (A : Annotations) (K G : Frame) : Prop := (G = K ∨ InF K G) ∧ GoodF w A G

theorem up_chain {K G : Frame} {cs : List Place} {ρ : Place} (hU : Up w A K G) (hc : ChainF G cs)
    (hρ : ρ ∈ cs) : Up w A K ρ.frame := by
  refine ⟨?_, goodP_frame (chainF_good hc hU.2 ρ hρ)⟩
  rcases hU.1 with rfl | h
  · exact Or.inr ⟨cs, ρ, hc, hρ, rfl⟩
  · exact Or.inr (inF_trans h ⟨cs, ρ, hc, hρ, rfl⟩)

mutual

theorem selfT (κ : Place) (t : Thunk)
    (h : ∀ cs, ChainT t cs → ∀ ρ ∈ cs, Up w A κ.frame ρ.frame) : HoldT (belowCheck w A κ) t :=
  match t with
  | .ready v => .ready (selfV κ v fun cs hc => h cs (.ready hc))
  | .pending e Ψ => .pending (selfF κ Ψ
      ⟨Ψ, h _ (.pending (e := e) .nil) _ (List.mem_singleton_self _), rfl, rfl, List.suffix_refl _⟩)
termination_by sizeOf t
decreasing_by
  · exact sizeOf_ready v
  · exact sizeOf_pending_frame e Ψ

theorem selfV (κ : Place) (v : Value)
    (h : ∀ cs, ChainV v cs → ∀ ρ ∈ cs, Up w A κ.frame ρ.frame) : HoldV (belowCheck w A κ) v :=
  match v with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range a b => .range (selfV κ a fun cs hc => h cs (.lo hc)) (selfV κ b fun cs hc => h cs (.hi hc))
  | .list ts => .list fun t ht => selfT κ t fun cs hc => h cs (.list ht hc)
  | .inst i => .inst (selfI κ i fun cs hc => h cs (.inst hc))
  | .keyed rows => .keyed (fun r hr => selfI κ r.1 fun cs hc => h cs (.row hr hc))
      (fun r hr x hx => selfV κ x fun cs hc => h cs (.key hr hx hc))
termination_by sizeOf v
decreasing_by
  · exact sizeOf_range_lo a b
  · exact sizeOf_range_hi a b
  · exact sizeOf_list_mem ht
  · exact sizeOf_inst_val i
  · exact sizeOf_row_mem hr
  · exact sizeOf_key_mem hr hx

theorem selfI (κ : Place) (i : Instance)
    (h : ∀ cs, ChainI i cs → ∀ ρ ∈ cs, Up w A κ.frame ρ.frame) : HoldI (belowCheck w A κ) i :=
  match i with
  | .mk d p args => .mk trivial fun a ha => selfT κ a.2 fun cs hc => h cs (.arg ha hc)
termination_by sizeOf i
decreasing_by exact sizeOf_arg_lt ha

theorem selfF (κ : Place) (Ψ : Frame)
    (h : ∃ G, Up w A κ.frame G ∧ Ψ.instance = G.instance ∧ Ψ.owner = G.owner ∧ Ψ.bound <:+ G.bound) :
    HoldF (belowCheck w A κ) Ψ :=
  match Ψ with
  | .mk i bs ow => by
    obtain ⟨G, hU, hi, ho, hsuf⟩ := h
    change i = G.instance at hi
    change ow = G.owner at ho
    change bs <:+ G.bound at hsuf
    refine HoldF.mk (selfI κ i fun cs hc ρ hρ => up_chain hU (ChainF.inst (hi ▸ hc)) hρ) ?_ ?_
    · intro b hb
      have hbG : b ∈ G.bound := hsuf.subset hb
      by_cases hj : b.1.2 = 0
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hbG
        obtain ⟨⟨t, j⟩, op⟩ := b
        simp only at hj
        subst hj
        obtain ⟨gi, gbs, gow⟩ := G
        have hgB : GoodB w A gi gbs gow k t 0 op := by
          cases hU.2 with
          | mk _ hb' => exact hb' k t 0 op hk
        cases hgB with
        | pos _ hj' _ => exact absurd rfl hj'
        | @zero _ _ _ _ _ l b' hbo hg =>
          have hlt : sizeOf (outside gi gbs gow k) < sizeOf (Frame.mk i bs ow) := by
            have h1 := sizeOf_bound_lt (Φ := Frame.mk i bs ow) hb
            have h2 := sizeOf_pending_frame l (outside gi gbs gow k)
            simp only at h1
            omega
          exact .pending (selfF κ (outside gi gbs gow k)
            ⟨⟨gi, gbs, gow⟩, hU, rfl, rfl, List.drop_suffix _ _⟩)
      · exact selfT κ b.1.1 fun cs hc ρ hρ => up_chain hU (ChainF.bind hbG hj hc) hρ
    · intro k b hk
      refine Or.inr (Or.inr ⟨G, hU.1, hi.symm, ho.symm, ?_⟩)
      have e : b :: bs.drop (k + 1) = bs.drop k := (drop_cons_of_getElem? hk).symm
      change b :: bs.drop (k + 1) <:+ G.bound
      rw [e]
      exact (List.drop_suffix k bs).trans hsuf
termination_by sizeOf Ψ
decreasing_by
  · exact sizeOf_inst_lt (.mk i bs ow)
  · exact hlt
  · exact sizeOf_bound_lt (Φ := .mk i bs ow) hb

end

/-- **The frame of a good place satisfies its own check.** -/
theorem self_hold {κ : Place} (hg : GoodP w A κ) : HoldF (belowCheck w A κ) κ.frame :=
  selfF κ κ.frame ⟨κ.frame, ⟨Or.inl rfl, goodP_frame hg⟩, rfl, rfl, List.suffix_refl _⟩

/-! ## From the check of a place below to the check of `κ` -/

/-- A level held by a frame that satisfies a check satisfies it. -/
theorem level_bind {C : Check} {G Φ : Frame} {op : Expr} {t : Thunk} {j : Nat} (hG : HoldF C G)
    (hi : Φ.instance = G.instance) (ho : Φ.owner = G.owner)
    (hsuf : (((t, j), op) :: Φ.bound) <:+ G.bound) : C.bind Φ op t j := by
  obtain ⟨zs, hz⟩ := hsuf
  have hk : G.bound[zs.length]? = some ((t, j), op) := by rw [← hz]; simp
  have h := hG.binds _ _ hk
  have e : outside G.instance G.bound G.owner zs.length = Φ := by
    obtain ⟨fi, fb, fo⟩ := Φ
    obtain ⟨gi, gbs, gow⟩ := G
    simp only [Frame.instance, Frame.owner, Frame.bound] at hi ho hz ⊢
    subst hi ho hz
    simp [outside]
  rw [e] at h
  exact h

/-- **The check of a place `r` below `κ` gives the check of `κ`, in a frame of `r` that satisfies the
check of `κ`.** -/
theorem bind_transfer {r κ : Place} (hlt : μ w A r < μ w A κ)
    (hF : HoldF (belowCheck w A κ) r.frame) :
    ∀ Φ op t j, (belowCheck w A r).bind Φ op t j → (belowCheck w A κ).bind Φ op t j := by
  intro Φ op t j h
  rcases h with h | ⟨rfl, rfl⟩ | ⟨G, hG, hi, ho, hsuf⟩
  · exact Or.inl (lt_trans h hlt)
  · exact Or.inl hlt
  · have hGF : HoldF (belowCheck w A κ) G := by
      rcases hG with rfl | ⟨cs, ρ, hc, hρ, rfl⟩
      · exact hF
      · exact chainF_hold hc hF ρ hρ
    exact level_bind hGF hi.symm ho.symm hsuf

/-! ## The world below `κ` -/

/-- What the induction gives below `κ`, for the check `C`: the outcomes and the elements of a good
place below `κ`, in a frame that satisfies `C`, satisfy `C`. -/
structure Below (w : World) (A : Annotations) (C : Check) (κ : Place) : Prop where
  inst : ∀ i, C.inst i
  out : ∀ {r : Place} {o : Outcome}, GoodP w A r → μ w A r < μ w A κ → HoldF C r.frame →
    MayOut w r o → HoldO C o
  elem : ∀ {r : Place} {t : Thunk}, GoodP w A r → μ w A r < μ w A κ → HoldF C r.frame →
    ElemFrom w r t → HoldT C t

/-- A good place below `κ`. -/
def Lt (w : World) (A : Annotations) (κ r : Place) : Prop := GoodP w A r ∧ μ w A r < μ w A κ

theorem Below.out' {C : Check} {κ r : Place} {o : Outcome} (O : Below w A C κ) (h : Lt w A κ r)
    (hm : MayOut w r o) (hF : HoldF C r.frame) : HoldO C o :=
  O.out h.1 h.2 hF hm

theorem Below.elem' {C : Check} {κ r : Place} {t : Thunk} (O : Below w A C κ) (h : Lt w A κ r)
    (ht : ElemFrom w r t) (hF : HoldF C r.frame) : HoldT C t :=
  O.elem h.1 h.2 hF ht

section Below

variable {C : Check} {κ : Place}

theorem elem_lt (hR : RankedWorld w A) {p : Place} {t : Thunk} (hp : Lt w A κ p)
    (ht : ElemFrom w p t) : ∀ r ∈ t.reads, Lt w A κ r := by
  intro r hr
  cases t with
  | ready => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    have h := hR.elem hp.1 ht
    exact ⟨h.1, lt_of_le_of_lt h.2 hp.2⟩

theorem force_below (O : Below w A C κ) {t : Thunk} {o : Outcome} (h : ForceOut w t o)
    (ht : HoldT C t) (hg : ∀ r ∈ t.reads, Lt w A κ r) : HoldO C o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact hv
  | pending hm =>
    exact O.out' (hg _ (by simp [Thunk.reads])) hm (pending_frame ht)

theorem keys_below (O : Below w A C κ) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, Lt w A κ r) →
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .nil => fun _ _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hJ := HoldV.inst_inv (force_below O hf hT (fun r h => hgr r (by simp [h])))
    have hps := keyPlaces_sit hJ hp
    have hrest := keys_below O hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldV.inst hJ
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
        have hn' : n < ps.length := by omega
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
        have hg := hgr ps[n] (by simp [List.getElem_mem hn'])
        exact O.out' hg (hk n _ x hpn hxn') (hps _ (List.getElem_mem hn'))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_at hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hrest := keys_below O hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldO.noValue hn
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact reads_at hT r hr
      · exact hrest.2 r hr
termination_by structural h

theorem aInst_below (O : Below w A C κ) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) :
    (∀ r ∈ rs, Lt w A κ r) → HoldI C i ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .root => fun _ => ⟨HoldI.mk (O.inst _) (by simp), by simp⟩
  | .app hi _ hm _ => fun hgr => by
    have ih := aInst_below O hi (fun r h => hgr r (by simp [h]))
    have hJ := HoldV.inst_inv (O.out' (hgr _ (by simp)) hm (ih.1.frameOf _))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frameOf _
  | .row hi _ _ _ ht hf _ => fun hgr => by
    have ih := aInst_below O hi (fun r h => hgr r (by simp [h]))
    have hT := O.elem' (hgr _ (by simp)) ht (ih.1.frame _)
    have hJ := HoldV.inst_inv (force_below O hf hT (fun r h => hgr r (by simp [h])))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ih.1.frame _
    · exact reads_at hT r hr
termination_by structural h

theorem unit_below (O : Below w A C κ) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) : (∀ r ∈ rs, Lt w A κ r) → ∀ r ∈ rs, HoldF C r.frame := by
  cases h with
  | size _ hi =>
    intro hgr
    have ih := aInst_below O hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.sizeFrame
  | list _ _ hi _ _ _ =>
    intro hgr
    have ih := aInst_below O hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frame _

theorem supplied_below (O : Below w A C κ) {Φ : Frame} {l : Nat} {m : MemberDecl} {o : Outcome}
    (h : Supplied w.ctx w.rowLimit Φ l m.ty o) : HoldO C o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | rows hT hN =>
    refine HoldV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (O.inst _) (by simp)))

/-- **A step of the world at a place**, with its reads below `κ`, keeps `C` when `C.bind` holds of
every binder that the place makes in its own frame by its own expression. -/
theorem aStep_below (O : Below w A C κ) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) (hF : HoldF C π.frame)
    (hbind : ∀ t j, C.bind π.frame π.expr t j) (hgr : ∀ r ∈ rs, Lt w A κ r)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') :
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame := by
  have hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o' :=
    fun r h hFr o' hm => O.out (hgr r h).1 (hgr r h).2 hFr (hr r h o' hm)
  cases h with
  | step hs hel hch hd =>
    exact step_hold (O.inst _) (fun _ _ _ _ => O.inst _) (by intros; exact O.inst _)
      (fun _ _ _ _ _ _ _ j t _ => hbind t (j + 1)) (sound_restrict hM) hF
      (hs.congr (eqOn_restrict M rs))
  | supplied hb hD hm hs ho => exact ⟨supplied_below O ho, by simp⟩
  | openReads _ _ _ _ _ _ hu => exact ⟨HoldO.raise _ _ _, unit_below O hu hgr⟩
  | member hj _ _ hM' =>
    have hJ := HoldV.inst_inv (O.out' (hgr _ (by simp)) hj hF)
    refine ⟨hM _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @head _ Φ l v t ts rt o hl hv hFo =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @tail _ Φ l v t ts rt o hl hv ht hFo =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @found _ Φ l cond v ts k t rt o hl hv ht _ _ hFo _ =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_hold hF (fun t' ht' => hv' t' (List.mem_of_mem_take ht'))
          (fun j t' _ => hbind t' (j + 1)) cond r hr
    · exact hf.2 r hr
  | keys _ hl hv hK ho =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hk := keys_below O hK hv' (fun r hr => hgr r (List.mem_cons_of_mem _ hr))
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr

/-- **The outcomes of a good place `κ` in a frame that satisfies `C` satisfy `C`**, from what holds
below it, when `C.bind` holds of every binder that `κ` makes in its own frame. -/
theorem mayOut_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hbind : ∀ t j, C.bind κ.frame κ.expr t j) {o : Outcome}
    (h : MayOut w κ o) : HoldO C o := by
  cases h with
  | step hA hr =>
    exact (aStep_below O hA hF hbind (fun r h => hR.step hg hA hr r h) hr).1
  | free _ _ hv => exact rigid_out hv
  | split _ _ _ hv => exact rigid_out hv
  | opened _ _ _ _ hv => exact rigid_out hv
  | unknown _ hv => exact rigid_out hv
  | element hk ht ho =>
    have hl := hR.element hg hk
    have hT := O.elem hl.1 hl.2 (pending_frame (bound_frame hF hk)) ht
    exact force_below O ho hT (elem_lt hR hl ht)
  | pick hx _ _ ht ho =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := O.elem hl.1 hl.2 hF ht
    exact force_below O ho hT (elem_lt hR hl ht)
  | pickFree _ _ _ hv => exact rigid_out hv
  | product _ _ ho =>
    have hb := hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))
    exact O.out hb.1 hb.2 (HoldF.extend hF (HoldT.pending hF) (hbind _ _)) ho
  | changing _ _ hv => exact rigid_out hv

/-- **The places that a good place `κ` reads are in frames that satisfy `C`.** -/
theorem mayRead_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hbind : ∀ t j, C.bind κ.frame κ.expr t j) {ρ : Place}
    (h : MayRead' w κ ρ) : HoldF C ρ.frame := by
  cases h with
  | step hA hr hρ => exact (aStep_below O hA hF hbind (fun r h => hR.step hg hA hr r h) hr).2 _ hρ
  | listOf _ _ => exact hF
  | body hb _ _ => exact HoldF.extend hF (HoldT.pending hF) (hbind _ _)
  | element hk ht =>
    have hl := hR.element hg hk
    exact pending_frame (O.elem hl.1 hl.2 (pending_frame (bound_frame hF hk)) ht)
  | pick hx _ _ ht =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    exact pending_frame (O.elem hl.1 hl.2 hF ht)
  | keyElem hx _ _ ht =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    exact pending_frame (O.elem hl.1 hl.2 hF ht)
  | keyPlace hx _ _ ht hj hk hρ =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    have hT := O.elem hl.1 hl.2 hF ht
    have hJ := HoldV.inst_inv (force_below O hj hT (elem_lt hR hl ht))
    exact keyPlaces_sit hJ hk _ hρ
  | supplied hb hD hm hr hsh hf hu hρ =>
    exact unit_below O hu
      (fun r h => hR.read hg (MayRead'.supplied hb hD hm hr hsh hf hu h)) _ hρ

/-- **The elements of a good place `κ` in a frame that satisfies `C` satisfy `C`.** -/
theorem elem_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hbind : ∀ t j, C.bind κ.frame κ.expr t j) {t : Thunk}
    (h : ElemFrom w κ t) : HoldT C t := by
  cases h with
  | list hm hv ht => exact HoldV.asList_inv (mayOut_below hR O hg hF hbind hm) hv _ ht
  | map _ _ => exact HoldT.pending (HoldF.extend hF (HoldT.pending hF) (hbind _ _))
  | pass hr _ ht =>
    have hl := hR.read hg hr
    exact O.elem hl.1 hl.2 (mayRead_below hR O hg hF hbind hr) ht
  | member hj _ _ hr ht =>
    have hp := hR.project hg
    have hJ := HoldV.inst_inv (O.out hp.1 hp.2 hF hj)
    have hl := hR.read hg hr
    exact O.elem hl.1 hl.2 (hJ.frame _) ht
  | picked hx h₁ hp hl ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (O.elem hl'.1 hl'.2 hF hl)
    have hr := hR.read hg (ElemReads.picked_read hx h₁ hp hl)
    exact O.elem hr.1 hr.2 hΨ ht
  | @head Φ l e Ψ v ts o t hl hv ho ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl rfl))
    have hv' := HoldV.asList_inv (O.out hl'.1 hl'.2 hF hl) hv
    have hr := hR.read hg (ElemReads.head_read hl hv ho).2
    exact O.elem hr.1 hr.2 (pending_frame (hv' (.pending e Ψ) (by simp))) ht
  | tail hl hv hlt ho ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl rfl))
    have hv' := HoldV.asList_inv (O.out hl'.1 hl'.2 hF hl) hv
    have hr := hR.read hg (ElemReads.tail_read hl hv hlt ho).2
    exact O.elem hr.1 hr.2 (pending_frame (hv' _ (List.mem_of_getLast? hlt))) ht
  | found hl hv hk hf hc hch ho ht =>
    have hrs := hR.step hg (ElemReads.found_aStep hl hv hk hf hc hch)
      (ElemReads.single_reads ho _)
    have hv' := HoldV.asList_inv (O.out' (hrs _ (by simp)) hl hF) hv
    exact O.elem' (hrs _ (by simp)) ht (pending_frame (hv' _ (List.mem_of_getElem? hk)))
  | fallback hb hr ho ht =>
    have hl := hR.read hg (ElemReads.fallback_read hb hr ho)
    exact O.elem hl.1 hl.2 hF ht

end Below

/-! ## The induction on `μ` -/

/-- **The outcomes and the elements of every good place satisfy its check.** -/
theorem below_all (hR : RankedWorld w A) (κ : Place) :
    GoodP w A κ → (∀ o, MayOut w κ o → HoldO (belowCheck w A κ) o) ∧
      (∀ t, ElemFrom w κ t → HoldT (belowCheck w A κ) t) := by
  induction κ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ κ ih =>
  intro hg
  have hF := self_hold hg
  have hbind : ∀ t j, (belowCheck w A κ).bind κ.frame κ.expr t j :=
    fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
  have O : Below w A (belowCheck w A κ) κ :=
    { inst := fun _ => trivial
      out := fun {r o} hgr hlt hFr ho =>
        HoldO.mono (fun _ _ => trivial) (bind_transfer hlt hFr) ((ih r hlt hgr).1 o ho)
      elem := fun {r t} hgr hlt hFr ht =>
        HoldT.mono (fun _ _ => trivial) (bind_transfer hlt hFr) ((ih r hlt hgr).2 t ht) }
  exact ⟨fun o ho => mayOut_below hR O hg hF hbind ho, fun t ht => elem_below hR O hg hF hbind ht⟩

/-- **`ElemsBelow` at every good place**, in a ranked world. -/
theorem elemsBelow_of_ranked (hR : RankedWorld w A) : ∀ κ, GoodP w A κ → ElemsBelow w A κ := by
  intro κ hg t ht Ψ hΨ ys β op R hb
  obtain ⟨cs, ρ, hc, hρ, rfl⟩ := hΨ
  have hT := (below_all hR κ hg).2 t ht
  have hFΨ := chainT_hold hc hT ρ hρ
  have hk : ρ.frame.bound[ys.length]? = some (β, op) := by rw [hb]; simp
  have h := hFΨ.binds _ _ hk
  have e : outside ρ.frame.instance ρ.frame.bound ρ.frame.owner ys.length =
      .mk ρ.frame.instance R ρ.frame.owner := by
    simp only [outside, hb]
    simp
  rw [e] at h
  exact h

end OutcomeChain

namespace OutcomeReach

open OutcomeChain

variable {w : World} {A : Annotations}

/-- **Part 2 of `ChainSlots` from the binders of the chain frames** alone (`ElemsBelow` holds in the
world of a reached place: `elemsBelow_of_ranked`). -/
theorem chainNoFork_of_chainProv (hP : ChainProv w A) : ChainNoFork w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  exact chainNoFork_of hP (elemsBelow_of_ranked (QueryDepthW.Rank.ranked_world H))
    (aboveInside_of_hyp H) π M rs o hπ hel hch hs hv

/-- **`ChainSlots` from the premises left**: `ReachedHold` and Claim B (`ChainFrames`). -/
theorem chainSlots_of_reachedHold (hRH : ReachedHold w A) (hB : ChainFrames w A) : ChainSlots w A :=
  chainSlots_of (chainNoFork_of_chainProv (chainProv_of_hold hRH)) hB

/-- **`WorldDepth` from the premises left**. -/
theorem worldDepth_of_reachedHold (hRH : ReachedHold w A) (hB : ChainFrames w A) : WorldDepth w A :=
  worldDepth_of_chainSlots (chainSlots_of_reachedHold hRH hB)

end OutcomeReach

end Lemma.Ir
