module
public import Proofs.QueryRankWorldKeys

/-! Part R of the finite world (`sim_plan.md` section F), the read group: the rules of a member, a
binder, a projection, `first`, `last`, `unique` and `index` (`Step`), and the world rules `member`,
`head`, `tail` and `keys` (`AStep`) and `keyPlace` (`MayRead'`) of a good place read good places below
it and give values below it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## A member -/

theorem RKR.stepR_name (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Nat} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .name l⟩ rs o) : RKStep w A M ⟨Φ, .name l⟩ rs o := by
  intro hg hM
  cases h with
  | name hD hm hMm =>
    rename_i D m
    have hR := H.setup.planned.haccepted.hranked
    obtain ⟨ht, hF⟩ := hg.inv
    obtain ⟨r0, l0, h0⟩ := ht
    obtain ⟨_, _, _, _, _, _, _, hFT, _⟩ := tiedW_inv (by simp) h0
    obtain ⟨-, hiT, -, -⟩ := TS.frameW_inv hFT
    obtain ⟨hgm, htm⟩ := member_good H (RKR.goodF_inst hF) hiT hD hm
    have hlt : μ w A ⟨Φ.instance.frame l, m.expr⟩ < μ w A ⟨Φ, .name l⟩ := by
      refine mu_lt ⟨r0, l0, h0⟩ (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_
      obtain ⟨_, _, _, _, a, hd, hocc, _, h1, h2⟩ := tiedW_inv (by simp) h
      have hb := (hocc.ranked hR).name_inv
      rw [hocc.definition, hd] at hb
      refine ⟨_, _, htm, ?_⟩
      subst h1 h2
      rcases hb with hb | ⟨hb1, hb2⟩
      · exact Or.inl hb
      · exact Or.inr (Or.inr (Or.inl ⟨hb1, rfl, hb2⟩))
    refine ⟨fun r hr => ?_, OutRk.mono ((hM _ (by simp) _ hMm).2 hgm) (le_of_lt hlt)⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨hgm, hlt⟩

/-! ## A binder -/

/-- The thunk that a binder of a good place is bound to is below a place below it: at the position
`0` its list operand in the frame outside, at another position a thunk below that operand. -/
theorem RKR.binder_below (H : TS.Hyp w A L) {Φ : Frame} {k : Nat} {t : Thunk} {jj : Nat}
    {op : Expr} (hg : GoodP w A ⟨Φ, .binder k⟩) (hb : Φ.bound[k]? = some ((t, jj), op)) :
    ∃ κ, GoodT w A κ t ∧ μ w A κ < μ w A ⟨Φ, .binder k⟩ := by
  have hR := H.setup.planned.haccepted.hranked
  obtain ⟨ht, hF⟩ := hg.inv
  rcases Φ with ⟨i, bs, ow⟩
  have hk' : bs[k]? = some ((t, jj), op) := hb
  have hop : (Frame.mk i bs ow).operators[k]? = some op := by
    show (bs.map (·.2))[k]? = some op
    rw [List.getElem?_map, hk']
    rfl
  cases hF with
  | mk hi hbs =>
  have hB := hbs k _ _ _ hk'
  obtain ⟨l, b, hbo, hT⟩ : ∃ l b, op.bodyOp? = some (l, b) ∧
      GoodT w A ⟨outside i bs ow k, l⟩ t := by
    cases hB with
    | zero hb' hgl => exact ⟨_, _, hb', .pending hgl le_rfl⟩
    | pos hb' _ ht' => exact ⟨_, _, hb', ht'⟩
  refine ⟨_, hT, mu_lt ht (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_⟩
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, hFT, h1, h2⟩ := tiedW_inv (by simp) h
  obtain ⟨Γ', ns', ops', a_op, al, ab, l₀, b₀, g1, g2, g3, g4, g5, g6, g7⟩ :=
    OccR.operatorAtW k hocc hop
  rw [hbo] at g2
  simp only [Option.some.injEq, Prod.mk.injEq] at g2
  obtain ⟨rfl, rfl⟩ := g2
  have hrk := (hocc.ranked hR).binder_inv g4
  have hΓ : Γ' = ⟨Γ.definition, Γ.binders.drop (k + 1)⟩ := by
    cases Γ'; simp only at g5 g6; subst g5 g6; rfl
  subst hΓ g7
  have hFo : FrameTyW w.ctx.prog A (outside i bs ow k) ⟨Γ.definition, Γ.binders.drop (k + 1)⟩
      (ns.drop (k + 1)) := frameW_drop hFT (k + 1)
  have hops : (outside i bs ow k).operators = (Frame.mk i bs ow).operators.drop (k + 1) := by
    simp [outside, Frame.operators, Frame.bound, List.map_drop]
  have hocc' : OccR w.ctx.prog A d ⟨Γ.definition, Γ.binders.drop (k + 1)⟩ (ns.drop (k + 1)) ops'
      (outside i bs ow k).operators (outside i bs ow k).owner l al := by
    rw [hops]
    exact OccR.operand g1 hbo g3
  have hlt : k < bs.length := (List.getElem?_eq_some_iff.mp hk').1
  refine ⟨al.rank, al.layer, tiedW_of ?_ hd hocc' hFo, ?_⟩
  · exact (g1.operand_not_sizeOf H.setup hbo).1
  · subst h1 h2
    simp only at hrk
    have hrows : rowsL w ⟨outside i bs ow k, l⟩ = rowsL w ⟨Frame.mk i bs ow, .binder k⟩ := rfl
    have hlen : (outside i bs ow k).bound.length < (Frame.mk i bs ow).bound.length := by
      simp [outside, Frame.bound]; omega
    rcases Nat.lt_or_ge al.rank a.rank with h | h
    · exact Or.inl h
    have hre : al.rank = a.rank := by omega
    rcases Nat.lt_or_ge al.layer a.layer with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨hre, hrows, h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hre, hrows, by omega, hlen⟩))

theorem RKR.stepR_binder (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {k : Nat} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .binder k⟩ rs o) : RKStep w A M ⟨Φ, .binder k⟩ rs o := by
  intro hg hM
  cases h with
  | binder ht hF =>
    obtain ⟨jj, op, hb, -⟩ := TS.binders_getElem ht
    obtain ⟨κ, htt, hlt⟩ := RKR.binder_below H hg hb
    exact RKR.forces hF htt hlt (fun r hr o' h' => (hM r hr o' h').2)

/-! ## A projection -/

theorem RKR.stepR_project (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .project e l ds ty⟩ rs o) :
    RKStep w A M ⟨Φ, .project e l ds ty⟩ rs o := by
  intro hg hM
  have hpe := RKR.project_operand H hg
  cases h with
  | project he hD hm hMm =>
    have hjo := hM _ (by simp) _ he
    obtain ⟨hgm, hlt⟩ := RKR.project_lt H hg hjo.1 (RKR.goodI_of (hjo.2 hpe.1 _ rfl)) hD hm
    refine ⟨fun r hr => ?_, OutRk.mono ((hM _ (by simp) _ hMm).2 hgm) (le_of_lt hlt)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hpe
    · exact ⟨hgm, hlt⟩
  | projectNone _ hn =>
    refine ⟨fun r hr => ?_, outRk_noValue hn⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact hpe

theorem RKR.aStep_member (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hjR : RKOut w A ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (h : M ⟨j.frame l, m.expr⟩ = some o) :
    RKStep w A M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o := by
  intro hg hM
  have hpe := RKR.project_operand H hg
  obtain ⟨hgm, hlt⟩ := RKR.project_lt H hg hj (RKR.goodI_of (hjR hpe.1 _ rfl)) hD hm
  refine ⟨fun r hr => ?_, OutRk.mono ((hM _ (by simp) _ h).2 hgm) (le_of_lt hlt)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hpe
  · exact ⟨hgm, hlt⟩

/-! ## `first` and `last` -/

/-- A good pick of an element of a list of its good list operand reads below it and gives values
below it. -/
theorem RKR.pick (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {x l : Expr} {v : Value}
    {ts : List Thunk} {t : Thunk} {rt : List Place} {o : Outcome} (hg : GoodP w A ⟨Φ, x⟩)
    (hx : x.picksFrom? = some l) (hlR : RKOut w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (ht : t ∈ ts) (h : Forces M t rt o) (hM : RKMemo w A M (⟨Φ, l⟩ :: rt)) :
    (∀ r ∈ (⟨Φ, l⟩ :: rt : List Place), GoodP w A r ∧ μ w A r < μ w A ⟨Φ, x⟩) ∧
      OutRk w A ⟨Φ, x⟩ o := by
  have hop := ranked_operand H hg (Or.inr (Or.inl hx))
  have htt := RKR.goodT_asList (hlR hop.1 v rfl) hv ht
  obtain ⟨h1, h2⟩ := RKR.forces h htt hop.2
    (fun r hr o' h' => (hM r (List.mem_cons_of_mem _ hr) o' h').2)
  refine ⟨fun r hr => ?_, h2⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hop
  · exact h1 r hr

/-- `first` and `last` of an empty list, or of a list operand with no value. -/
theorem RKR.pick_none (H : TS.Hyp w A L) {Φ : Frame} {x l : Expr} {o : Outcome}
    (hg : GoodP w A ⟨Φ, x⟩) (hx : x.picksFrom? = some l) (hn : o.NoValue) :
    (∀ r ∈ ([⟨Φ, l⟩] : List Place), GoodP w A r ∧ μ w A r < μ w A ⟨Φ, x⟩) ∧
      OutRk w A ⟨Φ, x⟩ o := by
  refine ⟨fun r hr => ?_, outRk_noValue hn⟩
  simp only [List.mem_singleton] at hr
  subst hr
  exact ranked_operand H hg (Or.inr (Or.inl hx))

theorem RKR.raise_noValue (c : Ctx) (Φ : Frame) (r : Requirement) : (c.raise Φ r).NoValue := by
  intro v hv
  simp [Ctx.raise] at hv

theorem RKR.stepR_first (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .first l⟩ rs o) : RKStep w A M ⟨Φ, .first l⟩ rs o := by
  intro hg hM
  cases h with
  | first hl hv hF =>
    exact RKR.pick H hg rfl (hM _ List.mem_cons_self _ hl).2 hv List.mem_cons_self hF hM
  | firstEmpty _ _ => exact RKR.pick_none H hg rfl (RKR.raise_noValue _ _ _)
  | firstNone _ hn => exact RKR.pick_none H hg rfl hn

theorem RKR.stepR_last (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .last l⟩ rs o) : RKStep w A M ⟨Φ, .last l⟩ rs o := by
  intro hg hM
  cases h with
  | last hl hv ht hF =>
    exact RKR.pick H hg rfl (hM _ List.mem_cons_self _ hl).2 hv (List.mem_of_getLast? ht) hF hM
  | lastEmpty _ _ => exact RKR.pick_none H hg rfl (RKR.raise_noValue _ _ _)
  | lastNone _ hn => exact RKR.pick_none H hg rfl hn

theorem RKR.aStep_head (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk}
    {ts : List Thunk} {rt : List Place} {o : Outcome} (hlR : RKOut w A ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) :
    RKStep w A M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o :=
  fun hg hM => RKR.pick H hg rfl hlR hv List.mem_cons_self h hM

theorem RKR.aStep_tail (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {v : Value}
    {ts : List Thunk} {t : Thunk} {rt : List Place} {o : Outcome}
    (hlR : RKOut w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some t)
    (h : Forces M t rt o) : RKStep w A M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o :=
  fun hg hM => RKR.pick H hg rfl hlR hv (List.mem_of_getLast? ht) h hM

/-! ## `unique` and `index` -/

theorem RKR.uniqIndex (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool}
    {rs : List Place} {o : Outcome} (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcase : (rs = [⟨Φ, l⟩] ∧ o.NoValue) ∨ ∃ v ts rs' os, M ⟨Φ, l⟩ = some (.val v) ∧
      v.asList? = some ts ∧ Lemma.Ir.Keys w.ctx M ts rs' os ∧
      strict os (keyedOut w.ctx Φ b) = some o ∧ rs = ⟨Φ, l⟩ :: rs') :
    RKStep w A M ⟨Φ, x⟩ rs o := by
  intro hg hM
  have hx' : x = .unique l ∨ x = .index l := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hop := ranked_operand H hg (Or.inr (Or.inr hx'))
  rcases hcase with ⟨rfl, hn⟩ | ⟨v, ts, rs', os, hm, hva, hk, ho, rfl⟩
  · refine ⟨fun r hr => ?_, outRk_noValue hn⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact hop
  · have hMl := hM _ List.mem_cons_self _ hm
    have hlv := hMl.2 hop.1
    have hts : ∀ t ∈ ts, GoodT w A ⟨Φ, l⟩ t := fun t ht => RKR.goodT_asList (hlv v rfl) hva ht
    have hOl := TS.mayOut_ok H hMl.1
    obtain ⟨h1, h2⟩ := RKR.keysC H hk hg hx' hop.2 hts
      (fun t ht d Γ ns pa E hP hT => (TS.seekOperand_elems hOl hva hP hT).2 t ht)
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
    refine ⟨fun r hr => ?_, RKR.keyedOut_rk h2 ho⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hop
    · exact h1 r hr

theorem RKR.stepR_unique (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .unique l⟩ rs o) : RKStep w A M ⟨Φ, .unique l⟩ rs o := by
  cases h with
  | unique hm hva hk ho =>
    exact RKR.uniqIndex H (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨_, _, _, _, hm, hva, hk, ho, rfl⟩)
  | uniqueNone _ hn => exact RKR.uniqIndex H (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, hn⟩)

theorem RKR.stepR_index (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .index l⟩ rs o) : RKStep w A M ⟨Φ, .index l⟩ rs o := by
  cases h with
  | index hm hva hk ho =>
    exact RKR.uniqIndex H (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨_, _, _, _, hm, hva, hk, ho, rfl⟩)
  | indexNone _ hn => exact RKR.uniqIndex H (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, hn⟩)

theorem RKR.aStep_keys (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool}
    {v : Value} {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hlR : RKOut w A ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) (hKR : RKR.Keys w A ts rs os)
    (ho : strict os (keyedOut w.ctx Φ b) = some o) :
    RKStep w A M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o := by
  intro hg _
  have hx' : x = .unique l ∨ x = .index l := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hop := ranked_operand H hg (Or.inr (Or.inr hx'))
  have hts : ∀ t ∈ ts, GoodT w A ⟨Φ, l⟩ t :=
    fun t ht => RKR.goodT_asList (hlR hop.1 v rfl) hv ht
  obtain ⟨h1, h2⟩ := hKR ⟨Φ, l⟩ ⟨Φ, x⟩ hop.2 hts
    (fun t ht j hj hjI ps hk p hp => RKR.keyPlaces_elem H hg hx' (ElemFrom.list hl hv ht) hj hjI hk hp)
  refine ⟨fun r hr => ?_, RKR.keyedOut_rk h2 ho⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hop
  · exact h1 r hr

theorem RKR.mayRead_keyPlace (H : TS.Hyp w A L) {Φ : Frame} {x l : Expr} {t : Thunk}
    {j : Instance} {ps : List Place} {ρ : Place} (hx : x = .unique l ∨ x = .index l)
    (ht : ElemFrom w ⟨Φ, l⟩ t) (htR : RKEl w A ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j)))
    (hjR : RKForce w A t (.val (.inst j))) (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) :
    RKRead w A ⟨Φ, x⟩ ρ := by
  intro hg
  have hop := ranked_operand H hg (Or.inr (Or.inr hx))
  exact RKR.keyPlaces_elem H hg hx ht hj (RKR.goodI_of (hjR _ (htR hop.1) _ rfl)) hk hρ

end Rank

end QueryDepthW

end Lemma.Ir
