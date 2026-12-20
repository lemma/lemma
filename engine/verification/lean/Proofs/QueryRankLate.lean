module

public import Proofs.QueryFamilyBase
public import Proofs.QueryOutcomeRankPrefix

/-! **The read of a step after a prefix, in a world with late reads** (`RankPrefix.step_rank_prefix`).

The read `rs[k]` of a step at a good place is good and below it in `μ`, when the reads before it have
outcomes of the world. In a world with late reads a place that may change may have elements that are
not below it, so the step takes nothing through the value of such a place (`Expr.through?`,
`Expr.bodyOp?`). The other values that a step reads through are instances, which are good wherever they
come from. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family StepPrefix RankPrefix

variable {w : World} {A : Annotations}

/-! ## Occurrences -/

theorem _root_.Lemma.Ir.OccR.toT {P : Program} {d : Nat} {Γ : Scope} {ops : List (Nat × Nat)}
    {oe : List Expr} {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P A d Γ ops oe ow e a) :
    OccT P d Γ oe ow e := by
  induction h with
  | member hD hm => exact .member hD hm
  | size hD ht hr => exact .size hD ht hr
  | sizeOf hD ht hr => exact .sizeOf hD ht hr
  | part _ hp hn hg ih => exact .part ih (List.of_mem_zip hp).1 hn hg
  | operand _ hb _ ih => exact .operand ih hb
  | body _ hb _ hT hty _ ih => exact .body ih hb hT hty
  | fallback _ hp ih =>
    have hf := (List.of_mem_zip hp).1
    rw [Option.mem_toList] at hf
    cases hf
    exact .fallback ih

/-! ## Clean frames -/

theorem CleanF.inst {P : Program} {Φ : Frame} (h : CleanF P A Φ) : CleanI P A Φ.instance := by
  cases h with
  | mk hi => exact hi

theorem CleanI.arg {P : Program} {i : Instance} (h : CleanI P A i) {l : Nat} {t : Thunk}
    (ht : i.argument l = some t) : CleanT P A t := by
  cases h with
  | mk h => exact h _ (RKP.argument_mem ht)

/-- A frame of an instance, with no binder. -/
theorem CleanI.frameOf {P : Program} {i : Instance} (h : CleanI P A i) (l : Option Nat) :
    CleanF P A (i.frameOf l) :=
  .mk h (by simp) (by simp)

theorem CleanF.binder {P : Program} {Φ : Frame} (h : CleanF P A Φ) {k : Nat} {t : Thunk}
    (ht : Φ.binders[k]? = some t) : CleanT P A t := by
  cases h with
  | mk _ hb _ =>
    simp only [Frame.binders, Frame.bound, List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨b, hbk, rfl⟩ := ht
    exact hb b (List.mem_of_getElem? hbk)

theorem CleanF.extend {P : Program} {Φ : Frame} (h : CleanF P A Φ) {op : Expr} {t : Thunk} {j : Nat}
    (ht : CleanT P A t)
    (hr : j ≠ 0 → ∀ l b, op.bodyOp? = some (l, b) → ∀ dd, TyAt P A ⟨Φ, l⟩ (.list (.row dd)) →
      RowT P A t) : CleanF P A (Φ.extend op t j) := by
  cases h with
  | mk hi hb hr' =>
    refine .mk hi (fun b hm => ?_) fun k t' j' op' l b hk hj hb' dd hT => ?_
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ht
      · exact hb b hm
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
        exact hr hj l b hb' dd hT
      | succ k => exact hr' k t' j' op' l b hk hj hb' dd hT

theorem CleanT.reads {P : Program} {t : Thunk} (h : CleanT P A t) {ρ : Place} (hρ : ρ ∈ t.reads) :
    CleanF P A ρ.frame := by
  cases h with
  | ready => simp [Thunk.reads] at hρ
  | pending h =>
    simp only [Thunk.reads, List.mem_singleton] at hρ
    subst hρ
    exact h

theorem CleanV.inst {P : Program} {j : Instance} (h : CleanV P A (.inst j)) : CleanI P A j := by
  cases h with
  | mk hi => exact hi j rfl

theorem CleanV.elem {P : Program} {v : Value} (h : CleanV P A v) {ts : List Thunk}
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) : CleanT P A t := by
  cases h with
  | mk _ hl => exact hl ts hv t ht

/-! ## What the outcome of a read is -/

/-- **What a step takes of the outcome `o` of a place `π` that it read**: it is an outcome of the world
of the specification; its thunks are below the place when the place is `Tight`, its instances are good,
and in a world with late reads its frames are clean, and it is `RowOk` when the place is `Tight`. -/
structure Fact (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop where
  out : Ir.MayOut w π o
  rank : GoodP w A π → w.Tight π → OutRk w A π o
  loose : GoodP w A π → ∀ v, o = .val v → ∃ κ, GoodV w A κ v
  row : w.cut → GoodP w A π → w.Tight π → ∀ v, o = .val v → RowOk w.ctx.prog A π v
  clean : w.cut → GoodP w A π → ∀ v, o = .val v → CleanV w.ctx.prog A v

theorem Fact.goodI {π : Place} {j : Instance} (h : Fact w A π (.val (.inst j))) (hg : GoodP w A π) :
    GoodI w A j := by
  obtain ⟨κ, hκ⟩ := h.loose hg _ rfl
  exact RKR.goodI_of hκ

theorem fact_of (F : FamWorld w A) {π : Place} {o : Outcome} (h : MayOut w π o) : Fact w A π o where
  out := h.sound F.sound
  rank hg ht := F.ranked.out hg h ht
  loose hg _ hv := F.ranked.loose hg (hv ▸ h)
  row hc hg ht _ hv := F.ranked.row hc hg (hv ▸ h) ht
  clean hc hg _ hv := F.ranked.clean hc hg (hv ▸ h)

/-! ## The read of a step after a prefix -/

/-- **A read of a good place by one of the ways a rule reads, after outcomes of the world, is good
and below it**, in a world with late reads, for a place that is no `given`, no application, no size
and no unit, when nothing is taken through the value of a place that may change. -/
theorem readVia_rank (H : TS.Hyp w A) (hcut : w.cut) {M : Memo} {pre : List Place} {π σ : Place}
    (hg : GoodP w A π) (hpre : ∀ r ∈ pre, ∀ o, M r = some o → Fact w A r o)
    (hthr : ∀ x, π.expr.through? = some x → (∀ t ks, π.expr ≠ .lookup t ks) →
      ¬ w.Changes ⟨π.frame, x⟩)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hng : ¬ π.expr.IsGiven) (hap : ∀ f n args, π.expr ≠ .apply f n args)
    (hsz : ∀ m u, π.expr ≠ .sizeOf m u) (hu : ∀ fs, π.expr ≠ .unit fs)
    (h : ReadVia w.ctx M pre π σ) : GoodP w A σ ∧ μ w A σ < μ w A π := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hg, hcl⟩ := hg
  replace hcl := hcl hcut
  simp only at hng hap hsz hu hthr hbody hcl
  cases h with
  | part hx hb =>
    refine And.imp_left (fun h => ⟨h, fun _ => hcl⟩) ?_
    cases hbo : e.bodyOp? with
    | some p =>
      obtain ⟨l, b⟩ := p
      have hxl := hb l b hbo
      subst hxl
      exact ranked_operand H hg (Or.inl (by simp [hbo]))
    | none => exact RKB.part H hx hbo hng hsz hap hg
  | size he => exact absurd he (hsz _ _)
  | «name» he hD hm =>
    simp only at he
    subst he
    rename_i l D m
    have hR := H.setup.planned.hranked
    obtain ⟨ht, hF⟩ := hg.inv
    obtain ⟨r0, l0, h0⟩ := ht
    obtain ⟨_, _, _, _, _, _, hFT, _⟩ := tiedW_inv (by simp) h0
    obtain ⟨-, hiT, -, -⟩ := TS.frameW_inv hFT
    obtain ⟨hgm, htm⟩ := member_good H (RKR.goodF_inst hF) hiT hD hm
    refine ⟨⟨hgm, fun _ => hcl.inst.frameOf _⟩, ?_⟩
    refine mu_lt ⟨r0, l0, h0⟩ (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_
    obtain ⟨_, _, _, a, hd, hocc, _, h1, h2⟩ := tiedW_inv (by simp) h
    have hb := (hocc.ranked hR).name_inv
    rw [hocc.definition, hd] at hb
    refine ⟨_, _, htm, ?_⟩
    subst h1 h2
    rcases hb with hb | ⟨hb1, hb2⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inr (Or.inl ⟨hb1, rfl, hb2⟩))
  | binder he ht hσ =>
    simp only at he
    subst he
    obtain ⟨jj, op, hb, -⟩ := TS.binders_getElem ht
    obtain ⟨κ, htt, hlt⟩ := RKR.binder_below H hg hb
    exact (RKR.reads_lt htt hlt _ hσ).imp_left fun h => ⟨h, fun _ => (hcl.binder ht).reads hσ⟩
  | arg he => simp only at he; simp [he, Expr.IsGiven] at hng
  | member he hp hj hD hm =>
    simp only at he
    subst he
    obtain ⟨hpe, -⟩ := RKR.project_operand H hg
    have hmo := hpre _ hp _ hj
    have hpe' : GoodP w A ⟨Φ, _⟩ := ⟨hpe, fun _ => hcl⟩
    exact (RKR.project_lt H hg hmo.out (hmo.goodI hpe') hD hm
      fun ⟨d, Γ, ops, a, dd, hd, ho, hF, hT⟩ =>
        (hmo.row hcut hpe' (fun _ => hthr _ rfl (by simp)) _ rfl).1 dd ⟨Γ, hd ▸ ho.toT, hF, hT⟩
          _ rfl).imp_left
        fun h => ⟨h, fun _ => (hmo.clean hcut hpe' _ rfl).inst.frameOf _⟩
  | elem hb hp hl hv ht =>
    rename_i l b v ts i t
    simp only at hb
    have hmo := hpre _ hp _ hl
    have hgl := (ranked_operand H hg (l := l) (Or.inl (by simp [hb]))).1
    have hgl' : GoodP w A ⟨Φ, _⟩ := ⟨hgl, fun _ => hcl⟩
    have htt : w.Tight ⟨Φ, _⟩ := fun _ => hbody _ _ hb
    exact (RKI.body_pos H hg hb (RKI.elems H hg hb hmo.out (fun _ => hmo.rank hgl' htt) hv _
      (List.mem_of_getElem? ht)) (by omega)).imp_left fun h => ⟨h, fun _ =>
        hcl.extend ((hmo.clean hcut hgl' _ rfl).elem hv (List.mem_of_getElem? ht)) fun _ l' b' hb' dd hT => by
          rw [hb] at hb'
          cases hb'
          exact (hmo.row hcut hgl' htt _ rfl).2 dd hT ts hv _ (List.mem_of_getElem? ht)⟩
  | pick hx hp hl hv ht hσ =>
    rename_i l v ts t
    simp only at hx
    have hop : Ir.GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ := by
      refine ranked_operand H hg ?_
      rcases hx with rfl | rfl | ⟨cnd, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have htt : w.Tight ⟨Φ, l⟩ := by
      intro _
      rcases hx with rfl | rfl | ⟨cnd, rfl⟩ | rfl | rfl
      · exact hthr _ rfl (by simp)
      · exact hthr _ rfl (by simp)
      · exact hbody _ _ rfl
      · exact hthr _ rfl (by simp)
      · exact hthr _ rfl (by simp)
    have hmo := hpre _ hp _ hl
    have hgl' : GoodP w A ⟨Φ, l⟩ := ⟨hop.1, fun _ => hcl⟩
    have hT := RKR.goodT_asList (hmo.rank hgl' htt _ rfl) hv ht
    exact (RKR.reads_lt hT hop.2 _ hσ).imp_left fun h =>
      ⟨h, fun _ => ((hmo.clean hcut hgl' _ rfl).elem hv ht).reads hσ⟩
  | keyPlace hx hp hl hv ht hj hrt hk hσ =>
    rename_i l v ts t rt j ps
    simp only at hx
    have hop : Ir.GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ :=
      ranked_operand H hg (Or.inr (Or.inr hx))
    have htt : w.Tight ⟨Φ, l⟩ := by
      intro _
      rcases hx with rfl | rfl
      · exact hthr _ rfl (by simp)
      · exact hthr _ rfl (by simp)
    have hmo := hpre _ hp _ hl
    have hgl' : GoodP w A ⟨Φ, l⟩ := ⟨hop.1, fun _ => hcl⟩
    have hT := RKR.goodT_asList (hmo.rank hgl' htt _ rfl) hv ht
    have hcT := (hmo.clean hcut hgl' _ rfl).elem hv ht
    have hel : Ir.ElemFrom w ⟨Φ, l⟩ t := .list hmo.out hv ht
    have hfo : Ir.ForceOut w t (.val (.inst j)) ∧ GoodI w A j ∧ CleanI w.ctx.prog A j := by
      cases hj with
      | ready =>
        refine ⟨.ready, ?_⟩
        cases hT with
        | ready hv' =>
          cases hcT with
          | ready hc => exact ⟨RKR.goodI_of hv', hc.inst⟩
      | pending hM =>
        have hm' := hpre _ (hrt _ List.mem_cons_self) _ hM
        refine ⟨.pending hm'.out, ?_⟩
        cases hT with
        | pending hg' _ =>
          cases hcT with
          | pending hc =>
            have hg2 : GoodP w A ⟨_, _⟩ := ⟨hg', fun _ => hc⟩
            exact ⟨hm'.goodI hg2, (hm'.clean hcut hg2 _ rfl).inst⟩
    refine (RKR.keyPlaces_elem H hg hx hel hfo.1 hfo.2.1 hk hσ).imp_left fun h => ⟨h, fun _ => ?_⟩
    obtain ⟨-, l', m, -, -, rfl⟩ := TS.keyPlaces_mem hk hσ
    exact hfo.2.2.frameOf _
  | unitSize he => exact absurd he (hu _)
  | supplied he => simp only at he; simp [he, Expr.IsGiven] at hng

/-- **The read of a step after a prefix, in a world with late reads.** -/
theorem cut_step_rank (H : TS.Hyp w A) (hcut : w.cut) {M : Memo} {π σ : Place} {rs : List Place}
    {o : Outcome} {k : Nat}
    (hreq : ∀ l fb, π.expr = .given l fb →
      π.frame.instance.argument l = none → w.ctx.req (π.frame.keyOf l) = none)
    (hg : GoodP w A π)
    (hs : Step w.ctx M π rs o) (hk : rs[k]? = some σ)
    (hpre : ∀ r ∈ rs.take k, ∀ o, M r = some o → Fact w A r o)
    (hthr : ∀ x, π.expr.through? = some x → (∀ t ks, π.expr ≠ .lookup t ks) →
      ¬ w.Changes ⟨π.frame, x⟩)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    GoodP w A σ ∧ μ w A σ < μ w A π := by
  obtain ⟨Φ, e⟩ := π
  have hcl : CleanF w.ctx.prog A Φ := hg.2 hcut
  by_cases hgv : e.IsGiven
  · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
      cases e <;> simp_all [Expr.IsGiven]
    cases hs with
    | givenBound hb hf =>
      obtain ⟨e, Ψ, rfl, hgA, hrk⟩ := RKP.goodI_arg (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.1.inv.2) hb
      have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
        rw [(RKP.leaf_given hL).1] at hb
        cases hb
      have hlt := RKP.good_lt_given H hg.1 hnl hgA hrk
      cases hf with
      | pending _ =>
        rw [single_get hk]
        exact ⟨⟨hgA, fun _ => (hcl.inst.arg hb).reads (by simp [Thunk.reads])⟩, hlt⟩
    | givenSupplied hb _ _ hr _ => exact absurd ((hreq _ _ rfl hb).symm.trans hr) (by simp)
    | @givenFallback _ _ e' _ hb hr hM' =>
      have hnl : ¬ LeafW w ⟨Φ, .given l (some e')⟩ := fun hL => by
        obtain ⟨-, -, -, -, -, -, -, hrq⟩ := RKP.leaf_given hL
        rcases hrq with ⟨n, hn⟩ | h0
        · exact absurd ((hreq _ _ rfl hb).symm.trans hn) (by simp)
        · cases h0
      rw [single_get hk]
      exact (RKP.fallback_lt H hg.1 hnl).imp_left fun h => ⟨h, fun _ => hcl⟩
    | givenPresent => simp at hk
  · by_cases hap : ∃ f n args, e = .apply f n args
    · obtain ⟨f, n, args, rfl⟩ := hap
      cases hs
      simp at hk
    · by_cases hsz : ∃ m u, e = .sizeOf m u
      · obtain ⟨m, u, rfl⟩ := hsz
        cases hs with
        | sizeOf hΦ hD he hMm ho =>
          rw [single_get hk]
          exact (sizeOf_rank H hg.1 hΦ hD he).imp_left fun h => ⟨h, fun _ => hcl⟩
      · by_cases hun : ∃ fs, e = .unit fs
        · obtain ⟨fs, rfl⟩ := hun
          have hpart : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)),
              Ir.GoodP w A x ∧ μ w A x < μ w A ⟨Φ, .unit fs⟩ := by
            intro x hx
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact RKB.part H (p := f.1) (by simp only [Expr.parts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
              rfl (by simp [Expr.IsGiven]) (by simp) (by simp) hg.1
          have hfr : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)), x.frame = Φ := by
            intro x hx
            obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
            rfl
          have hgx : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)), GoodP w A x := fun x hx =>
            ⟨(hpart x hx).1, fun _ => by rw [hfr x hx]; exact hcl⟩
          cases hs with
          | unit hgs hss ho =>
            rcases split_append hk with ⟨h1, -⟩ | ⟨k', h1, h2, -⟩
            · have hm := List.mem_of_getElem? h1
              exact ⟨hgx _ hm, (hpart _ hm).2⟩
            · have hF := fun x hx o' hx' => hpre x (h2 x hx) o' hx'
              refine (RKB.unit_size H hg.1 hgs hpart (fun x hx o' hx' => ⟨(hF x hx o' hx').out,
                fun j hj _ => (hj ▸ hF x hx o' hx').goodI (hgx x hx)⟩)
                (List.mem_of_getElem? h1)).imp_left fun h => ⟨h, fun _ => ?_⟩
              obtain ⟨k, nm, j, hnm, hos, rfl⟩ := Lemma.Ir.QuerySimGiven.sizePlaces_mem (List.mem_of_getElem? h1)
              obtain ⟨p, hpk, hM⟩ := RKB.gets_get hgs k _ hos
              have hp := List.mem_of_getElem? hpk
              exact ((hF p hp _ hM).clean hcut (hgx p hp) _ rfl).inst.frameOf none
        · exact readVia_rank H hcut hg hpre hthr hbody hgv (fun f n args h => hap ⟨f, n, args, h⟩)
            (fun m u h => hsz ⟨m, u, h⟩) (fun fs h => hun ⟨fs, h⟩) (step_readVia hs hk)

/-- **A read of a good place by one of the ways a rule reads, after outcomes of the world, is good
and below it**, for a place that is no `given`, no application, no size and no unit. -/
theorem via_rank (F : FamWorld w A) {M : Memo} {pre : List Place} {π σ : Place}
    (hg : GoodP w A π) (hpre : ∀ r ∈ pre, ∀ o, M r = some o → MayOut w r o)
    (hthr : ∀ x, π.expr.through? = some x → (∀ t ks, π.expr ≠ .lookup t ks) → ¬ w.CutAt π.frame x)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.CutAt π.frame l)
    (hng : ¬ π.expr.IsGiven) (hap : ∀ f n args, π.expr ≠ .apply f n args)
    (hsz : ∀ m u, π.expr ≠ .sizeOf m u) (hu : ∀ fs, π.expr ≠ .unit fs)
    (h : ReadVia w.ctx M pre π σ) : GoodP w A σ ∧ μ w A σ < μ w A π := by
  by_cases hc : w.cut
  · exact readVia_rank F.hyp hc hg (fun r hr o hM => fact_of F (hpre r hr o hM))
      (fun x hx hl h => hthr x hx hl ⟨hc, h⟩) (fun l b hb h => hbody l b hb ⟨hc, h⟩) hng hap hsz hu h
  · exact (RankPrefix.readVia_rank (F.rhyp hc) hg.1 (fun r hr o hM => (hpre r hr o hM).sound F.sound)
      hng hap hsz hu h).imp_left (goodP_of_not_cut hc)

/-- **The read `rs[k]` of a step at a good place is good and below it**, when the reads before it have
outcomes of the world, and the step takes nothing through the value of a place whose late reads it
would need. -/
theorem step_rank_prefix (F : FamWorld w A) {M : Memo} {π σ : Place} {rs : List Place} {o : Outcome}
    {k : Nat} (hg : GoodP w A π) (hs : Step w.ctx M π rs o) (hk : rs[k]? = some σ)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o')
    (hthr : ∀ x, π.expr.through? = some x → (∀ t ks, π.expr ≠ .lookup t ks) → ¬ w.CutAt π.frame x)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.CutAt π.frame l) :
    GoodP w A σ ∧ μ w A σ < μ w A π := by
  by_cases hc : w.cut
  · refine cut_step_rank F.hyp hc (fun _ _ _ _ => F.noReq hc _) hg hs hk (fun r hr o hM => ?_)
      (fun x hx hl h => hthr x hx hl ⟨hc, h⟩) fun l b hb h => hbody l b hb ⟨hc, h⟩
    obtain ⟨i, hi, hri⟩ := mem_take_index hr
    exact fact_of F (hpre i hi r o hri hM)
  · exact (RankPrefix.step_rank_prefix (F.rhyp hc) hg.1 hs hk fun j hj r o' hr hM =>
      (hpre j hj r o' hr hM).sound F.sound).imp_left (goodP_of_not_cut hc)

end Late

end Lemma.Ir
