module

public import Proofs.QueryOutcomeStepPrefix
public import Proofs.QueryRank
public import Proofs.QueryOutcomeReach

/-! Part OE of goal 5, run 9: **the prefix form of part R** (`RankedWorld.step` for a read after a
prefix).

`RankedWorld.step` (and `stepR`) asks for outcomes of the world at every read of a step. A read after
outcomes of the world (`OutcomeReach.ReadsAfter`) has them only before it. `step_rank_prefix`: the
read `rs[k]` of a step at a good place is good and below it in `μ`, when the reads before it have
outcomes of the world. Most rules go through the ways a rule reads (`StepPrefix.ReadVia`,
`readVia_rank`); a `given`, a unit, a size and an application are taken from the step itself (an
application reads nothing; a `given` reads its fallback only when the request does not supply it,
which `ReadVia.part` does not record; the sizes of a unit are read after all its instances). The
reads of a supplied value after a prefix are `readsSup_pre`, the prefix form of
`RKP.readsSup_good`.

`readsAfter_rank` is the statement both `ReadsGood` (OE run 8, `reached_made`) and `ReadsBelow`
(OE run 6) need, at a good place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankPrefix

open QueryDepthW QueryDepthW.Rank StepPrefix

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Indices of a prefix -/

theorem mem_take_index {rs : List Place} {j : Nat} {r : Place} (h : r ∈ rs.take j) :
    ∃ i < j, rs[i]? = some r := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at hi
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte] at hi
    exact ⟨i, hij, hi⟩
  · simp [hij] at hi

/-- The outcomes of the reads before `k` are outcomes of the world, as a property of `rs.take k`. -/
theorem pre_of_index {M : Memo} {rs : List Place} {k : Nat}
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o') :
    ∀ r ∈ rs.take k, ∀ o, M r = some o → MayOut w r o := fun r hr o hM =>
  let ⟨i, hi, hri⟩ := mem_take_index hr
  hpre i hi r o hri hM

/-- Outcomes of the world are below their places (`mayOutR`): an `RKMemo` of the reads `pre`. -/
theorem rkMemo_of (H : TS.Hyp w A L) {M : Memo} {pre : List Place}
    (h : ∀ r ∈ pre, ∀ o, M r = some o → MayOut w r o) : RKMemo w A M pre :=
  fun r hr o hM => ⟨h r hr o hM, mayOutR H (h r hr o hM)⟩

/-! ## The ways a rule reads -/

/-- **A read of a good place by one of the ways a rule reads, after outcomes of the world, is good
and below it**, for a place that is no `given`, no application, no size and no unit. -/
theorem readVia_rank (H : TS.Hyp w A L) {M : Memo} {pre : List Place} {π σ : Place}
    (hg : GoodP w A π) (hpre : ∀ r ∈ pre, ∀ o, M r = some o → MayOut w r o)
    (hng : ¬ π.expr.IsGiven) (hap : ∀ f n args, π.expr ≠ .apply f n args)
    (hsz : ∀ m u, π.expr ≠ .sizeOf m u) (hu : ∀ fs, π.expr ≠ .unit fs)
    (h : ReadVia w.ctx M pre π σ) : GoodP w A σ ∧ μ w A σ < μ w A π := by
  obtain ⟨Φ, e⟩ := π
  simp only at hng hap hsz hu
  cases h with
  | part hx hb =>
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
    have hR := H.setup.planned.haccepted.hranked
    obtain ⟨ht, hF⟩ := hg.inv
    obtain ⟨r0, l0, h0⟩ := ht
    obtain ⟨_, _, _, _, _, _, _, hFT, _⟩ := tiedW_inv (by simp) h0
    obtain ⟨-, hiT, -, -⟩ := TS.frameW_inv hFT
    obtain ⟨hgm, htm⟩ := member_good H (RKR.goodF_inst hF) hiT hD hm
    refine ⟨hgm, ?_⟩
    refine mu_lt ⟨r0, l0, h0⟩ (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_
    obtain ⟨_, _, _, _, a, hd, hocc, _, h1, h2⟩ := tiedW_inv (by simp) h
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
    exact RKR.reads_lt htt hlt _ hσ
  | arg he => simp only at he; simp [he, Expr.IsGiven] at hng
  | member he hp hj hD hm =>
    simp only at he
    subst he
    have hpe := RKR.project_operand H hg
    have hmo := hpre _ hp _ hj
    exact RKR.project_lt H hg hmo (RKR.goodI_of (mayOutR H hmo hpe.1 _ rfl)) hD hm
  | elem hb hp hl hv ht =>
    have hmo := hpre _ hp _ hl
    exact RKI.body_pos H hg hb
      (RKI.elems H hg hb hmo (mayOutR H hmo) hv _ (List.mem_of_getElem? ht)) (by omega)
  | pick hx hp hl hv ht hσ =>
    rename_i l v ts t
    have hop : GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ := by
      refine ranked_operand H hg ?_
      simp only at hx
      rcases hx with rfl | rfl | ⟨cnd, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hmo := hpre _ hp _ hl
    have hT := RKR.goodT_asList (mayOutR H hmo hop.1 _ rfl) hv ht
    exact RKR.reads_lt hT hop.2 _ hσ
  | keyPlace hx hp hl hv ht hj hrt hk hσ =>
    rename_i l v ts t rt j ps
    simp only at hx
    have hop : GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ :=
      ranked_operand H hg (Or.inr (Or.inr hx))
    have hmo := hpre _ hp _ hl
    have hT := RKR.goodT_asList (mayOutR H hmo hop.1 _ rfl) hv ht
    have hel : ElemFrom w ⟨Φ, l⟩ t := ElemFrom.list hmo hv ht
    have hfo : ForceOut w t (.val (.inst j)) ∧ GoodI w A j := by
      cases hj with
      | ready =>
        refine ⟨ForceOut.ready, ?_⟩
        cases hT with
        | ready hv' => exact RKR.goodI_of hv'
      | pending hM =>
        have hm' := hpre _ (hrt _ List.mem_cons_self) _ hM
        refine ⟨ForceOut.pending hm', ?_⟩
        cases hT with
        | pending hg' _ => exact RKR.goodI_of (mayOutR H hm' hg' _ rfl)
    exact RKR.keyPlaces_elem H hg hx hel hfo.1 hfo.2 hk hσ
  | unitSize he => exact absurd he (hu _)
  | supplied he => simp only at he; simp [he, Expr.IsGiven] at hng

/-! ## The reads of a supplied value after a prefix -/

/-- **The prefix form of `RKP.instanceAt_good`**: a read of finding the instance at a path that the
request makes, after reads below their places, is a good leaf. -/
theorem instanceAt_pre (H : TS.Hyp w A L) {M : Memo} {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt w.ctx M q i rs) :
    w.ctx.PathMade q → ∀ d, w.ctx.evidence.site q = some d → ∀ {kk : Nat} {σ : Place},
      rs[kk]? = some σ → RKMemo w A M (rs.take kk) → GoodP w A σ ∧ LeafW w σ := by
  induction h with
  | root hq => intro _ _ _ kk σ hk; simp at hk
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro hmade d hs kk σ hk hM
    subst hq
    obtain ⟨d0, l', args, hs0, hap⟩ := FramesSitedProof.site_app_inv (Ctx.sitesRight w.ctx) hs
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.application n]) (by rw [e2]; simp)
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · exact ih hmade' d0 hs0 h1 (RKP.memo_sub hM h2)
    · have hσ := single_get h1
      subst hσ
      have hMi : RKMemo w A M rs := RKP.memo_sub hM h2
      obtain ⟨hgi, hdi, -, -⟩ := RKP.instanceAt_good H hi hMi hmade' d0 hs0
      have hap' := hap
      rw [← hdi, he] at hap'
      simp only [Option.some.injEq, Prod.mk.injEq] at hap'
      obtain ⟨rfl, rfl⟩ := hap'
      have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hMi)).1
      exact RKP.app_good H hgi hiT he
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro hmade d hs kk σ hk hM
    subst hq
    obtain ⟨d0, D', m', hs0, hD', hm', hg, hty⟩ := Site.inv_row ((Ctx.sitesRight w.ctx _ _).mp hs)
    have hmade' : w.ctx.PathMade p := fun q' l2 j2 rest e2 =>
      hmade q' l2 j2 (rest ++ [.label l, .position (k + 1)]) (by rw [e2]; simp)
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, h2, h3⟩
    · rcases split_append h1 with ⟨h1', h2'⟩ | ⟨k'', h1', h2'', -⟩
      · exact ih hmade' d0 ((Ctx.sitesRight w.ctx _ _).mpr hs0) h1'
          (RKP.memo_sub hM fun x hx => h2 x (h2' x hx))
      · -- the list of the row
        have hσ := single_get h1'
        subst hσ
        have hMi : RKMemo w A M rs := RKP.memo_sub hM fun x hx => h2 x (h2'' x hx)
        obtain ⟨hgi, hdi, hseal, -⟩ :=
          RKP.instanceAt_good H hi hMi hmade' d0 ((Ctx.sitesRight w.ctx _ _).mpr hs0)
        rw [← hdi, hD] at hD'
        cases hD'
        rw [hmm] at hm'
        cases hm'
        obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
        have hip : i.path = p := InstanceAt.path_eq hi
        have harg : i.argument l = none := by
          obtain ⟨p', l', d'', D'', m'', hk, -, -, -, -, -, hns⟩ :=
            H.setup.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
          obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
          simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
          subst hl'
          cases ha : i.argument l with
          | none => rfl
          | some t' => exact (hns (hseal _ t' ha)).elim
        obtain ⟨fb, hfb⟩ := RKP.member_given H hD hmm hg
        have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hMi)).1
        have hgm := (member_good H hgi hiT hD hmm).1
        have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
          refine Or.inl ⟨n, ?_⟩
          show w.ctx.req (i.path ++ [.label l]) = _
          rw [hip]
          exact hn
        exact ⟨hgm, Or.inr ⟨l, fb, D, m, d, hfb, harg, hD, hmm, hty, hrq⟩⟩
    · -- a read of forcing the row: none, as the row is ready
      have hmemL : (⟨i.frame l, m.expr⟩ : Place) ∈ (rs ++ ([⟨i.frame l, m.expr⟩] : List Place) ++ rt).take kk :=
        h2 _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hMi : RKMemo w A M rs :=
        RKP.memo_sub hM fun x hx => h2 x (List.mem_append_left _ hx)
      obtain ⟨hgi, hdi, hseal, -⟩ :=
        RKP.instanceAt_good H hi hMi hmade' d0 ((Ctx.sitesRight w.ctx _ _).mpr hs0)
      rw [← hdi, hD] at hD'
      cases hD'
      rw [hmm] at hm'
      cases hm'
      obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
      have hip : i.path = p := InstanceAt.path_eq hi
      have harg : i.argument l = none := by
        obtain ⟨p', l', d'', D'', m'', hk, -, -, -, -, -, hns⟩ :=
          H.setup.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
        obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
        simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
        subst hl'
        cases ha : i.argument l with
        | none => rfl
        | some t' => exact (hns (hseal _ t' ha)).elim
      obtain ⟨fb, hfb⟩ := RKP.member_given H hD hmm hg
      have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
        refine Or.inl ⟨n, ?_⟩
        show w.ctx.req (i.path ++ [.label l]) = _
        rw [hip]
        exact hn
      obtain ⟨hmo, -⟩ := hM _ hmemL _ hm
      have hel : ElemFrom w ⟨i.frame l, m.expr⟩ t :=
        ElemFrom.list hmo (rfl : (Value.list ts).asList? = some ts) (List.mem_of_getElem? ht)
      rw [hfb] at hel
      obtain ⟨x, rfl, -⟩ := RKP.given_elem (Φ := i.frame l) hD hmm harg hrq hty hel
      cases hf
      simp at h1

/-- **The prefix form of `RKP.pathRead_good`** for the reads. -/
theorem pathRead_pre (H : TS.Hyp w A L) {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead w.ctx M q o rs) {dd : Nat} (hs : w.ctx.evidence.site q = some dd)
    {kk : Nat} {σ : Place} (hk : rs[kk]? = some σ) (hM : RKMemo w A M (rs.take kk)) :
    GoodP w A σ ∧ LeafW w σ := by
  cases h with
  | inst hi hm => exact instanceAt_pre H hi hm dd hs hk hM
  | @missing p i rest l j D m rs hi hmp hD hmm hg hb hreq hq hM' =>
    obtain ⟨d0, d', D', m', hs0, hD', hm', -, hty⟩ := RKP.site_row hq hs
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · exact instanceAt_pre H hi hmp d0 hs0 h1 (RKP.memo_sub hM h2)
    · have hσ := single_get h1
      subst hσ
      have hMi : RKMemo w A M rs := RKP.memo_sub hM h2
      obtain ⟨hgi, hdi, -, -⟩ := RKP.instanceAt_good H hi hMi hmp d0 hs0
      rw [← hdi, hD] at hD'
      cases hD'
      rw [hmm] at hm'
      cases hm'
      have hiT := (TS.GivenP.instanceAt_ok H hi (RKP.memo_ok H hMi)).1
      exact ⟨(member_good H hgi hiT hD hmm).1,
        Or.inr ⟨l, none, D, m, d', hg, hb, hD, hmm, hty, Or.inr rfl⟩⟩

/-- **The prefix form of `RKP.pathsReadW_good`** for the reads. -/
theorem pathsReadW_pre (H : TS.Hyp w A L) {M : Memo} {wo : Outcome} {ks : List Key}
    {os : List Outcome} {rj : List Place} (h : PathsReadW w.ctx M wo ks os rj) :
    (∀ q ∈ ks, ∃ dd, w.ctx.evidence.site q = some dd) → ∀ {kk : Nat} {σ : Place},
      rj[kk]? = some σ → RKMemo w A M (rj.take kk) → GoodP w A σ ∧ LeafW w σ := by
  induction h with
  | nil => intro _ kk σ hk; simp at hk
  | @read q rest o os r rr hok hp hr ih =>
    intro hks kk σ hk hM
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · obtain ⟨dd, hs⟩ := hks q List.mem_cons_self
      exact pathRead_pre H hp hs h1 (RKP.memo_sub hM h2)
    · exact ih (fun q' hq' => hks q' (List.mem_cons_of_mem _ hq')) h1 (RKP.memo_sub hM h3)
  | wrong hwr hr ih =>
    intro hks kk σ hk hM
    exact ih (fun q' hq' => hks q' (List.mem_cons_of_mem _ hq')) hk hM

mutual

/-- **The prefix form of `RKP.readsSup_good`**: a read of a supplied value after reads below their
places is good, and a leaf or the size of a unit of a lower rank than the member. -/
theorem readsSup_pre (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rr o) :
    ∀ {kk : Nat} {σ : Place}, rr[kk]? = some σ → RKMemo w A M (rr.take kk) →
      RKP.SupRead w A i.definition l σ :=
  match h with
  | .wrong _ => fun hk => by simp at hk
  | .bool => fun hk => by simp at hk
  | .num _ => fun hk => by simp at hk
  | .text _ => fun hk => by simp at hk
  | .amount (fs := fs) (rj := rj) hs hj _ _ => fun hk hM => by
    have hu : ∀ f ∈ fs, ∃ dd e, w.ctx.evidence.site f.1 = some dd ∧
        (w.ctx.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
        w.ctx.evidence.unit dd f.2.1 f.2.2.1 < w.ctx.evidence.member i.definition l := by
      cases hs with
      | amount _ _ hu _ => exact hu
    have hks : ∀ q ∈ fs.map (·.1), ∃ dd, w.ctx.evidence.site q = some dd := fun q hq => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      obtain ⟨dd, -, hs', -⟩ := hu f hf
      exact ⟨dd, hs'⟩
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · obtain ⟨hg, hl⟩ := pathsReadW_pre H hj hks h1 (RKP.memo_sub hM h2)
      exact ⟨hg, Or.inl hl⟩
    · obtain ⟨-, hp2⟩ := RKP.pathsReadW_good H hj (RKP.memo_sub hM h2) hks
        (fun v hv => by simp [Ctx.raise] at hv)
      obtain ⟨k, nm, j, hnm, hos, rfl⟩ := QuerySimGiven.sizePlaces_mem (List.mem_of_getElem? h1)
      rw [List.getElem?_map] at hnm
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hnm
      obtain ⟨q, dd, hq, hsq, hgj, hjT, hjd⟩ := hp2 k j hos
      rw [List.getElem?_map, hf] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      obtain ⟨dd', e, hs', he, hlt⟩ := hu f (List.mem_of_getElem? hf)
      rw [hsq] at hs'
      cases hs'
      obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
      rw [← hjd] at hD
      have hag := H.setup.agrees
      rw [hag.1, hag.2.1] at hlt
      refine ⟨(RKP.size_good hgj hjT hD hsz).1, Or.inr ⟨j, f.2.1, f.2.2.1, rfl, ?_⟩⟩
      rw [hjd]
      exact hlt
  | .ratio _ _ => fun hk => by simp at hk
  | .range _ ha hb _ => fun hk hM => by
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · exact readsSup_pre H ha h1 (RKP.memo_sub hM h2)
    · exact readsSup_pre H hb h1 (RKP.memo_sub hM h3)
  | .list _ hi _ => fun hk hM => readsItems_pre H hi hk hM
  | .rowsInst _ => fun hk => by simp at hk
  | .rowsRow => fun hk => by simp at hk
termination_by structural h

theorem readsItems_pre (H : TS.Hyp w A L) {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm e xs rs os) :
    ∀ {kk : Nat} {σ : Place}, rs[kk]? = some σ → RKMemo w A M (rs.take kk) →
      RKP.SupRead w A i.definition l σ :=
  match h with
  | .nil => fun hk => by simp at hk
  | .cons hx hrd => fun hk hM => by
    rcases split_append hk with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · exact readsSup_pre H hx h1 (RKP.memo_sub hM h2)
    · exact readsItems_pre H hrd h1 (RKP.memo_sub hM h3)
termination_by structural h

end

/-! ## The read of a step after a prefix -/

/-- **The prefix form of `RankedWorld.step`**: the read `rs[k]` of a step at a good place is good and
below it in `μ`, when the reads before it have outcomes of the world. -/
theorem step_rank_prefix (H : TS.Hyp w A L) {M : Memo} {π σ : Place} {rs : List Place}
    {o : Outcome} {k : Nat} (hg : GoodP w A π) (hs : Step w.ctx M π rs o)
    (hk : rs[k]? = some σ)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o') :
    GoodP w A σ ∧ μ w A σ < μ w A π := by
  have hP := pre_of_index hpre
  have hM := rkMemo_of H hP
  obtain ⟨Φ, e⟩ := π
  by_cases hgv : e.IsGiven
  · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
      cases e <;> simp_all [Expr.IsGiven]
    cases hs with
    | givenBound hb hf =>
      obtain ⟨e, Ψ, rfl, hgA, hrk⟩ := RKP.goodI_arg (RKP.goodF_inst hg.inv.2) hb
      have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
        rw [(RKP.leaf_given hL).1] at hb
        cases hb
      have hlt := RKP.good_lt_given H hg hnl hgA hrk
      cases hf with
      | pending _ =>
        rw [single_get hk]
        exact ⟨hgA, hlt⟩
    | givenSupplied hb hD hm hreq hRS =>
      have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
        obtain ⟨-, D', m', dd, hD', hm', hty, -⟩ := RKP.leaf_given hL
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rw [RKP.readsSup_rowlist_nil hRS hty] at hk
        simp at hk
      obtain ⟨hgr, hkr⟩ := readsSup_pre H hRS hk hM
      refine ⟨hgr, ?_⟩
      rcases hkr with hL | ⟨j, m', u, rfl, hlt⟩
      · exact mu_lt_leaf hL hnl
      · obtain ⟨r', l', ht⟩ := hgr.inv.1
        refine RKP.lt_given H hg hnl ht ?_
        rw [RKP.tiedW_sizeOf ht]
        exact hlt
    | @givenFallback _ _ e' _ hb hreq hM' =>
      have hnl : ¬ LeafW w ⟨Φ, .given l (some e')⟩ := fun hL => by
        obtain ⟨-, -, -, -, -, -, -, hrq⟩ := RKP.leaf_given hL
        rcases hrq with ⟨n, hn⟩ | h0
        · have h1 : w.ctx.req (Φ.keyOf l) = none := hreq
          rw [hn] at h1
          cases h1
        · cases h0
      rw [single_get hk]
      exact RKP.fallback_lt H hg hnl
    | givenPresent => simp at hk
  · by_cases hap : ∃ f n args, e = .apply f n args
    · obtain ⟨f, n, args, rfl⟩ := hap
      cases hs
      simp at hk
    · have hap' : ∀ f n args, e ≠ .apply f n args := fun f n args h => hap ⟨f, n, args, h⟩
      by_cases hsz : ∃ m u, e = .sizeOf m u
      · obtain ⟨m, u, rfl⟩ := hsz
        have hR := H.setup.planned.haccepted.hranked
        cases hs with
        | @sizeOf Φ' m' u' D e oe o' hΦ hD he hMm ho =>
          rw [single_get hk]
          obtain ⟨⟨r0, l0, ht0⟩, hF⟩ := hg.inv
          rcases Φ with ⟨i, bs, ow⟩
          have h1 : bs = [] := congrArg Frame.bound hΦ
          have h2 : ow = none := congrArg Frame.owner hΦ
          subst h1 h2
          obtain ⟨d0, Γ0, ns0, ops0, a0, hd0, hocc0, hFT0, hm0⟩ := ht0
          have hi := (TS.frameW_inv hFT0).2.1
          have hne := Setup.size_not_sizeOf H.setup hD he
          obtain ⟨t, ht, r, hr, rfl, rfl, rfl⟩ := Definition.size_mem he
          have hrow : TiedW w A ⟨.mk i [] none, r.size⟩ (A.size i.definition t.measure r.name).rank
              (A.size i.definition t.measure r.name).layer :=
            tiedW_of (π := ⟨.mk i [] none, r.size⟩) hne rfl (OccR.size hD ht hr) (TS.frameW_size hi)
          refine ⟨GoodP.mk (π := ⟨.mk i [] none, r.size⟩) ⟨_, _, hrow⟩ hF, ?_⟩
          refine mu_lt ⟨r0, l0, d0, Γ0, ns0, ops0, a0, hd0, hocc0, hFT0, hm0⟩
            (not_leaf (π := ⟨.mk i [] none, .sizeOf t.measure r.name⟩)
              (fun _ _ _ h => Expr.noConfusion h) (by simp [Expr.IsGiven]))
            (fun r' l' h' => ?_)
          obtain ⟨-, -, -, -, -, -, -, -, h1, -⟩ := h'
          refine ⟨_, _, hrow, Or.inl ?_⟩
          rw [h1]
          exact (hR _ D hD).2 t ht r hr
      · have hsz' : ∀ m u, e ≠ .sizeOf m u := fun m u h => hsz ⟨m, u, h⟩
        by_cases hun : ∃ fs, e = .unit fs
        · obtain ⟨fs, rfl⟩ := hun
          have hpart : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)),
              GoodP w A x ∧ μ w A x < μ w A ⟨Φ, .unit fs⟩ := by
            intro x hx
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
            exact RKB.part H (p := f.1) (by simp only [Expr.parts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
              rfl (by simp [Expr.IsGiven]) (by simp) (by simp) hg
          cases hs with
          | unit hgs hss ho =>
            rcases split_append hk with ⟨h1, -⟩ | ⟨k', h1, h2, -⟩
            · exact hpart _ (List.mem_of_getElem? h1)
            · exact RKB.unit_size H hg hgs hpart (fun x hx o' hx' => hM x (h2 x hx) o' hx')
                (List.mem_of_getElem? h1)
        · have hun' : ∀ fs, e ≠ .unit fs := fun fs h => hun ⟨fs, h⟩
          exact readVia_rank H hg hP hgv hap' hsz' hun' (step_readVia hs hk)

/-- **A read after outcomes of the world at a good place is good and below it.** -/
theorem readsAfter_rank (H : TS.Hyp w A L) {π σ : Place} (hg : GoodP w A π)
    (hr : OutcomeReach.ReadsAfter w π σ) : GoodP w A σ ∧ μ w A σ < μ w A π := by
  obtain ⟨-, -, M, rs, o, k, hs, hk, hpre⟩ := hr
  exact step_rank_prefix H hg hs hk hpre

/-- The world of a reached place satisfies `TS.Hyp`. -/
theorem reached_hyp {π : Place} (h : OutcomeReach.Reached w A π) : ∃ L, TS.Hyp w A L := by
  obtain ⟨c, L, es, e, hS, hw, -⟩ := h
  rcases hw with rfl | rfl
  · exact ⟨L, TS.hyp_widening hS _⟩
  · exact ⟨L, TS.hyp_accepting hS _⟩

/-- **A read after outcomes of the world at a reached place that is good is good and below it**:
the form `ReadsGood` (OE run 8) and `ReadsBelow` (OE run 6) rest on. -/
theorem readsAfter_rank_reached {π σ : Place} (h : OutcomeReach.Reached w A π) (hg : GoodP w A π)
    (hr : OutcomeReach.ReadsAfter w π σ) : GoodP w A σ ∧ μ w A σ < μ w A π :=
  let ⟨_, H⟩ := reached_hyp h
  readsAfter_rank H hg hr

/-- **`ReadsBelow` from the goodness of the reached places.** -/
theorem readsBelow_of_good (hG : ∀ π, OutcomeReach.Reached w A π → GoodP w A π) :
    OutcomeReach.ReadsBelow w A := fun π _ hπ hr =>
  (readsAfter_rank_reached hπ (hG π hπ) hr).2

end RankPrefix

end Lemma.Ir
