module
public import Proofs.QuerySimGiven3
public import Proofs.Defined
public import Proofs.QueryDepthRel
public import Proofs.QuerySimStepBasic

/-! The rule of a `given`, followed from a source world into a target world (P5 of the simulation,
RFC-violations §7).

- An argument is followed by the related argument of the related instance.
- A key that the source does not supply the target does not supply either: it is the same key, on
  which the two worlds agree, or it holds the position `0`. So a fallback and `present` are
  followed by themselves.
- A key that the source supplies, the target supplies alike, or may yet supply:
  - when it may yet supply it, the `given` may have any violation and any rigid value, and the row
    at the position `0` for rows;
  - when it supplies the same value, a path of the value is pending in the target, and then the same
    holds, or every path is read alike (`ReadsSup.mirror`).

The places that a supplied value reads relate to places that reading a unit it names may read in the
target (`ReadsSup.reads_sim`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimGiven

/-- An outcome of a place read by a target place along which its value flows, whose outcomes the
target place passes on, is covered there, and the target place may read it. -/
theorem cov_pass {w : World} {π ρ : Place} {o : Outcome}
    (hstep : ∀ o', MayOut w ρ o' → MayOut w π o') (hread : ∀ o', MayOut w ρ o' → MayRead' w π ρ)
    (hf : Place.Flows π ρ) (h : Covered w ρ o) : Covered w π o ∧ MayRead' w π ρ := by
  rcases h with ⟨o', ho', hr⟩ | ⟨hp, v, ts, rfl, hv, hel⟩ | ⟨hp, v, v', rfl, hm, hh⟩
  · exact ⟨Or.inl ⟨o', hstep o' ho', hr⟩, hread o' ho'⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_present_list ⟨_, hstep _ hvio, hpres⟩ hv
      (fun t ht => ElemCov.pass hrd hf (hel t ht)), hrd⟩
  · obtain ⟨S, hS, hvio, hpres⟩ := MayBePresent.violation hp
    have hrd := hread _ hvio
    exact ⟨Covered.of_hole ⟨_, hstep _ hvio, hpres⟩ (hstep _ hm) (hh.pass hrd hf), hrd⟩

theorem single_reads {w : World} {ρ : Place} {o' : Outcome} (ho' : MayOut w ρ o') :
    ∀ r ∈ [ρ], ∀ o'', (fun _ => some o' : Memo) r = some o'' → MayOut w r o'' := by
  intro r hr o'' hm
  simp only [List.mem_singleton] at hr
  simp only [Option.some.injEq] at hm
  subst hr hm
  exact ho'

/-- A `given` whose value may still change covers every violation, every rigid value, and every
list of rigid values. -/
theorem cov_unsettled {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {o : Outcome} (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hU : w.Unsettled Φ l m.ty)
    (ho : (∀ v, o = .val v → Scalar v) ∨
      ∃ ts, o = .val (.list ts) ∧ ∀ t ∈ ts, ∃ x, t = .ready x ∧ Scalar x) :
    Covered w ⟨Φ, .given l fb⟩ o := by
  rcases ho with hs | ⟨ts, rfl, hts⟩
  · exact Covered.of_mayOut (.opened hb hD hm hU hs)
  · have hp : MayBePresent w ⟨Φ, .given l fb⟩ :=
      ⟨w.ctx.raise Φ .present, .opened hb hD hm hU (fun v hv => absurd hv raise_ne_val),
        Outcome.raise_present_hasPresent _ _⟩
    refine Covered.of_present_list hp (v := .list ts) rfl fun t ht => ?_
    obtain ⟨x, rfl, hx⟩ := hts t ht
    exact .scalar hx

/-- A value of the wrong shape is the violation `shape` and reads nothing. -/
theorem ReadsSup.eq_wrong {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rr o) (hn : ¬ Shape c i.definition l T rv) :
    rr = [] ∧ o = c.raise Φ (.shape Tm) := by
  cases h with
  | wrong => exact ⟨rfl, rfl⟩
  | bool => exact absurd Shape.boolean hn
  | num hf => exact absurd (Shape.number hf) hn
  | text hs => exact absurd hs hn
  | amount hs => exact absurd hs hn
  | ratio hs => exact absurd hs hn
  | range hs => exact absurd hs hn
  | list hs => exact absurd hs hn
  | rowsInst hS =>
    subst hS
    exact absurd Shape.rowsInst hn
  | rowsRow => exact absurd Shape.rowsRow hn

end QuerySimGiven

open QuerySimGiven

theorem Covered.exists_mayOut {w : World} {π : Place} {o : Outcome} (h : Covered w π o) :
    ∃ o', MayOut w π o' := by
  rcases h with ⟨o', ho', -⟩ | ⟨⟨o', ho', -⟩, -⟩ | ⟨-, -, v', -, hm, -⟩
  · exact ⟨o', ho'⟩
  · exact ⟨o', ho'⟩
  · exact ⟨_, hm⟩

/-- The rule of a `given` of the source, followed into the target: the outcome is covered; every
place it reads relates to a place that the target may read when the target may yet supply only keys
of members with no fallback; and every place it reads along which its value flows (its fallback or
its argument) does so when the target request supplies nothing. -/
theorem step_sim_given_parts {w₁ w₂ : World} {M : Memo} {π₁ π₂ : Place} {rs : List Place}
    {o : Outcome} (hW : SimWorlds w₁ w₂) (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hg : π₁.expr.simGroup = .given) (hag : LocalAgree w₁ w₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) (hd : o.DepthLE w₁.depthLimit) :
    Covered w₂ π₂ o ∧
      ((∀ k, w₂.Open k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) →
        ∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ π₂ r') ∧
      ((∀ k, w₂.ctx.req k = none) →
        ∀ r ∈ rs, Place.Flows π₁ r → ∃ r', PRel w₂ r r' ∧ MayRead' w₂ π₂ r') := by
  obtain ⟨Φ₁, e₁⟩ := π₁
  obtain ⟨Φ₂, e₂⟩ := π₂
  obtain ⟨he₂, hΦ⟩ := hπ
  simp only at he₂ hΦ
  subst he₂
  cases e₁ <;> simp [Expr.simGroup] at hg
  rename_i l fb
  have hnel : ¬ (⟨Φ₂, .given l fb⟩ : Place).IsElement := by rintro ⟨k, hk, -⟩; cases hk
  have hcg : ∀ l' b, (Expr.given l fb).bodyOp? = some (l', b) →
      ¬ w₂.Changes ⟨Φ₂, l'⟩ := by
    intro l' b hb; simp [Expr.bodyOp?] at hb
  have hI := FRel.instance hΦ
  have hid : Φ₂.instance.definition = Φ₁.instance.definition := IRel.definition hI
  -- A rule that reads all its places along its flow: the read part needs no premise.
  have hall : ∀ (P : Prop), (∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Φ₂, .given l fb⟩ r') →
      (P → ∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Φ₂, .given l fb⟩ r') :=
    fun _ h _ => h
  cases h with
  | givenBound hb hf =>
    obtain ⟨t', hb', ht⟩ := IRel.argument_some hI hb
    cases hf with
    | @ready v =>
      obtain ⟨v', rfl, hvv⟩ : ∃ v', t' = .ready v' ∧ VRel w₂ v v' := by
        cases ht with
        | same => exact ⟨_, rfl, .same⟩
        | ready h => exact ⟨_, rfl, h⟩
      refine ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
        (AStep.step (Step.givenBound hb' Forces.ready) hnel hcg
          (SimWorlds.depth_out hW (.val hvv) hd)) (by simp), .val hvv⟩,
        fun _ r hr => by simp at hr, fun _ r hr => by simp at hr⟩
    | @pending e Φ o hM =>
      obtain ⟨Φ', rfl, hΦ'⟩ : ∃ Φ', t' = .pending e Φ' ∧ FRel w₂ Φ Φ' := by
        cases ht with
        | same => exact ⟨_, rfl, .same⟩
        | pending h => exact ⟨_, rfl, h⟩
      have hc := (ih ⟨Φ, e⟩ (by simp) o hM).2 ⟨Φ', e⟩ ⟨rfl, hΦ'⟩
      have hA : ∀ o', o'.DepthLE w₂.depthLimit →
          AStep w₂ (fun _ => some o') ⟨Φ₂, .given l fb⟩ [⟨Φ', e⟩] o' :=
        fun o' hd' => AStep.step (Step.givenBound hb' (Forces.pending rfl)) hnel hcg hd'
      obtain ⟨hcov, hrd⟩ := cov_pass
        (fun o' ho' => MayOut.step (hA o' (MayOut.depth ho')) (single_reads ho'))
        (fun o' ho' => MayRead'.step (hA o' (MayOut.depth ho')) (single_reads ho') (by simp))
        ⟨e, Φ', hb', rfl⟩ hc
      have hrds : ∀ r ∈ [(⟨Φ, e⟩ : Place)], ∃ r', PRel w₂ r r' ∧
          MayRead' w₂ ⟨Φ₂, .given l fb⟩ r' := by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨⟨Φ', e⟩, ⟨rfl, hΦ'⟩, hrd⟩
      exact ⟨hcov, hall _ hrds, fun _ r hr _ => hrds r hr⟩
  | @givenSupplied _ _ _ D m rv _ _ hb hD hm hr hrs =>
    have hb₂ : Φ₂.instance.argument l = none := (IRel.argument_none hI l).mp hb
    have hD₂ : w₂.ctx.prog.definitions[Φ₂.instance.definition]? = some D := by
      rw [hid, ← hW.prog]; exact hD
    have hr' : w₁.ctx.req (Φ₁.keyOf l) = some rv := hr
    have h0 : Segment.position 0 ∉ Φ₁.keyOf l := no_zero_of_req hW.intake₁ (by rw [hr']; simp)
    have hshape : ∀ r ∈ rs, Shape w₂.ctx Φ₂.instance.definition l m.ty rv := by
      intro r hr
      by_contra hn
      have hn₁ : ¬ Shape w₁.ctx Φ₁.instance.definition l m.ty rv := fun hs =>
        hn (by rw [hid]; exact Shape.congr hW.prog hW.ann hs)
      rw [(ReadsSup.eq_wrong hrs hn₁).1] at hr
      cases hr
    have hA : ∀ f, rv.Names f → RowAgree w₁ w₂ f.1 := fun f hf q' l' j rest e =>
      hag _ (consults_row (fb := fb) hb h0 hr' (rowKey_of_names hf e))
    have hreads := fun hnf => ReadsSup.reads_sim hW hnf hrs ih hA
    -- A place read along the flow of a `given` the source supplies is its fallback; a target that
    -- supplies nothing reads it.
    have hflow : (∀ k, w₂.ctx.req k = none) →
        ∀ r ∈ rs, Place.Flows ⟨Φ₁, .given l fb⟩ r →
          ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Φ₂, .given l fb⟩ r' := by
      intro _ r _ hfl
      obtain ⟨e, Ψ, ha, -⟩ := hfl
      rw [hb] at ha
      cases ha
    have hcls : (∀ v, o = .val v → Scalar v) ∨
        (∃ ts, o = .val (.list ts) ∧ ∀ t ∈ ts, ∃ x, t = .ready x ∧ Scalar x) ∨
        ∃ n dd, rv = .rows n ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
          o = .val (.list (rowsOf dd Φ₁.instance.path l n)) := by
      cases o with
      | violation S hS => exact Or.inl fun v hv => by cases hv
      | val v =>
        rcases ReadsSup.out_cases hrs rfl with hs | ⟨ts, rfl, hts⟩ | ⟨n, dd, hrv, hT, rfl⟩
        · exact Or.inl fun v' hv => by cases hv; exact hs
        · exact Or.inr (Or.inl ⟨ts, rfl, hts⟩)
        · exact Or.inr (Or.inr ⟨n, dd, hrv, hT, rfl⟩)
    rcases (hag _ (consults_key (fb := fb) hb h0)).2 with heq | ⟨hn₂, ho₂⟩
    · -- The target supplies the same value.
      have hr₂ : w₂.ctx.req (Φ₁.keyOf l) = some rv := by rw [← heq, hr']
      have hK2 : Φ₂.keyOf l = Φ₁.keyOf l :=
        Key.Gen.eq_of_req (rest := []) hW.intake₂ (FRel.keyOf hΦ l) (by simp [hr₂])
      have hr₂' : w₂.ctx.req (Φ₂.instance.path ++ [.label l]) = some rv := by
        show w₂.ctx.req (Φ₂.keyOf l) = _
        rw [hK2]; exact hr₂
      have hpath : Φ₂.instance.path = Φ₁.instance.path :=
        List.append_cancel_right (show Φ₂.keyOf l = Φ₁.keyOf l from hK2)
      have hrd : (∀ k, w₂.Open k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) →
          ∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Φ₂, .given l fb⟩ r' := by
        intro hnf r hrm
        obtain ⟨f, hf, rs', r', hu, hr'm, hpr⟩ := hreads hnf r hrm
        exact ⟨r', hpr, MayRead'.supplied hb₂ hD₂ hm hr₂' (hshape r hrm) hf hu hr'm⟩
      refine ⟨?_, hrd, hflow⟩
      by_cases hU : w₂.Unsettled Φ₂ l m.ty
      · rcases hcls with hs | hls | ⟨n, dd, hrv, -, -⟩
        · exact cov_unsettled hb₂ hD₂ hm hU (Or.inl hs)
        · exact cov_unsettled hb₂ hD₂ hm hU (Or.inr hls)
        · exfalso
          subst hrv
          rcases hU with ⟨k, hk, hok⟩ | ⟨rv', f, hrv', -, hf, -⟩
          · rw [hK2] at hk
            rw [Key.eq_of_matches h0 hk] at hok
            rw [(hW.open₂ _ hok).1] at hr₂
            cases hr₂
          · rw [hK2, hr₂] at hrv'
            cases hrv'
            cases hf
      · by_cases hsh : Shape w₁.ctx Φ₁.instance.definition l m.ty rv
        · have hsh₂ : Shape w₂.ctx Φ₂.instance.definition l m.ty rv := by
            rw [hid]; exact Shape.congr hW.prog hW.ann hsh
          have hst : ∀ f, rv.Names f → Same w₁ w₂ f.1 := by
            intro f hf
            have hnp : ¬ w₂.ctx.PathPending f.1 := fun hp =>
              hU (Or.inr ⟨rv, f, by rw [hK2]; exact hr₂, hsh₂, hf, hp⟩)
            obtain ⟨hiff, hnp₁⟩ := made_iff hW ⟨_, _, hr₂⟩ (hA f hf) hnp
            exact ⟨fun hm₁ => ⟨hiff.mp hm₁, (made_back (hA f hf) (hiff.mp hm₁)).2⟩, hiff.mpr,
              hnp₁, hnp⟩
          obtain ⟨o', hrs', hoo⟩ := ReadsSup.mirror (Φ₂ := Φ₂) hW hrs ih hid hpath hst
          exact Or.inl ⟨o', MayOut.step (AStep.step (Step.givenSupplied hb₂ hD₂ hm hr₂' hrs') hnel
            hcg (SimWorlds.depth_out hW hoo hd))
            (fun r _ o'' hm' => (tgtMemo_spec hm').1), hoo⟩
        · obtain ⟨-, rfl⟩ := ReadsSup.eq_wrong hrs hsh
          have hsh₂ : ¬ Shape w₂.ctx Φ₂.instance.definition l m.ty rv := fun hs => hsh (by
            rw [hid] at hs; exact Shape.congr hW.prog.symm hW.ann.symm hs)
          exact Or.inl ⟨_, MayOut.step (M := fun _ => none)
            (AStep.step (Step.givenSupplied hb₂ hD₂ hm hr₂' (.wrong hsh₂)) hnel hcg
              (QueryDepthW.raise_depth _ _ _)) (by simp),
            raise_orel _ _ _ _ id⟩
    · -- The target may yet supply the key.
      have hS₂ : w₂.Supplies Φ₂ l :=
        ⟨_, (FRel.keyOf hΦ l).matches (Key.matches_self h0), ho₂⟩
      have hU : w₂.Unsettled Φ₂ l m.ty := Or.inl hS₂
      have hrd : (∀ k, w₂.Open k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) →
          ∀ r ∈ rs, ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Φ₂, .given l fb⟩ r' := by
        intro hnf r hrm
        obtain ⟨f, hf, rs', r', hu, hr'm, hpr⟩ := hreads hnf r hrm
        exact ⟨r', hpr, MayRead'.step (M := fun _ => none)
          (AStep.openReads hb₂ hD₂ hm hS₂ (hshape r hrm) hf hu) (by simp) hr'm⟩
      refine ⟨?_, hrd, hflow⟩
      rcases hcls with hs | hls | ⟨n, dd, hrv, hT, rfl⟩
      · exact cov_unsettled hb₂ hD₂ hm hU (Or.inl hs)
      · exact cov_unsettled hb₂ hD₂ hm hU (Or.inr hls)
      · have hn₂' : w₂.ctx.req (Φ₂.instance.path ++ [.label l]) = none := by
          show w₂.ctx.req (Φ₂.keyOf l) = none
          rcases gen_eq_or_zero (FRel.keyOf hΦ l) with he' | hz
          · rw [he']; exact hn₂
          · exact req_none_of_zero hW.intake₂ hz
        have hp : MayBePresent w₂ ⟨Φ₂, .given l fb⟩ :=
          ⟨w₂.ctx.raise Φ₂ .present, .opened hb₂ hD₂ hm hU (fun v hv => absurd hv raise_ne_val),
            Outcome.raise_present_hasPresent _ _⟩
        refine Covered.of_present_list hp rfl fun t ht => ?_
        simp only [rowsOf, List.mem_map, List.mem_range] at ht
        obtain ⟨j, hjn, rfl⟩ := ht
        have hg := Key.Gen.row (j := j + 1) (l := l) (IRel.path hI) (by omega) hn₂'
        -- The source request makes the row `j + 1`, so its path passes through at most the
        -- target's limit of rows, and so does the path of the row at the position `0`.
        have hN : Key.rows (Φ₂.keyOf l ++ [.position 0]) ≤ w₂.rowLimit := by
          have h1 := hW.intakeR.rows_le (q := Φ₁.instance.path) (l := l) (j := j + 1)
            (by subst hrv; exact hr') (by omega) (by omega)
          rw [hg.rows] at h1
          simpa [Frame.keyOf] using h1
        have hL : MayOut w₂ ⟨Φ₂, .given l fb⟩
            (.val (.list [.ready (.inst (.mk dd (Φ₂.keyOf l ++ [.position 0]) []))])) :=
          MayOut.step (M := fun _ => none) (AStep.supplied hb₂ hD₂ hm hU (Supplied.rows hT hN))
            (by simp)
        refine .ready (.list hL rfl List.mem_cons_self) .ready (.val (.inst (.mk ?_ rfl
          (fun k a a' h1 => by simp at h1) (fun k a a' h1 => by simp at h1))))
        simpa [Frame.keyOf] using hg
  | @givenFallback _ _ e o hb hr hM =>
    have hb₂ : Φ₂.instance.argument l = none := (IRel.argument_none hI l).mp hb
    have hr₂ : w₂.ctx.req (Φ₂.instance.path ++ [.label l]) = none :=
      req_target_none hW hag hb hΦ hr
    have hc := (ih ⟨Φ₁, e⟩ (by simp) o hM).2 ⟨Φ₂, e⟩ ⟨rfl, hΦ⟩
    have hA : ∀ o', o'.DepthLE w₂.depthLimit →
        AStep w₂ (fun _ => some o') ⟨Φ₂, .given l (some e)⟩ [⟨Φ₂, e⟩] o' :=
      fun o' hd' => AStep.step (Step.givenFallback hb₂ hr₂ rfl) hnel hcg hd'
    obtain ⟨o₂, ho₂⟩ := hc.exists_mayOut
    obtain ⟨hcov, hrd⟩ := QuerySimStepBasic.cov_lift
      (fun o' ho' => MayOut.step (hA o' (MayOut.depth ho')) (single_reads ho'))
      (fun o' ho' => MayRead'.step (hA o' (MayOut.depth ho')) (single_reads ho') (by simp))
      (fun _ _ ht => ElemFrom.fallback hb₂ hr₂ ho₂ ht) hc
    have hrds : ∀ r ∈ [(⟨Φ₁, e⟩ : Place)], ∃ r', PRel w₂ r r' ∧
        MayRead' w₂ ⟨Φ₂, .given l (some e)⟩ r' := by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨⟨Φ₂, e⟩, ⟨rfl, hΦ⟩, hrd⟩
    exact ⟨hcov, hall _ hrds, fun _ r hr _ => hrds r hr⟩
  | givenPresent hb hr =>
    have hb₂ : Φ₂.instance.argument l = none := (IRel.argument_none hI l).mp hb
    have hr₂ : w₂.ctx.req (Φ₂.instance.path ++ [.label l]) = none :=
      req_target_none hW hag hb hΦ hr
    exact ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
      (AStep.step (Step.givenPresent hb₂ hr₂) hnel hcg (QueryDepthW.raise_depth _ _ _))
        (by simp), raise_orel _ _ _ _ id⟩,
      fun _ r hr => by simp at hr, fun _ r hr => by simp at hr⟩

/-- The rule of a `given` of the source is covered at a related target place whose world may yet
supply only keys of members with no fallback. -/
theorem step_sim_given {w₁ w₂ : World} {M : Memo} {π₁ π₂ : Place} {rs : List Place}
    {o : Outcome} (hW : SimWorlds w₁ w₂)
    (hnf : ∀ k, w₂.Open k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k)
    (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hg : π₁.expr.simGroup = .given) (hag : LocalAgree w₁ w₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) (hd : o.DepthLE w₁.depthLimit) :
    StepCov w₂ π₂ rs o :=
  let h' := step_sim_given_parts hW h he hg hag ih hπ hd
  ⟨h'.1, h'.2.1 hnf⟩

end Lemma.Ir
