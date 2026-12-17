module
public import Proofs.SizeOut
public import Proofs.QuerySimGiven2

/-! A supplied value read in the target as in the source. When the target request supplies the same value and none of its paths is pending in the
target, every path is made, or not, in both requests alike, the instances at the made paths are the
same, and reading the value in the target reads the same places, with a memo of the target that
keeps every instance and list of the source (`tgtMemo`), and gives a related outcome. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimGiven

/-! ## Related outcomes of operators -/

theorem orel_of_noValue {w : World} {o o' : Outcome} (hn : o.NoValue) (hn' : o'.NoValue)
    (hp : o.HasPresent → o'.HasPresent) : ORel w o o' := by
  cases o with
  | val v => exact absurd rfl (hn v)
  | violation S hS =>
    cases o' with
    | val v => exact absurd rfl (hn' v)
    | violation S' hS' => exact .violation hp

theorem combined_noValue {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.NoValue := by
  unfold Outcome.combined violationOf at h
  split at h
  · cases h
  · cases h
    intro v hv
    cases hv

theorem orel_isVal {w : World} {o o' : Outcome} (h : ORel w o o') : o.IsVal = o'.IsVal := by
  cases h <;> rfl

theorem forall₂_all_isVal {w : World} {os os' : List Outcome}
    (h : List.Forall₂ (ORel w) os os') : os.all Outcome.IsVal = os'.all Outcome.IsVal := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.all_cons, orel_isVal hr, ih]

theorem forall₂_mapM_value {w : World} {os os' : List Outcome}
    (h : List.Forall₂ (ORel w) os os') {vs : List Value}
    (hv : os.mapM Outcome.value? = some vs) :
    ∃ vs', os'.mapM Outcome.value? = some vs' ∧ List.Forall₂ (VRel w) vs vs' := by
  induction h generalizing vs with
  | nil =>
    simp at hv
    subst hv
    exact ⟨[], rfl, .nil⟩
  | cons hr _ ih =>
    cases hr with
    | val hvv =>
      simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨ws, hws, rfl⟩ := hv
      obtain ⟨ws', hws', hr'⟩ := ih hws
      refine ⟨_, ?_, .cons hvv hr'⟩
      simp [List.mapM_cons, Outcome.value?, hws']
    | violation _ => simp [List.mapM_cons, Outcome.value?] at hv

theorem forall₂_hasPresent {w : World} {os os' : List Outcome}
    (h : List.Forall₂ (ORel w) os os') {s : Source} (hs : s ∈ os.flatMap Outcome.sources)
    (hp : s.requirement = .present) :
    ∃ s' ∈ os'.flatMap Outcome.sources, s'.requirement = .present := by
  induction h with
  | nil => simp at hs
  | @cons o o' os os' hr _ ih =>
    rw [List.flatMap_cons, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨s', hs', hp'⟩ := hr.hasPresent ⟨s, hs, hp⟩
      exact ⟨s', by rw [List.flatMap_cons]; exact List.mem_append_left _ hs', hp'⟩
    · obtain ⟨s', hs', hp'⟩ := ih hs
      exact ⟨s', by rw [List.flatMap_cons]; exact List.mem_append_right _ hs', hp'⟩

/-- A strict operator of related operands, whose operation on related values gives related
outcomes, gives a related outcome. -/
theorem strict_rel {w : World} {os os' : List Outcome} (hr : List.Forall₂ (ORel w) os os')
    {f g : List Value → Option Outcome} {o : Outcome} (ho : strict os f = some o)
    (hfg : ∀ vs vs', List.Forall₂ (VRel w) vs vs' → f vs = some o →
      ∃ o', g vs' = some o' ∧ ORel w o o') :
    ∃ o', strict os' g = some o' ∧ ORel w o o' := by
  have hall := forall₂_all_isVal hr
  unfold strict at ho ⊢
  by_cases ha : os.all Outcome.IsVal = true
  · rw [ite_eq_left ha] at ho
    rw [ite_eq_left (by rw [← hall]; exact ha)]
    obtain ⟨vs, hvs, hf⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨vs', hvs', hrel⟩ := forall₂_mapM_value hr hvs
    obtain ⟨o', hg, hoo⟩ := hfg vs vs' hrel hf
    exact ⟨o', by rw [hvs']; exact hg, hoo⟩
  · have ha' : ¬ os'.all Outcome.IsVal = true := by rw [← hall]; exact ha
    rw [ite_eq_right ha] at ho
    rw [ite_eq_right ha']
    have hne : Sources.dedup (os'.flatMap Outcome.sources) ≠ [] := by
      simp only [List.all_eq_true, not_forall] at ha'
      obtain ⟨x, hx, hxv⟩ := ha'
      cases x with
      | val v => simp [Outcome.IsVal] at hxv
      | violation S hS =>
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
        exact List.ne_nil_of_mem (Sources.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_, hx, hs⟩))
    refine ⟨.violation _ hne, by unfold Outcome.combined violationOf; rw [dite_eq_right hne], ?_⟩
    refine orel_of_noValue (combined_noValue ho) (fun v hv => by cases hv) ?_
    rintro ⟨s, hs, hp⟩
    rw [Outcome.combined_sources ho, Sources.mem_dedup] at hs
    obtain ⟨s', hs', hp'⟩ := forall₂_hasPresent hr hs hp
    exact ⟨s', Sources.mem_dedup.mpr hs', hp'⟩

theorem numOf_rel {w : World} {v v' : Value} (h : VRel w v v') : numOf v' = numOf v := by
  cases h <;> rfl

theorem mapM_numOf_rel {w : World} {vs vs' : List Value} (h : List.Forall₂ (VRel w) vs vs') :
    vs'.mapM numOf = vs.mapM numOf := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.mapM_cons, numOf_rel hr, ih]

theorem mapM_scaleFactor_rel {w : World} {vs vs' : List Value} (h : List.Forall₂ (VRel w) vs vs') :
    vs'.mapM scaleFactor = vs.mapM scaleFactor := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.mapM_cons, ih]
    cases hr <;> rfl

theorem symbolicAmount_rel {w : World} (c c' : Ctx) (Φ Φ' : Frame) (n : Option ℚ)
    (exps : List Int) (dim : Dimension) {vs vs' : List Value}
    (h : List.Forall₂ (VRel w) vs vs') {o : Outcome}
    (ho : symbolicAmount c Φ n exps dim vs = some o) :
    ∃ o', symbolicAmount c' Φ' n exps dim vs' = some o' ∧ ORel w o o' := by
  unfold symbolicAmount at ho ⊢
  rw [mapM_scaleFactor_rel h, ← h.length_eq]
  split at ho
  · rename_i len
    rw [ite_eq_left len]
    obtain ⟨xs,eq,rfl⟩ := Option.map_eq_some_iff.mp ho
    rw [eq, Option.map_some]
    split
    · exact ⟨_,rfl,ORel.refl w _⟩
    · exact ⟨_,rfl,raise_orel c c' Φ Φ' (fun he => absurd he (Cause.requirement_ne_present _ _ _))⟩
  · contradiction

theorem suppliedOut_rel {w : World} (c c' : Ctx) (Φ Φ' : Frame) (names : List (Nat × Nat))
    (n : ℚ) (exps : List Int) (dim : Dimension) {vs vs' : List Value}
    (h : List.Forall₂ (VRel w) vs vs') {o : Outcome}
    (ho : suppliedOut c Φ names n exps dim vs = some o) :
    ∃ o', suppliedOut c' Φ' names n exps dim vs' = some o' ∧ ORel w o o' := by
  unfold suppliedOut at ho ⊢
  rw [mapM_numOf_rel h]
  cases hq : vs.mapM numOf with
  | none =>
    rw [hq] at ho
    simp only at ho ⊢
    split at ho
    · rename_i eq
      rw [ite_eq_left eq]
      exact symbolicAmount_rel c c' Φ Φ' _ exps dim h ho
    · contradiction
  | some qs =>
    rw [hq] at ho
    simp only at ho ⊢
    by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
    · rw [ite_eq_left hc] at ho ⊢
      cases hp : suppliedProduct n (qs.zip exps) with
      | ok p =>
        simp only [hp, Option.some.injEq] at ho ⊢
        subst ho
        exact ⟨_, rfl, ORel.refl w _⟩
      | error e =>
        simp only [hp, Option.some.injEq] at ho ⊢
        subst ho
        exact ⟨_, rfl, raise_orel c c' Φ Φ'
          (fun he => absurd he (Cause.requirement_ne_present _ _ _))⟩
    · rw [ite_eq_right hc] at ho
      cases ho

theorem rangeOut_rel {w : World} {vs vs' : List Value} (h : List.Forall₂ (VRel w) vs vs')
    {o : Outcome} (ho : rangeOut vs = some o) :
    ∃ o', rangeOut vs' = some o' ∧ ORel w o o' := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨x, rest⟩⟩⟩ <;> simp [rangeOut] at ho
  cases h with
  | @cons _ a' _ l₂ ha h2 =>
    cases h2 with
    | @cons _ b' _ l₃ hb h3 =>
      cases h3
      subst ho
      refine ⟨_, rfl, .val ?_⟩
      have hc : opCmp a' b' = opCmp a b := by
        unfold opCmp scOf
        rw [VRel.view ha, VRel.view hb]
      unfold orderedRange
      rw [hc]
      cases opCmp a b with
      | none => exact .range ha hb
      | some r =>
        cases r with
        | lt => exact .range ha hb
        | eq => exact .range ha hb
        | gt => exact .range hb ha

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (k : Nat) a b, l[k]? = some a → l'[k]? = some b → R a b := by
  induction h with
  | nil => intro k a b ha; simp at ha
  | cons hr _ ih =>
    intro k a b ha hb
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb
      exact hr
    | succ k => exact ih k a b (by simpa using ha) (by simpa using hb)

theorem list_rel {w : World} {vs vs' : List Value} (h : List.Forall₂ (VRel w) vs vs') :
    VRel w (.list (vs.map Thunk.ready)) (.list (vs'.map Thunk.ready)) := by
  refine .list (by simp [h.length_eq]) fun k t t' h1 h2 => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at h1 h2
  obtain ⟨v, hv, rfl⟩ := h1
  obtain ⟨v', hv', rfl⟩ := h2
  exact .ready (forall₂_getElem? h k v v' hv hv')

theorem ratio_rel {w : World} {c c' : Ctx} (hδ : c.δ = c'.δ) (Φ Φ' : Frame) (vs : List Value)
    (F : Outcome → Outcome) (hF : ∀ (c : Ctx) Φ r, F (c.raise Φ r) = c.raise Φ r) {o : Outcome}
    (h : (primOut c Φ .mul vs).map F = some o) :
    ∃ o', (primOut c' Φ' .mul vs).map F = some o' ∧ ORel w o o' := by
  unfold primOut at h ⊢
  rw [← hδ]
  cases hap : Op.apply c.δ .mul vs with
  | none => rw [hap] at h; simp at h
  | some res =>
    rw [hap] at h
    cases res with
    | ok v =>
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, ORel.refl w _⟩
    | error cause =>
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      subst h
      refine ⟨_, rfl, ?_⟩
      rw [hF, hF]
      exact raise_orel c c' Φ Φ' (fun he => absurd he (Cause.requirement_ne_present _ _ _))

/-! ## The memo of the target -/

/-- An outcome of the target that a memo of the target keeps for one of the source: a related one,
the same one where the source has a list or an instance. -/
def Agree (w : World) (o o' : Outcome) : Prop :=
  ORel w o o' ∧ ∀ v, o = .val v → (v.asList? ≠ none ∨ ∃ j, v = .inst j) → o' = o

theorem Agree.refl (w : World) (o : Outcome) : Agree w o o :=
  ⟨ORel.refl w o, fun _ _ _ => rfl⟩

/-- A memo of the target: at each place that has an outcome in `M`, an outcome that the place may
have in the target and that keeps it. -/
noncomputable def tgtMemo (w : World) (M : Memo) : Memo := fun r =>
  if h : ∃ o', MayOut w r o' ∧ ∃ o, M r = some o ∧ Agree w o o' then some (Classical.choose h)
  else none

theorem tgtMemo_spec {w : World} {M : Memo} {r : Place} {o' : Outcome}
    (h : tgtMemo w M r = some o') : MayOut w r o' ∧ ∃ o, M r = some o ∧ Agree w o o' := by
  unfold tgtMemo at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

theorem tgtMemo_exists {w : World} {M : Memo} {r : Place} {o o' : Outcome} (hM : M r = some o)
    (h : MayOut w r o') (ha : Agree w o o') :
    ∃ o'', tgtMemo w M r = some o'' ∧ Agree w o o'' := by
  have hex : ∃ o', MayOut w r o' ∧ ∃ o, M r = some o ∧ Agree w o o' := ⟨o', h, o, hM, ha⟩
  refine ⟨Classical.choose hex, by unfold tgtMemo; rw [dite_eq_left hex], ?_⟩
  obtain ⟨-, o₀, hM₀, ha₀⟩ := Classical.choose_spec hex
  rw [hM] at hM₀
  cases hM₀
  exact ha₀

theorem tgtMemo_same {w : World} {M : Memo} {r : Place} {v : Value} (hM : M r = some (.val v))
    (hv : v.asList? ≠ none ∨ ∃ j, v = .inst j) (h : MayOut w r (.val v)) :
    tgtMemo w M r = some (.val v) := by
  obtain ⟨o'', h1, -, h2⟩ := tgtMemo_exists hM h (Agree.refl w _)
  rw [h1, h2 v rfl hv]

theorem scalar_of_numOf {v : Value} {q : ℚ} (h : numOf v = some q) : Scalar v := by
  cases v with
  | num q => exact .scalar (by simp [view])
  | amt q m => cases m <;> exact .scalar (by simp [view])
  | _ => simp [numOf] at h

theorem sizeOut_val {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (ho : sizeOut c Φ m u oe = some (.val v)) : Scalar v := by
  obtain ⟨q, hq, -⟩ := Lemma.Ir.sizeOut_val ho
  exact QuerySimStepStrict.magnitude_rigid hq

/-- The size of a unit is rigid. -/
theorem mayOut_sizeOf_scalar {w : World} {Φ : Frame} {m u : Nat} {o : Outcome}
    (h : MayOut w ⟨Φ, .sizeOf m u⟩ o) : ∀ v, o = .val v → Scalar v := by
  intro v hv
  subst hv
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ =>
      cases hs with
      | sizeOf _ _ _ _ ho => exact sizeOut_val ho
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | free _ _ hv' => exact hv' v rfl
  | split _ _ _ hv' => exact hv' v rfl
  | unknown _ hv' => exact hv' v rfl
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- A size that the source reads has, in the memo of the target, an outcome related to its own. -/
theorem tgt_of_size {w₁ w₂ : World} {M : Memo} {r : Place} {o : Outcome} {Φ : Frame} {m u : Nat}
    (hr : r = ⟨Φ, .sizeOf m u⟩) (hM : M r = some o) (hmay : MayOut w₁ r o)
    (hcov : Covered w₂ r o) : ∃ o', tgtMemo w₂ M r = some o' ∧ ORel w₂ o o' := by
  subst hr
  have hs := mayOut_sizeOf_scalar hmay
  obtain ⟨o', ho', hor⟩ := hcov.exact fun v hv => Or.inl (hs v hv)
  obtain ⟨o'', h1, h2⟩ := tgtMemo_exists hM ho' ⟨hor, fun v hv hl => by
    rcases hl with hl | ⟨j, rfl⟩
    · exact absurd (hs v hv).asList_none hl
    · exact absurd rfl ((hs _ hv).ne_inst j)⟩
  exact ⟨o'', h1, h2.1⟩

/-! ## Instances at paths the target makes alike -/

/-- An instance at a path that both requests make, with the same rows, is at the same path in the
target, by the same places, which the memo of the target gives the same instances and lists. -/
theorem InstanceAt.mirror {w₁ w₂ : World} {M : Memo} (hW : SimWorlds w₁ w₂) {q : Key}
    {i : Instance} {rs : List Place} (h : InstanceAt w₁.ctx M q i rs)
    (hM : ∀ r ∈ rs, ∀ o, M r = some o → MayOut w₁ r o) (hmade : w₁.ctx.PathMade q)
    (hrows : ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
      w₂.ctx.req (q' ++ [.label l]) = w₁.ctx.req (q' ++ [.label l])) :
    InstanceAt w₂.ctx (tgtMemo w₂ M) q i rs := by
  have hev : w₂.ctx.evidence = w₁.ctx.evidence := Ctx.evidence_eq hW.prog.symm hW.ann.symm
  revert hM hmade hrows
  induction h with
  | root hq =>
    intro _ _ _
    subst hq
    rw [hW.prog]
    exact InstanceAt.root rfl
  | @app q p i j n l e rs hi he hj hp hq ihi =>
    intro hM hmade hrows
    subst hq
    have hi' := ihi (fun r hr => hM r (List.mem_append_left _ hr))
      (pathMade_prefix hmade rfl)
      (fun q' l' j' rest e' => hrows q' l' j' (rest ++ [.application n]) (by rw [e']; simp))
    obtain ⟨f, args, rfl⟩ := application_apply he
    have hjM := hM _ (by simp) _ hj
    have hjeq := MayOut.apply_inv hjM
    have hj2 : MayOut w₂ ⟨i.frameOf l, .apply f n args⟩ (.val (.inst j)) :=
      MayOut.step (M := fun _ => none) (rs := [])
        (AStep.step (by rw [hjeq]; exact Step.apply) (by rintro ⟨k, hk, -⟩; cases hk)
          (by intro l b hb; simp [Expr.bodyOp?] at hb)
          (QueryDepth.outcome_mono (MayOut.depth hjM) hW.depth)) (by simp)
    have hj' := tgtMemo_same hj (Or.inr ⟨j, rfl⟩) hj2
    have he' : w₂.ctx.evidence.application i.definition n = some (l, .apply f n args) := by
      rw [hev]; exact he
    exact InstanceAt.app hi' he' hj' hp rfl
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ihi =>
    intro hM hmade hrows
    subst hq
    have hi' := ihi (fun x hx => hM x (by simp [hx]))
      (pathMade_prefix hmade rfl)
      (fun q' l' j' rest e' => hrows q' l' j' (rest ++ [.label l, .position (k + 1)])
        (by rw [e']; simp))
    obtain ⟨hsite, hargs⟩ := InstanceAt.siteArgs hW hi (fun x hx => hM x (by simp [hx]))
      (pathMade_prefix hmade rfl)
    obtain ⟨n, hn, -, hkn⟩ := hmade p l (k + 1) [] (by simp)
    have hn2 : w₂.ctx.req (p ++ [.label l]) = some (.rows n) := by
      rw [hrows p l (k + 1) [] (by simp)]; exact hn
    have hpath : i.path = p := InstanceAt.path_eq hi
    obtain ⟨N, hN⟩ := hW.intake₁
    obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -, hseal⟩ := hN.1 _ (by rw [hn]; simp)
    obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hpp hl
    rw [hsite] at hs'
    cases hs'
    rw [hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    obtain ⟨L, hP⟩ := hW.planned
    obtain ⟨fb, hfb⟩ := given_label hP (by rw [← hW.prog]; exact hD) hmm hg
    have hb : i.argument l = none := hargs l hseal
    have hmM := hM _ (by simp) _ hm
    rw [hfb] at hmM
    obtain ⟨dd, hT, hts⟩ := rows_inv hW.intake₁ (fun k hk => (hW.open₁ k hk).1) hmM rfl hb
      (by show w₁.ctx.req (i.path ++ [.label l]) = _; rw [hpath]; exact hn) hD hmm
      (by simp [Value.asList?])
    have hdep := QueryDepth.outcome_mono (MayOut.depth hmM) hW.depth
    simp only [Value.list.injEq] at hts
    have ht' : t = .ready (.inst (.mk dd (i.path ++ [.label l, .position (k + 1)]) [])) := by
      rw [hts] at ht
      simp only [rowsOf, List.getElem?_map, List.getElem?_range (by omega : k < n),
        Option.map_some, Option.some.injEq] at ht
      exact ht.symm
    subst ht'
    cases hf
    have hD2 : w₂.ctx.prog.definitions[i.definition]? = some D := by rw [← hW.prog]; exact hD
    have hL : MayOut w₂ ⟨i.frame l, m.expr⟩ (.val (.list ts)) := by
      rw [hfb]
      refine MayOut.step (M := fun _ => none) (rs := [])
        (AStep.step (Step.givenSupplied (rv := .rows n) hb hD2 hmm ?_ ?_)
          (by rintro ⟨k, hk, -⟩; cases hk) (by intro l b hb; simp [Expr.bodyOp?] at hb) hdep)
        (by simp)
      · show w₂.ctx.req (i.path ++ [.label l]) = _
        rw [hpath]; exact hn2
      · rw [hts]
        rcases hT with hT | hT
        · rw [hT]; exact ReadsSup.rowsInst rfl
        · rw [hT]; exact ReadsSup.rowsRow
    have hm2 := tgtMemo_same hm (Or.inl (by simp [Value.asList?])) hL
    exact InstanceAt.row hi' hD2 hmm hm2 ht Forces.ready hp rfl

/-! ## Paths read alike -/

/-- A path whose status the two requests share: made in both or in neither, with the same rows, and
pending in neither. -/
def Same (w₁ w₂ : World) (q : Key) : Prop :=
  (w₁.ctx.PathMade q → w₂.ctx.PathMade q ∧ ∀ q' l j rest,
      q = q' ++ [.label l, .position j] ++ rest →
      w₂.ctx.req (q' ++ [.label l]) = w₁.ctx.req (q' ++ [.label l])) ∧
    (w₂.ctx.PathMade q → w₁.ctx.PathMade q) ∧ ¬ w₁.ctx.PathPending q ∧
    ¬ w₂.ctx.PathPending q

/-- The outcomes of a path read alike: the same, or two related violations. -/
def OutRel (w : World) (o o' : Outcome) : Prop :=
  o' = o ∨ ∃ S hS S' hS', o = .violation S hS ∧ o' = .violation S' hS' ∧ ORel w o o'

theorem OutRel.orel {w : World} {o o' : Outcome} (h : OutRel w o o') : ORel w o o' := by
  rcases h with rfl | ⟨-, -, -, -, -, -, h⟩
  · exact ORel.refl w _
  · exact h

theorem PathsReadW.mirror {w₁ w₂ : World} {M : Memo} (hW : SimWorlds w₁ w₂) {w w' : Outcome}
    {ks : List Key} {os : List Outcome} {rj : List Place} (hj : PathsReadW w₁.ctx M w ks os rj)
    (hM : ∀ r ∈ rj, ∀ o, M r = some o → MayOut w₁ r o) (hst : ∀ q ∈ ks, Same w₁ w₂ q)
    (hww : OutRel w₂ w w') :
    ∃ os', PathsReadW w₂.ctx (tgtMemo w₂ M) w' ks os' rj ∧ List.Forall₂ (OutRel w₂) os os' := by
  revert hM hst
  induction hj with
  | nil => intro _ _; exact ⟨[], .nil, .nil⟩
  | @read q rest o os r rr hok hp _ ih =>
    intro hM hst
    obtain ⟨hs1, -, hs3, -⟩ := hst q List.mem_cons_self
    have hm₁ : w₁.ctx.PathMade q := by
      rcases hok with h | h
      · exact h
      · exact absurd h hs3
    obtain ⟨os', hj', hrel⟩ := ih (fun x hx => hM x (List.mem_append_right _ hx))
      (fun q' hq' => hst q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨hm₂, hrows⟩ := hs1 hm₁
    cases hp with
    | inst hi _ =>
      have hi' := InstanceAt.mirror hW hi (fun x hx => hM x (List.mem_append_left _ hx))
        hm₁ hrows
      exact ⟨_ :: os', .read (Or.inl hm₂) (.inst hi' hm₂) hj', .cons (Or.inl rfl) hrel⟩
    | missing _ _ _ _ _ _ hr' hq _ =>
      obtain ⟨n, hn, -⟩ := hm₁ _ _ _ _ hq
      rw [hr'] at hn
      cases hn
  | @wrong q rest os rr hw _ ih =>
    intro hM hst
    obtain ⟨-, hs2, -, hs4⟩ := hst q List.mem_cons_self
    obtain ⟨os', hj', hrel⟩ := ih hM (fun q' hq' => hst q' (List.mem_cons_of_mem _ hq'))
    refine ⟨w' :: os', .wrong ?_ hj', .cons hww hrel⟩
    rintro (h | h)
    · exact hw (Or.inl (hs2 h))
    · exact hs4 h

theorem sizePlaces_congr {w : World} {os os' : List Outcome}
    (h : List.Forall₂ (OutRel w) os os') (names : List (Nat × Nat)) :
    sizePlaces names os = sizePlaces names os' := by
  induction h generalizing names with
  | nil => simp [sizePlaces]
  | cons hr _ ih =>
    cases names with
    | nil => simp [sizePlaces]
    | cons nm ns =>
      have h1 := ih ns
      unfold sizePlaces at h1 ⊢
      rcases hr with rfl | ⟨S, hS, S', hS', rfl, rfl, -⟩
      · rw [List.zip_cons_cons, List.zip_cons_cons, List.filterMap_cons, List.filterMap_cons, h1]
      · simp only [List.zip_cons_cons, List.filterMap_cons]
        exact h1

theorem Gets.mirror {w : World} {M M' : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os)
    (hex : ∀ r ∈ ps, ∀ o, M r = some o → ∃ o', M' r = some o' ∧ ORel w o o') :
    ∃ os', Gets M' ps os' ∧ List.Forall₂ (ORel w) os os' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hπ _ ih =>
    obtain ⟨o', ho', hor⟩ := hex _ List.mem_cons_self _ hπ
    obtain ⟨os', hg, hrel⟩ := ih (fun r hr => hex r (List.mem_cons_of_mem _ hr))
    exact ⟨o' :: os', .cons ho' hg, .cons hor hrel⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (h : List.Forall₂ R a b) (h' : List.Forall₂ R a' b') : List.Forall₂ R (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons hr _ ih => exact .cons hr ih

/-! ## A supplied value read alike -/

mutual

/-- A supplied value read in the source, all of whose paths have the same status in the target, is
read in the target alike, by the same places, giving a related outcome. -/
theorem ReadsSup.mirror {w₁ w₂ : World} {M : Memo} (hW : SimWorlds w₁ w₂) {Φ₁ Φ₂ : Frame}
    {i i' : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup w₁.ctx M Φ₁ i l Tm T rv rr o) (ih : ReadsCov w₁ w₂ M rr)
    (hid : i'.definition = i.definition) (hip : i'.path = i.path)
    (hst : ∀ f, rv.Names f → Same w₁ w₂ f.1) :
    ∃ o', ReadsSup w₂.ctx (tgtMemo w₂ M) Φ₂ i' l Tm T rv rr o' ∧ ORel w₂ o o' := by
  have hsh : ∀ {T' : Ty} {rv' : ReqVal}, Shape w₁.ctx i.definition l T' rv' →
      Shape w₂.ctx i'.definition l T' rv' := fun hs => by
    rw [hid]; exact Shape.congr hW.prog hW.ann hs
  cases h with
  | wrong hn =>
    refine ⟨_, .wrong fun hs => hn ?_, raise_orel _ _ _ _ id⟩
    rw [hid] at hs
    exact Shape.congr hW.prog.symm hW.ann.symm hs
  | bool => exact ⟨_, .bool, ORel.refl w₂ _⟩
  | num hf => exact ⟨_, .num hf, ORel.refl w₂ _⟩
  | text hs => exact ⟨_, .text (hsh hs), ORel.refl w₂ _⟩
  | @amount M' n fs os osS rj o hs hj hg hso =>
    have hww : OutRel w₂ (w₁.ctx.raise Φ₁ (.shape Tm)) (w₂.ctx.raise Φ₂ (.shape Tm)) :=
      Or.inr ⟨_, _, _, _, rfl, rfl, raise_orel _ _ _ _ id⟩
    obtain ⟨os', hj', hrel⟩ := PathsReadW.mirror hW hj
      (fun r hr o ho => (ih r (List.mem_append_left _ hr) o ho).1)
      (fun q hq => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact hst f (.amount hf)) hww
    have hsz := sizePlaces_congr hrel (fs.map fun f => (f.2.1, f.2.2.1))
    obtain ⟨osS', hg', hrelS⟩ := Gets.mirror (w := w₂) (M' := tgtMemo w₂ M) hg
      (fun r hr o ho => by
        obtain ⟨k, nm, j, -, -, hreq⟩ := sizePlaces_mem hr
        have hc := ih r (List.mem_append_right _ hr) o ho
        exact tgt_of_size hreq ho hc.1 (hc.2 r (PRel.refl w₂ r)))
    have hall : List.Forall₂ (ORel w₂) (os ++ osS) (os' ++ osS') :=
      forall₂_append (hrel.imp fun _ _ h => h.orel) hrelS
    obtain ⟨o', hso', hoo⟩ := strict_rel hall hso
      (g := fun vs => suppliedOut w₂.ctx Φ₂ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (w₁.ctx.prog.factorsDim fs) (vs.drop fs.length))
      (fun vs vs' hv hf => suppliedOut_rel _ _ _ _ _ _ _ _ (List.forall₂_drop _ hv) hf)
    refine ⟨o', ?_, hoo⟩
    rw [hsz]
    rw [hsz] at hg'
    rw [hW.prog] at hso'
    exact .amount (hsh hs) hj' hg' hso'
  | ratio hs hso =>
    obtain ⟨o', hso', hoo⟩ := ratio_rel (w := w₂) (c' := w₂.ctx) (Φ' := Φ₂) hW.δ _ _ _
      (fun _ _ _ => rfl) hso
    exact ⟨o', .ratio (hsh hs) hso', hoo⟩
  | range hs ha hb hso =>
    obtain ⟨oa', ha', hoa⟩ := ReadsSup.mirror hW ha
      (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx) hid hip
      (fun f hf => hst f (.rangeLo hf))
    obtain ⟨ob', hb', hob⟩ := ReadsSup.mirror hW hb
      (ReadsCov.sub ih fun x hx => List.mem_append_right _ hx) hid hip
      (fun f hf => hst f (.rangeHi hf))
    obtain ⟨o', hso', hoo⟩ := strict_rel (.cons hoa (.cons hob .nil)) hso
      (g := rangeOut) (fun vs vs' hv hf => rangeOut_rel hv hf)
    exact ⟨o', .range (hsh hs) ha' hb' hso', hoo⟩
  | list hs hi hso =>
    obtain ⟨os', hi', hrel⟩ := ReadsItems.mirror hW hi ih hid hip
      (fun x hx f hf => hst f (.item hx hf))
    obtain ⟨o', hso', hoo⟩ := strict_rel hrel hso
      (g := fun vs => some (.val (.list (vs.map Thunk.ready))))
      (fun vs vs' hv hf => by
        simp only [Option.some.injEq] at hf
        subst hf
        exact ⟨_, rfl, .val (list_rel hv)⟩)
    exact ⟨o', .list (hsh hs) hi' hso', hoo⟩
  | rowsInst hS =>
    refine ⟨_, .rowsInst hS, ?_⟩
    rw [hip]
    exact ORel.refl w₂ _
  | rowsRow =>
    refine ⟨_, .rowsRow, ?_⟩
    rw [hip]
    exact ORel.refl w₂ _

theorem ReadsItems.mirror {w₁ w₂ : World} {M : Memo} (hW : SimWorlds w₁ w₂) {Φ₁ Φ₂ : Frame}
    {i i' : Instance} {l : Nat} {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place}
    {os : List Outcome} (h : ReadsItems w₁.ctx M Φ₁ i l Tm e items rs os)
    (ih : ReadsCov w₁ w₂ M rs) (hid : i'.definition = i.definition) (hip : i'.path = i.path)
    (hst : ∀ x ∈ items, ∀ f, x.Names f → Same w₁ w₂ f.1) :
    ∃ os', ReadsItems w₂.ctx (tgtMemo w₂ M) Φ₂ i' l Tm e items rs os' ∧
      List.Forall₂ (ORel w₂) os os' := by
  cases h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hx hr =>
    obtain ⟨o', hx', ho⟩ := ReadsSup.mirror hW hx
      (ReadsCov.sub ih fun y hy => List.mem_append_left _ hy) hid hip
      (fun f hf => hst _ List.mem_cons_self f hf)
    obtain ⟨os', hr', hos⟩ := ReadsItems.mirror hW hr
      (ReadsCov.sub ih fun y hy => List.mem_append_right _ hy) hid hip
      (fun y hy f hf => hst y (List.mem_cons_of_mem _ hy) f hf)
    exact ⟨o' :: os', .cons hx' hr', .cons ho hos⟩

end

end QuerySimGiven

end Lemma.Ir
