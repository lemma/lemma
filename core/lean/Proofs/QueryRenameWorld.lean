module
public import Proofs.QueryRenameWorldBasics
public import Specification.Ir.QueryAbs

/-! The world relations at the places of two regions, renamed (design A.7, revision 3): what a place
of the regions may be, hold and read is what the renamed place may be, hold and read, renamed. The
reads of `openReads` (`OpenRead`) are the one exception: they are the places on the way of a unit
that a supplied value may name, global places that are read as they are, from the place and from the
renamed place alike. One mutual structural recursion over the derivations. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A rule but `openReads` is a rule. -/
theorem aStepOwn_aStep {w : World} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStepOwn w M π rs o) : AStep w M π rs o := by
  cases h with
  | step h he hc hd => exact .step h he hc hd
  | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
  | member hj hD hm h => exact .member hj hD hm h
  | head hl hv h => exact .head hl hv h
  | tail hl hv ht h => exact .tail hl hv ht h
  | found hl hv ht hf hc h hch => exact .found hl hv ht hf hc h hch
  | keys hx hl hv h ho => exact .keys hx hl hv h ho

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

theorem noChange_ren {w : World} (hW : WLaws w fk K) {Φ : Frame} (hΦ : oF K Φ) {l : Expr}
    (h : ¬ w.Changes ⟨Φ, l⟩) : ¬ w.Changes ⟨rF fk Φ, l⟩ := by
  intro hc
  have := hW.ch ⟨rF fk Φ, l⟩ (oF_rF hW.laws.keep hΦ) hc
  rw [rP_mk, rF_rF hW.laws.inv] at this
  exact h this

/-- What a rule of a place of the regions gives renamed: a rule of the renamed place with the renamed
outcome and outcomes of the world in its memo; every place read is of the regions and read renamed,
or a global read (`OpenRead`) read as it is; and when the rule is not `openReads` (`AStepOwn`), the
renamed rule is not either, and every place read is of the regions and read renamed. -/
def StepRen (w : World) (fk : Key → Key) (K : Key → Prop) (M : Memo) (π : Place)
    (rs : List Place) (o : Outcome) : Prop :=
  ∃ M' rs', AStep w M' (rP fk π) rs' (rO fk o) ∧
    (∀ r ∈ rs', ∀ o', M' r = some o' → MayOut w r o') ∧
    (∀ ρ ∈ rs, (oP K ρ ∧ rP fk ρ ∈ rs') ∨ (OpenRead w π ρ ∧ ρ ∈ rs')) ∧
    (AStepOwn w M π rs o → AStepOwn w M' (rP fk π) rs' (rO fk o) ∧
      ∀ ρ ∈ rs, oP K ρ ∧ rP fk ρ ∈ rs')

/-- The reads of a renamed rule but `openReads` in the renamed memo, when the reads are of the
regions. -/
theorem normal_own {w : World} (hk : ∀ k, fk (fk k) = k) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (hown : ∀ r ∈ rs, oP K r)
    (hih : ∀ r ∈ rs, oP K r → ∀ o', M r = some o' → oO K o' ∧ MayOut w (rP fk r) (rO fk o'))
    (hA : AStepOwn w (rM fk M) (rP fk π) (rs.map (rP fk)) (rO fk o)) :
    StepRen w fk K M π rs o := by
  refine ⟨rM fk M, rs.map (rP fk), aStepOwn_aStep hA, fun r' hr' o'' hm => ?_, fun ρ hρ =>
    Or.inl ⟨hown ρ hρ, List.mem_map_of_mem hρ⟩, fun _ =>
      ⟨hA, fun ρ hρ => ⟨hown ρ hρ, List.mem_map_of_mem hρ⟩⟩⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  rw [rM_rP hk] at hm
  obtain ⟨o', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
  exact (hih r hr (hown r hr) o' hm').2

/-- The rule `step` of a place of the regions, renamed. -/
theorem step_case {w : World} (hW : WLaws w fk K) {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hd : o.DepthLE w.depthLimit) (hπ : oP K π)
    (hih : ∀ r ∈ rs, oP K r → ∀ o', M r = some o' → oO K o' ∧ MayOut w (rP fk r) (rO fk o')) :
    oO K o ∧ StepRen w fk K M π rs o := by
  obtain ⟨hown, ho, hs'⟩ := step_ren hW.laws hs hπ (fun r hr' hp o' hm => (hih r hr' hp o' hm).1)
  exact ⟨ho, normal_own hW.laws.inv hown hih (.step hs' (fun h' => he ((isElement_rP _).1 h'))
    (fun l b hb => noChange_ren hW hπ (hc l b hb)) (outcome_depth hd))⟩

/-- The rule `supplied` of a place of the regions, renamed. -/
theorem supplied_case {w : World} (hW : WLaws w fk K) {M : Memo} {Φ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w.Unsettled Φ l m.ty) (ho : Supplied w.ctx w.rowLimit Φ l m.ty o) (hΦ : oF K Φ) :
    oO K o ∧ StepRen w fk K M ⟨Φ, .given l fb⟩ [] o := by
  obtain ⟨hoo, ho'⟩ := supplied_ren hW hΦ ho
  have hA : AStepOwn w M (rP fk ⟨Φ, .given l fb⟩) [] (rO fk o) :=
    .supplied (argument_none hb) (by simpa using hD) hm (unsettled_ren hW hΦ hs) ho'
  exact ⟨hoo, M, [], aStepOwn_aStep hA, by simp, by simp, fun _ => ⟨hA, by simp⟩⟩

mutual

theorem mayOut_ren {w : World} (hW : WLaws w fk K) {π : Place} {o : Outcome}
    (h : MayOut w π o) (hπ : oP K π) : oO K o ∧ MayOut w (rP fk π) (rO fk o) :=
  match h with
  | .step hA hr => by
    obtain ⟨ho, M', rs', hA', hr', -, -⟩ := aStep_ren' hW hA hπ hr
      (fun r hr' hp o' hm => mayOut_ren hW (hr r hr' o' hm) hp)
    exact ⟨ho, .step hA' hr'⟩
  | .free h₁ hp hv => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    exact ⟨oO_rigid hv, .free h₁' ((hasPresent_rO _).2 hp) (rigid_rO hv)⟩
  | .split h₁ h₂ hne hv => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨-, h₂'⟩ := mayOut_ren hW h₂ hπ
    exact ⟨oO_rigid hv, .split h₁' h₂' (apart_rO hW.laws.inv hne) (rigid_rO hv)⟩
  | .opened hb hD hm hs hv =>
    ⟨oO_rigid hv, .opened (argument_none hb) (by simpa using hD) hm (unsettled_ren hW hπ hs)
      (rigid_rO hv)⟩
  | .unknown he hv => ⟨oO_rigid hv, .unknown ((isElement_rP _).2 he) (rigid_rO hv)⟩
  | @MayOut.element _ Φ k l Ψ op t o hk ht ho => by
    have hΦ : oF K Φ := hπ
    have hΨ : oF K Ψ := (oT_pending K _ _).1 (oF_bound K hΦ hk)
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hΨ
    obtain ⟨hoo, ho'⟩ := forceOut_ren hW ho htt
    exact ⟨hoo, .element (op := op) (by rw [rF_bound, List.getElem?_map, hk]; rfl) ht' ho'⟩
  | .pick hx h₁ hp ht ho => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hπ
    obtain ⟨hoo, ho'⟩ := forceOut_ren hW ho htt
    exact ⟨hoo, .pick hx h₁' ((hasPresent_rO _).2 hp) ht' ho'⟩
  | .pickFree hx h₁ hp hv => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    exact ⟨oO_rigid hv, .pickFree hx h₁' ((hasPresent_rO _).2 hp) (rigid_rO hv)⟩
  | @MayOut.product _ Φ l b o₁ o h₁ hp ho => by
    have hΦ : oF K Φ := hπ
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hΦ
    have hE : oF K (Φ.extend (.product l b) (.pending l Φ) 0) :=
      oF_extend K hΦ _ ((oT_pending K _ _).2 hΦ) 0
    obtain ⟨hoo, ho'⟩ := mayOut_ren hW ho hE
    exact ⟨hoo, .product h₁' ((hasPresent_rO _).2 hp) (by simpa using ho')⟩
  | .changing hb hc hv => ⟨oO_rigid hv, .changing hb (hW.ch _ (by exact hπ) hc) (rigid_rO hv)⟩
termination_by structural h

theorem forceOut_ren {w : World} (hW : WLaws w fk K) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) (ht : oT K t) : oO K o ∧ ForceOut w (rT fk t) (rO fk o) :=
  match h with
  | .ready => ⟨(oO_val K).2 ((oT_ready K _).1 ht), .ready⟩
  | .pending h => by
    obtain ⟨hoo, h'⟩ := mayOut_ren hW h ((oT_pending K _ _).1 ht)
    exact ⟨hoo, .pending h'⟩
termination_by structural h

theorem elemFrom_ren {w : World} (hW : WLaws w fk K) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) (hπ : oP K π) : oT K t ∧ ElemFrom w (rP fk π) (rT fk t) :=
  match h with
  | .list hm hv ht => by
    obtain ⟨hvo, hm'⟩ := mayOut_ren hW hm hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    exact ⟨hts _ ht, .list hm' (asList_some hv) (List.mem_map_of_mem ht)⟩
  | @ElemFrom.map _ Φ l b o₁ h₁ hp => by
    have hΦ : oF K Φ := hπ
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hΦ
    refine ⟨(oT_pending K _ _).2 (oF_extend K hΦ _ ((oT_pending K _ _).2 hΦ) 0), ?_⟩
    have := ElemFrom.map (w := w) (b := b) h₁' ((hasPresent_rO _).2 hp)
    simpa using this
  | .pass hr hf ht => by
    rcases mayRead_ren hW hr hπ with ⟨hρ, hr'⟩ | ⟨hop, -⟩
    · obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hρ
      exact ⟨htt, .pass hr' (flows_ren hf) ht'⟩
    · obtain ⟨Φ', l, fb, D', m', rv, f, us, hx, hnone, -⟩ := hop
      simp only [Place.Flows, hx] at hf
      obtain ⟨e, Ψ, ha, -⟩ := hf
      rw [hnone] at ha
      cases ha
  | @ElemFrom.member _ Φ e l ds ty j D m t hj hD hm hr ht => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hjo, hj'⟩ := mayOut_ren hW hj hΦ
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    have hp : oP K ⟨j.frame l, m.expr⟩ := oI_frame K hjI l
    rcases mayRead_ren hW hr hπ with ⟨-, hr'⟩ | ⟨hop, -⟩
    · obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hp
      exact ⟨htt, .member hj' (by simpa using hD) hm (by simpa using hr') (by simpa using ht')⟩
    · obtain ⟨Φ', l', fb, D', m', rv, f, us, hx, -⟩ := hop
      cases hx
  | .picked hx h₁ hp hl ht => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨hpe, hl'⟩ := elemFrom_ren hW hl hπ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht ((oT_pending K _ _).1 hpe)
    exact ⟨htt, .picked hx h₁' ((hasPresent_rO _).2 hp) hl' ht'⟩
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv ho ht => by
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    have hΨ : oF K Ψ := (oT_pending K e Ψ).1 (hts (.pending e Ψ) (by simp))
    obtain ⟨-, ho'⟩ := mayOut_ren hW ho hΨ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hΨ
    exact ⟨htt, .head hl' (asList_some hv) ho' ht'⟩
  | @ElemFrom.tail _ Φ l e Ψ v ts o t hl hv hlt ho ht => by
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hπ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    have hΨ : oF K Ψ := (oT_pending K e Ψ).1 (hts (.pending e Ψ) (List.mem_of_getLast? hlt))
    obtain ⟨-, ho'⟩ := mayOut_ren hW ho hΨ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hΨ
    exact ⟨htt, .tail hl' (asList_some hv) (by rw [List.getLast?_map, hlt]; rfl) ho' ht'⟩
  | @ElemFrom.found _ Φ l cond e Ψ v ts k o t hl hv hk hf hc hch ho ht => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hΦ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    have hΨ : oF K Ψ := (oT_pending K e Ψ).1 (hts (.pending e Ψ) (List.mem_of_getElem? hk))
    have hf' : ∀ k' t', k' < k → (ts.map (rT fk))[k']? = some t' →
        MayOut w ⟨(rF fk Φ).extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)) := by
      intro k' t' hlt ht'
      rw [List.getElem?_map] at ht'
      obtain ⟨t0, ht0, rfl⟩ := Option.map_eq_some_iff.mp ht'
      have hE : oF K (Φ.extend (.find l cond) t0 (k' + 1)) :=
        oF_extend K hΦ _ (hts _ (List.mem_of_getElem? ht0)) _
      have := (mayOut_ren hW (hf k' t0 hlt ht0) hE).2
      simpa using this
    have hE : oF K (Φ.extend (.find l cond) (.pending e Ψ) (k + 1)) :=
      oF_extend K hΦ _ (hts _ (List.mem_of_getElem? hk)) _
    have hc' := (mayOut_ren hW hc hE).2
    obtain ⟨-, ho'⟩ := mayOut_ren hW ho hΨ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hΨ
    exact ⟨htt, .found hl' (asList_some hv) (by simp [hk]) hf' (by simpa using hc')
      (noChange_ren hW hΦ hch) ho' ht'⟩
  | @ElemFrom.fallback _ Φ l e o t hb hr ho ht => by
    have hΦ : oF K Φ := hπ
    obtain ⟨-, ho'⟩ := mayOut_ren hW ho hΦ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hΦ
    exact ⟨htt, .fallback (argument_none hb) (req_keyOf_rF hW.laws hΦ l) ho' ht'⟩
termination_by structural h

theorem mayRead_ren {w : World} (hW : WLaws w fk K) {π ρ : Place} (h : MayRead' w π ρ)
    (hπ : oP K π) :
    (oP K ρ ∧ MayRead' w (rP fk π) (rP fk ρ)) ∨ (OpenRead w π ρ ∧ MayRead' w (rP fk π) ρ) :=
  match h with
  | .step hA hr hρ => by
    obtain ⟨-, M', rs', hA', hr', hc, -⟩ := aStep_ren' hW hA hπ hr
      (fun r hr' hp o' hm => mayOut_ren hW (hr r hr' o' hm) hp)
    rcases hc _ hρ with ⟨hpρ, hm⟩ | ⟨hop, hm⟩
    · exact Or.inl ⟨hpρ, .step hA' hr' hm⟩
    · exact Or.inr ⟨hop, .step hA' hr' hm⟩
  | .listOf hb hc => Or.inl ⟨hπ, .listOf hb (hW.ch _ (by exact hπ) hc)⟩
  | @MayRead'.body _ Φ e l b o₁ hb h₁ hp => by
    have hΦ : oF K Φ := hπ
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hΦ
    have hE : oF K (Φ.extend e (.pending l Φ) 0) := oF_extend K hΦ _ ((oT_pending K _ _).2 hΦ) 0
    have := MayRead'.body (w := w) hb h₁' ((hasPresent_rO _).2 hp)
    exact Or.inl ⟨hE, by simpa using this⟩
  | @MayRead'.element _ Φ k l Ψ op e Ψ' hk ht => by
    have hΦ : oF K Φ := hπ
    have hΨ : oF K Ψ := (oT_pending K _ _).1 (oF_bound K hΦ hk)
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hΨ
    exact Or.inl ⟨(oT_pending K _ _).1 hpe, .element (op := op) (by rw [rF_bound, List.getElem?_map, hk]; rfl) ht'⟩
  | .pick hx h₁ hp ht => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hπ
    exact Or.inl ⟨(oT_pending K _ _).1 hpe, .pick hx h₁' ((hasPresent_rO _).2 hp) ht'⟩
  | .keyElem hx h₁ hp ht => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨hpe, ht'⟩ := elemFrom_ren hW ht hπ
    exact Or.inl ⟨(oT_pending K _ _).1 hpe, .keyElem hx h₁' ((hasPresent_rO _).2 hp) ht'⟩
  | @MayRead'.keyPlace _ Φ x l o₁ t j ps ρ hx h₁ hp ht hj hk hρ => by
    obtain ⟨-, h₁'⟩ := mayOut_ren hW h₁ hπ
    obtain ⟨htt, ht'⟩ := elemFrom_ren hW ht hπ
    obtain ⟨hjo, hj'⟩ := forceOut_ren hW hj htt
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    have hk' : keyPlaces w.ctx.prog (rI fk j) = some (ps.map (rP fk)) := by
      rw [keyPlaces_rI, hk]; rfl
    exact Or.inl ⟨mem_keyPlaces_own hk hjI ρ hρ,
      .keyPlace hx h₁' ((hasPresent_rO _).2 hp) ht' hj' hk' (List.mem_map_of_mem hρ)⟩
  | @MayRead'.supplied _ Φ l fb D m rv f rs ρ hb hD hm hr hsh hf hu hρ => by
    have hΦ : oF K Φ := hπ
    rw [req_keyOf hW.laws hΦ l] at hr
    cases hr
termination_by structural h

theorem aStep_ren' {w : World} (hW : WLaws w fk K) {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (h : AStep w M π rs o) (hπ : oP K π)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hih : ∀ r ∈ rs, oP K r → ∀ o', M r = some o' → oO K o' ∧ MayOut w (rP fk r) (rO fk o')) :
    oO K o ∧ StepRen w fk K M π rs o :=
  have hk := hW.laws.inv
  have hHM : HM K M rs := fun r hr' hp o' hm => (hih r hr' hp o' hm).1
  match h with
  | .step hs he hc hd => step_case hW hs he hc hd hπ hih
  | .supplied hb hD hm hs ho => supplied_case hW hb hD hm hs ho hπ
  | @AStep.openReads _ M Φ l fb D m rv f rs hb hD hm hs hsh hf hu => by
    have hΦ : oF K Φ := hπ
    by_cases hown : AStepOwn w M ⟨Φ, .given l fb⟩ rs (w.ctx.raise Φ (.shape m.ty))
    · -- The same outcome by a rule that is not `openReads`: rename that rule.
      cases hown with
      | step hs he hc hd => exact step_case hW hs he hc hd hπ hih
      | supplied hb' hD' hm' hs' ho' => exact supplied_case hW hb' hD' hm' hs' ho' hΦ
      | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    refine ⟨oO_raise K _ _ _, M, rs, ?_, hr, fun ρ hρ =>
      Or.inr ⟨⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩, hρ⟩,
      fun h' => absurd h' hown⟩
    rw [← raise_rF' _ Φ _ rfl]
    exact .openReads (argument_none hb) (by simpa using hD) hm (hW.sup Φ l hΦ hs) (by simpa using hsh)
      hf hu
  | @AStep.member _ M Φ e l ds ty j D m o hj hD hm h => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hjo, hj'⟩ := mayOut_ren hW hj hΦ
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    have hp : oP K ⟨j.frame l, m.expr⟩ := oI_frame K hjI l
    have hown : ∀ r ∈ [(⟨Φ, e⟩ : Place), ⟨j.frame l, m.expr⟩], oP K r := by
      intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hΦ
      · exact hp
    have hA' : AStepOwn w (rM fk M) (rP fk ⟨Φ, .project e l ds ty⟩)
        ([(⟨Φ, e⟩ : Place), ⟨j.frame l, m.expr⟩].map (rP fk)) (rO fk o) := by
      have := AStepOwn.member (w := w) (M := rM fk M) (Φ := rF fk Φ) (l := l) (ds := ds) (ty := ty)
        (o := rO fk o) hj' (by simpa using hD) hm (by simpa using rM_some hk h)
      simpa using this
    exact ⟨hHM _ (by simp) hp _ h, normal_own hk hown hih hA'⟩
  | @AStep.head _ M Φ l v t ts rt o hl hv h => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hΦ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    obtain ⟨h1, h2⟩ := forces_own h (hts t (by simp)) (hHM.sub (fun r hr' => List.mem_cons_of_mem _ hr'))
    exact ⟨h2, normal_own hk (cons_own (π := ⟨Φ, l⟩) hΦ h1) hih (.head hl' (asList_some hv) (forces_ren hk h))⟩
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht h => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hΦ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    obtain ⟨h1, h2⟩ := forces_own h (hts t (List.mem_of_getLast? ht))
      (hHM.sub (fun r hr' => List.mem_cons_of_mem _ hr'))
    exact ⟨h2, normal_own hk (cons_own (π := ⟨Φ, l⟩) hΦ h1) hih (.tail hl' (asList_some hv)
      (by rw [List.getLast?_map, ht]; rfl) (forces_ren hk h))⟩
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht hf hc h hch => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hΦ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    have hte : ∀ t' ∈ ts.take (k + 1), oT K t' := fun t' ht' => hts t' (List.mem_of_mem_take ht')
    have hep := elementPlaces_own (op := .find l cond) (e := cond) hΦ hte
    obtain ⟨h1, h2⟩ := forces_own h (hts t (List.mem_of_getElem? ht))
      (hHM.sub (fun r hr' => List.mem_append_right _ hr'))
    have hown : ∀ r ∈ ((⟨Φ, l⟩ : Place) :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt,
        oP K r := by
      intro r hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact cons_own (π := ⟨Φ, l⟩) hΦ hep r hr'
      · exact h1 r hr'
    have hf' : ∀ k' t', k' < k → (ts.map (rT fk))[k']? = some t' →
        MayOut w ⟨(rF fk Φ).extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)) := by
      intro k' t' hlt ht'
      rw [List.getElem?_map] at ht'
      obtain ⟨t0, ht0, rfl⟩ := Option.map_eq_some_iff.mp ht'
      have hE : oF K (Φ.extend (.find l cond) t0 (k' + 1)) :=
        oF_extend K hΦ _ (hts _ (List.mem_of_getElem? ht0)) _
      have := (mayOut_ren hW (hf k' t0 hlt ht0) hE).2
      simpa using this
    have hE : oF K (Φ.extend (.find l cond) t (k + 1)) :=
      oF_extend K hΦ _ (hts _ (List.mem_of_getElem? ht)) _
    have hc' := (mayOut_ren hW hc hE).2
    have hA' := AStepOwn.found (w := w) (M := rM fk M) (Φ := rF fk Φ) (cond := cond) (k := k) hl'
      (asList_some hv) (by simp [ht]) hf' (by simpa using hc') (forces_ren hk h)
      (noChange_ren hW hΦ hch)
    have e1 : (((⟨Φ, l⟩ : Place) :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt).map
        (rP fk) = ((⟨rF fk Φ, l⟩ : Place) :: elementPlaces (.find l cond) (rF fk Φ)
          ((ts.map (rT fk)).take (k + 1)) cond) ++ rt.map (rP fk) := by
      rw [← List.map_take, elementPlaces_rT]
      simp
    rw [← e1] at hA'
    exact ⟨h2, normal_own hk hown hih hA'⟩
  | @AStep.keys _ M Φ x l b v ts rs os o hx hl hv h ho => by
    have hΦ : oF K Φ := hπ
    obtain ⟨hvo, hl'⟩ := mayOut_ren hW hl hΦ
    have hts := oV_asList K ((oO_val K).1 hvo) hv
    obtain ⟨h1, h2, h'⟩ := keysW_ren hW h hts
    exact ⟨oO_strict' K h2 ho (fun vs hvs o' h'' => oO_keyedOut K hvs h''),
      normal_own hk (cons_own (π := ⟨Φ, l⟩) hΦ h1) hih (.keys hx hl' (asList_some hv) h'
        (strict_ren hk ho (fun vs _ => keyedOut_rV hk _ Φ b vs)))⟩
termination_by structural h

theorem keysW_ren {w : World} (hW : WLaws w fk K) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : KeysW w ts rs os) (ht : ∀ t ∈ ts, oT K t) :
    (∀ r ∈ rs, oP K r) ∧ (∀ o ∈ os, oO K o) ∧ KeysW w (ts.map (rT fk)) (rs.map (rP fk))
      (os.map (rO fk)) :=
  match h with
  | .nil => ⟨by simp, by simp, .nil⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => by
    obtain ⟨hjo, hf'⟩ := forceOut_ren hW hf (ht t (by simp))
    have hjI : oI K j := (oV_inst K j).1 ((oO_val K).1 hjo)
    have hps := mem_keyPlaces_own hp hjI
    have hks : ∀ x ∈ oks, oO K x := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
      have hn' : n < ps.length := hl ▸ hn
      exact (mayOut_ren hW (hk n ps[n] oks[n] (List.getElem?_eq_getElem hn')
        (List.getElem?_eq_getElem hn)) (hps _ (List.getElem_mem hn'))).1
    have hk' : ∀ (n : Nat) p x, (ps.map (rP fk))[n]? = some p → (oks.map (rO fk))[n]? = some x →
        MayOut w p x := by
      intro n p x hp' hx'
      rw [List.getElem?_map] at hp' hx'
      obtain ⟨p0, hp0, rfl⟩ := Option.map_eq_some_iff.mp hp'
      obtain ⟨x0, hx0, rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact (mayOut_ren hW (hk n p0 x0 hp0 hx0) (hps p0 (List.mem_of_getElem? hp0))).2
    obtain ⟨ih1, ih2, hr'⟩ := keysW_ren hW hr (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
    refine ⟨fun r hr'' => ?_, fun o ho => ?_, ?_⟩
    · simp only [List.mem_append] at hr''
      rcases hr'' with (hr'' | hr'') | hr''
      · exact reads_own (ht t (by simp)) r hr''
      · exact hps r hr''
      · exact ih1 r hr''
    · simp only [List.mem_cons, List.mem_append] at ho
      rcases ho with rfl | ho | ho
      · exact hjo
      · exact hks o ho
      · exact ih2 o ho
    · rw [List.map_cons, List.map_append, List.map_append, ← reads_rT, List.map_cons,
        List.map_append]
      exact .cons hf' (by rw [keyPlaces_rI, hp]; rfl) (by simp [hl]) hk' hr'
  | @KeysW.none _ t rest o rr os hf hn hr => by
    obtain ⟨hoo, hf'⟩ := forceOut_ren hW hf (ht t (by simp))
    obtain ⟨ih1, ih2, hr'⟩ := keysW_ren hW hr (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
    refine ⟨fun r hr'' => ?_, fun o' ho => ?_, ?_⟩
    · rcases List.mem_append.mp hr'' with hr'' | hr''
      · exact reads_own (ht t (by simp)) r hr''
      · exact ih1 r hr''
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact hoo
      · exact ih2 o' ho
    · rw [List.map_cons, List.map_append, ← reads_rT, List.map_cons]
      exact .none hf' ((noValue_rO _).2 hn) hr'
termination_by structural h

end

/-- What a rule of a place of the regions gives renamed (`aStep_ren'` without its last part). -/
theorem aStep_ren {w : World} (hW : WLaws w fk K) {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (h : AStep w M π rs o) (hπ : oP K π)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hih : ∀ r ∈ rs, oP K r → ∀ o', M r = some o' → oO K o' ∧ MayOut w (rP fk r) (rO fk o')) :
    oO K o ∧ ∃ M' rs', AStep w M' (rP fk π) rs' (rO fk o) ∧
      (∀ r ∈ rs', ∀ o', M' r = some o' → MayOut w r o') ∧
      ∀ ρ ∈ rs, (oP K ρ ∧ rP fk ρ ∈ rs') ∨ (OpenRead w π ρ ∧ ρ ∈ rs') := by
  obtain ⟨ho, M', rs', hA, hr', hc, -⟩ := aStep_ren' hW h hπ hr hih
  exact ⟨ho, M', rs', hA, hr', hc⟩

/-- A global read is a read. -/
theorem openRead_mayRead {w : World} {π ρ : Place} (h : OpenRead w π ρ) : MayRead' w π ρ := by
  obtain ⟨Φ, l, fb, D, m, rv, f, us, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩ := h
  exact .step (M := fun _ => none) (.openReads hb hD hm hs hsh hf hu) (fun _ _ _ h => by cases h) hρ

end Ren

end Lemma.Ir
