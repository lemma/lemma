module
public import Proofs.QueryWorldTSParts

/-! Part TS of the finite world (`sim_plan.md` section F): the rules of the forms that seek in a list
(`find`, `any`, `all`, `first`, `last`, `top`) read well-typed places, and a value that is not rigid
that they give has every type of their expression. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Helpers -/

theorem asList_not_rigid {v : Value} {ts : List Thunk} (h : v.asList? = some ts) : ¬ v.Rigid :=
  fun hr => by rw [Value.Rigid.asList_none hr] at h; cases h

/-- The elements of a list that a well-typed operand gives. -/
theorem seekOperand_elems {Φ : Frame} {l : Expr} {v : Value} {ts : List Thunk} {d : Nat} {Γ : Scope}
    {ns : List Nat} {al : Ann} {E : Elem} (ho : OutOK w A ⟨Φ, l⟩ (.val v))
    (hva : v.asList? = some ts) (hP : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns al)
    (hl : Typed w.ctx.prog Γ l (.list E)) :
    ts.length ≤ al.length ∧ ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0 :=
  valTyW_elems (ho v rfl (asList_not_rigid hva) d Γ ns al hP _ hl) hva

theorem seekGetJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit => intro r hr; simp at hr; subst hr; simp
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem raise_not_val (c : Ctx) (Φ : Frame) (q : Requirement) (v : Value) :
    c.raise Φ q ≠ .val v := by
  simp [Ctx.raise]

/-- The finds of `find`: the conditions it reads are at elements of the list at positions of `1` or
more, the other reads are those of forcing an element, and a value that is not rigid is one an
element forces to. -/
theorem finds_ok {R : Value → Prop} {M : Memo} {op cond : Expr} {Φ : Frame} {k : Nat}
    {ts : List Thunk}
    {rs : List Place} {o : Outcome} (h : Finds w.ctx M op Φ cond k ts rs o) (hk : 1 ≤ k)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') {E : Elem}
    (hts : ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) :
    (∀ r ∈ rs, (∃ t j, j ≠ 0 ∧ t ∈ ts ∧ r = ⟨Φ.extend op t j, cond⟩) ∨
      ∃ d' Γ' ns' a' T', PlaceTyW w.ctx.prog A r d' Γ' ns' a' ∧
        Typed w.ctx.prog Γ' r.expr T' ∧
        ∀ t', ElemTy w.ctx.prog A r.frame t' T' → ElemTy w.ctx.prog A Φ t' (.elem E)) ∧
    ∀ v, o = .val v → R v → ValTyW w.ctx.prog A Φ v (.elem E) 0 := by
  induction h with
  | nil => exact ⟨by simp, fun v hv => absurd hv (raise_not_val _ _ _ _)⟩
  | @isTrue k t rest rt o hc hf =>
    have hf' := forces_ok hf (fun r hr' o' hM => hr r (List.mem_cons_of_mem _ hr') o' hM)
      (hts t (by simp))
    refine ⟨fun r hr' => ?_, hf'.2⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact Or.inl ⟨t, k, by omega, by simp, rfl⟩
    · exact Or.inr (hf'.1 r hr')
  | @isFalse k t rest rs' o hc hrest ih =>
    have ih' := ih (by omega) (fun r hr' o' hM => hr r (List.mem_cons_of_mem _ hr') o' hM)
      (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    refine ⟨fun r hr' => ?_, ih'.2⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact Or.inl ⟨t, k, by omega, by simp, rfl⟩
    · rcases ih'.1 r hr' with ⟨t', j, hj, ht', rfl⟩ | h'
      · exact Or.inl ⟨t', j, hj, List.mem_cons_of_mem _ ht', rfl⟩
      · exact Or.inr h'
  | @other k t rest o hc hn =>
    refine ⟨fun r hr' => ?_, fun v hv => absurd hv (fun h' => hn v h')⟩
    simp only [List.mem_singleton] at hr'
    exact Or.inl ⟨t, k, by omega, by simp, hr'⟩

/-- The annotation of a part of an expression with two parts and no body. -/
theorem occ_two (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e x y : Expr} {a : Ann}
    (ho : Occ w.ctx.prog A d Γ ns e a) (hpe : e.parts = [x, y]) (hb : e.bodyOp? = none)
    (hg : ¬ e.IsGiven) :
    ∃ ax ay, a.parts = [ax, ay] ∧ Occ w.ctx.prog A d Γ ns x ax ∧ Occ w.ctx.prog A d Γ ns y ay := by
  have hl := PlacedFramed.ann_parts infra H.setup ho
  rw [hpe] at hl
  obtain ⟨ax, ay, hp⟩ := List.length_eq_two.mp hl
  exact ⟨ax, ay, hp, Occ.part ho (by rw [hpe, hp]; simp) hb hg,
    Occ.part ho (by rw [hpe, hp]; simp) hb hg⟩

/-- The annotation of the part of an expression with one part and no body. -/
theorem occ_one (H : Hyp w A L) {d : Nat} {Γ : Scope} {ns : List Nat} {e x : Expr} {a : Ann}
    (ho : Occ w.ctx.prog A d Γ ns e a) (hpe : e.parts = [x]) (hb : e.bodyOp? = none)
    (hg : ¬ e.IsGiven) : ∃ ax, a.parts = [ax] ∧ Occ w.ctx.prog A d Γ ns x ax := by
  have hl := PlacedFramed.ann_parts infra H.setup ho
  rw [hpe] at hl
  obtain ⟨ax, hp⟩ := List.length_eq_one_iff.mp hl
  exact ⟨ax, hp, Occ.part ho (by rw [hpe, hp]; simp) hb hg⟩

/-! ## The forms -/

/-- `find`, for any predicate `R` that holds of every value that is not rigid. -/
theorem findP_ok (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {l c : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .find l c⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .find l c⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .find l c⟩ r Γ) ∧
    OutOKP R w A ⟨Φ, .find l c⟩ o := by
  have hbo : (Expr.find l c).bodyOp? = some (l, c) := rfl
  have hlr : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .find l c⟩ d Γ ns a → ReadConcl w A ⟨Φ, .find l c⟩ ⟨Φ, l⟩ Γ :=
    fun d Γ ns a hP => readConcl_operand H hP hbo (fun hfl => by simp [Place.Flows] at hfl)
  cases h with
  | @find _ _ _ ts rs' _ v hm hva hf =>
    have hr' : ∀ r ∈ rs', ∀ o', M r = some o' → OutOKP R w A r o' :=
      fun r hr1 o' hM => hr r (List.mem_cons_of_mem _ hr1) o' hM
    have hol := hr _ (by simp) _ hm
    have key : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
        PlaceTyW w.ctx.prog A ⟨Φ, .find l c⟩ d Γ ns a → ∀ E,
        Typed w.ctx.prog Γ l (.list E) → Typed w.ctx.prog (Γ.push (.elem E)) c (.elem .boolean) →
        (∀ r ∈ rs', ReadConcl w A ⟨Φ, .find l c⟩ r Γ) ∧
          ∀ v', o = .val v' → R v' → ValTyW w.ctx.prog A Φ v' (.elem E) 0 := by
      intro d Γ ns a hP E hl hc
      obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hbo
      obtain ⟨-, hts⟩ := seekOperand_elems (hol.mono hR) hva ⟨hal, hP.2⟩ hl
      have hF := finds_ok hf (by omega) hr' hts
      refine ⟨fun r hr1 => ?_, hF.2⟩
      rcases hF.1 r hr1 with ⟨t, j, hj, ht, rfl⟩ | hrd
      · obtain ⟨ab', hP'⟩ := placed_body H hP hbo hl hc (op := .find l c) (hts t ht) hj
        exact readConcl_elem hP' hc
      · exact readConcl_thunk hrd (fun _ h' => (elemTy_of_elem h').elim)
    refine ⟨fun d Γ ns a hP r hr1 => ?_, ?_⟩
    · rcases List.mem_cons.mp hr1 with rfl | hr1
      · exact hlr d Γ ns a hP
      · obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1
          (by simp [Expr.IsSizeOf])
        obtain ⟨T0, -, hP0⟩ := Typed.principal hT
        cases hP0 with
        | find hl hc => exact (key d Γ ns a hP _ hl hc).1 r hr1
    · refine outOKP_of fun v' hv' hrig d Γ ns a hP T0 hT0 => ?_
      cases hT0 with
      | find hl hc =>
        exact valTyW_len a.length ((key d Γ ns a hP _ hl hc).2 v' hv' hrig) (by simp [Ty.IsSeq])
  | findNone hm hn =>
    refine ⟨fun d Γ ns a hP r hr1 => ?_, fun v hv _ => (hn v hv).elim⟩
    simp only [List.mem_singleton] at hr1
    subst hr1
    exact hlr d Γ ns a hP

theorem find_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l c : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .find l c⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .find l c⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .find l c⟩ r Γ) ∧
    OutOK w A ⟨Φ, .find l c⟩ o :=
  findP_ok H (fun _ h => h) h hr

/-- `any` and `all`: the list and the conditions at its elements, which pass nothing on; the
outcome is a boolean or a violation. -/
theorem junc_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {x l c : Expr} {rs : List Place}
    {o : Outcome} (hx : x = .any l c ∨ x = .all l c) (hb : x.bodyOp? = some (l, c))
    (hfl : ∀ ρ, ¬ Place.Flows ⟨Φ, x⟩ ρ)
    (hrs : ∀ r ∈ rs, r = ⟨Φ, l⟩ ∨ ∃ ts v, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧
      r ∈ elementPlaces x Φ ts c)
    (ho : ∀ v, o = .val v → v.Rigid)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') (hl0 : ⟨Φ, l⟩ ∈ rs) :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, x⟩ r Γ) ∧
    OutOK w A ⟨Φ, x⟩ o := by
  refine ⟨fun d Γ ns a hP r hr1 => ?_, outOK_rigid ho⟩
  obtain ⟨al, ab, -, hal⟩ := occ_operand H hP.1 hb
  rcases hrs r hr1 with rfl | ⟨ts, v, hm, hva, hmem⟩
  · exact readConcl_noflow ⟨hal, hP.2⟩ (hfl _)
  · obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by
      rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
    obtain ⟨T0, -, hP0⟩ := Typed.principal hT
    have hlc : ∃ E, Typed w.ctx.prog Γ l (.list E) ∧
        Typed w.ctx.prog (Γ.push (.elem E)) c (.elem .boolean) := by
      rcases hx with rfl | rfl
      · cases hP0 with
        | any hl hc => exact ⟨_, hl, hc⟩
      · cases hP0 with
        | all hl hc => exact ⟨_, hl, hc⟩
    obtain ⟨E, hl, hc⟩ := hlc
    obtain ⟨-, hts⟩ := seekOperand_elems (hr _ hl0 _ hm) hva ⟨hal, hP.2⟩ hl
    obtain ⟨ab', hP'⟩ := placed_elementPlaces H hP hb hl hc hts hmem
    exact readConcl_noflow hP' (hfl _)

theorem any_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l c : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .any l c⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .any l c⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .any l c⟩ r Γ) ∧
    OutOK w A ⟨Φ, .any l c⟩ o := by
  have hfl : ∀ ρ, ¬ Place.Flows ⟨Φ, .any l c⟩ ρ := fun ρ h => by simp [Place.Flows] at h
  cases h with
  | any hm hva hg ho =>
    refine junc_ok H (Or.inl rfl) rfl hfl (fun r hr1 => ?_) (QuerySimStepList.junction_scalar ho) hr (by simp)
    rcases List.mem_cons.mp hr1 with rfl | hr1
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, hm, hva, seekGetJunction_sub hg r hr1⟩
  | anyNone hm hn =>
    refine junc_ok H (Or.inl rfl) rfl hfl (fun r hr1 => Or.inl (by simpa using hr1))
      (fun v hv => absurd hv (hn v)) hr (by simp)

theorem all_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l c : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .all l c⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .all l c⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .all l c⟩ r Γ) ∧
    OutOK w A ⟨Φ, .all l c⟩ o := by
  have hfl : ∀ ρ, ¬ Place.Flows ⟨Φ, .all l c⟩ ρ := fun ρ h => by simp [Place.Flows] at h
  cases h with
  | all hm hva hg ho =>
    refine junc_ok H (Or.inr rfl) rfl hfl (fun r hr1 => ?_) (QuerySimStepList.junction_scalar ho) hr (by simp)
    rcases List.mem_cons.mp hr1 with rfl | hr1
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, hm, hva, seekGetJunction_sub hg r hr1⟩
  | allNone hm hn =>
    refine junc_ok H (Or.inr rfl) rfl hfl (fun r hr1 => Or.inl (by simpa using hr1))
      (fun v hv => absurd hv (hn v)) hr (by simp)

/-- `first` and `last`: the list, which passes nothing on, and the reads of forcing an element; the
outcome is what an element forces to. -/
theorem pick_ok (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {x l : Expr} {rs : List Place}
    {o : Outcome} (hx : x = .first l ∨ x = .last l)
    (hcase : (rs = [⟨Φ, l⟩] ∧ ∀ v, o = .val v → ¬ R v) ∨
      ∃ v ts t rt, M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ t ∈ ts ∧
        rs = ⟨Φ, l⟩ :: rt ∧ Forces M t rt o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, x⟩ r Γ) ∧
    OutOKP R w A ⟨Φ, x⟩ o := by
  have hpe : x.parts = [l] := by rcases hx with rfl | rfl <;> rfl
  have hb : x.bodyOp? = none := by rcases hx with rfl | rfl <;> rfl
  have hg : ¬ x.IsGiven := by rcases hx with rfl | rfl <;> simp [Expr.IsGiven]
  have hnf : ¬ Place.Flows ⟨Φ, x⟩ ⟨Φ, l⟩ := by
    rcases hx with rfl | rfl <;> simp [Place.Flows]
  have hlE : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ T0, TypedP w.ctx.prog Γ x T0 →
        ∃ E al, T0 = .elem E ∧ PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns al ∧
          Typed w.ctx.prog Γ l (.list E) := by
    intro d Γ ns a hP T0 hP0
    obtain ⟨al, -, hal⟩ := occ_one H hP.1 hpe hb hg
    rcases hx with rfl | rfl
    · cases hP0 with
      | first hl => exact ⟨_, al, rfl, ⟨hal, hP.2⟩, hl⟩
    · cases hP0 with
      | last hl => exact ⟨_, al, rfl, ⟨hal, hP.2⟩, hl⟩
  have htyp : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∃ T0, TypedP w.ctx.prog Γ x T0 := by
    intro d Γ ns a hP
    obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by
      rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
    obtain ⟨T0, -, hP0⟩ := Typed.principal hT
    exact ⟨T0, hP0⟩
  rcases hcase with ⟨rfl, ho⟩ | ⟨v, ts, t, rt, hm, hva, ht, rfl, hf⟩
  · refine ⟨fun d Γ ns a hP r hr1 => ?_, fun v hv hRv => (ho v hv hRv).elim⟩
    simp only [List.mem_singleton] at hr1
    subst hr1
    obtain ⟨T0, hP0⟩ := htyp d Γ ns a hP
    obtain ⟨E, al, -, hPl, -⟩ := hlE d Γ ns a hP T0 hP0
    exact readConcl_noflow hPl hnf
  · have hol := hr _ (by simp) _ hm
    have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOKP R w A r o' :=
      fun r hr1 o' hM => hr r (List.mem_cons_of_mem _ hr1) o' hM
    refine ⟨fun d Γ ns a hP r hr1 => ?_, ?_⟩
    · obtain ⟨T0, hP0⟩ := htyp d Γ ns a hP
      obtain ⟨E, al, -, hPl, hl⟩ := hlE d Γ ns a hP T0 hP0
      rcases List.mem_cons.mp hr1 with rfl | hr1
      · exact readConcl_noflow hPl hnf
      · obtain ⟨-, hts⟩ := seekOperand_elems (hol.mono hR) hva hPl hl
        exact readConcl_thunk ((forces_ok hf hrt (hts t ht)).1 r hr1)
          (fun _ h' => (elemTy_of_elem h').elim)
    · refine outOKP_of fun v' hv' hrig d Γ ns a hP T0 hT0 => ?_
      obtain ⟨E, al, rfl, hPl, hl⟩ := hlE d Γ ns a hP T0 hT0
      obtain ⟨-, hts⟩ := seekOperand_elems (hol.mono hR) hva hPl hl
      exact valTyW_len a.length ((forces_ok hf hrt (hts t ht)).2 v' hv' hrig)
        (by simp [Ty.IsSeq])

/-- `first`, for any predicate `R` that holds of every value that is not rigid. -/
theorem firstP_ok (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .first l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .first l⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .first l⟩ r Γ) ∧
    OutOKP R w A ⟨Φ, .first l⟩ o := by
  cases h with
  | first hm hva hf => exact pick_ok H hR (Or.inl rfl) (Or.inr ⟨_, _, _, _, hm, hva, by simp, rfl, hf⟩) hr
  | firstEmpty hm hva =>
    exact pick_ok H hR (Or.inl rfl) (Or.inl ⟨rfl, fun v hv => absurd hv (raise_not_val _ _ _ _)⟩) hr
  | firstNone hm hn => exact pick_ok H hR (Or.inl rfl) (Or.inl ⟨rfl, fun v hv => absurd hv (hn v)⟩) hr

/-- `last`, for any predicate `R` that holds of every value that is not rigid. -/
theorem lastP_ok (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .last l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOKP R w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .last l⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .last l⟩ r Γ) ∧
    OutOKP R w A ⟨Φ, .last l⟩ o := by
  cases h with
  | last hm hva ht hf =>
    exact pick_ok H hR (Or.inr rfl)
      (Or.inr ⟨_, _, _, _, hm, hva, List.mem_of_getLast? ht, rfl, hf⟩) hr
  | lastEmpty hm hva =>
    exact pick_ok H hR (Or.inr rfl) (Or.inl ⟨rfl, fun v hv => absurd hv (raise_not_val _ _ _ _)⟩) hr
  | lastNone hm hn => exact pick_ok H hR (Or.inr rfl) (Or.inl ⟨rfl, fun v hv => absurd hv (hn v)⟩) hr

theorem first_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .first l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .first l⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .first l⟩ r Γ) ∧
    OutOK w A ⟨Φ, .first l⟩ o :=
  firstP_ok H (fun _ h => h) h hr

theorem last_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .last l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .last l⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .last l⟩ r Γ) ∧
    OutOK w A ⟨Φ, .last l⟩ o :=
  lastP_ok H (fun _ h => h) h hr

theorem top_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {l n : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .top l n⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .top l n⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, .top l n⟩ r Γ) ∧
    OutOK w A ⟨Φ, .top l n⟩ o := by
  have hpe : (Expr.top l n).parts = [l, n] := rfl
  have hb : (Expr.top l n).bodyOp? = none := rfl
  have hg : ¬ (Expr.top l n).IsGiven := by simp [Expr.IsGiven]
  cases h with
  | @top _ _ _ os _ hg' ho =>
    refine ⟨fun d Γ ns a hP r hr1 => ?_, ?_⟩
    · obtain ⟨al, an, -, hal, han⟩ := occ_two H hP.1 hpe hb hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
      rcases hr1 with rfl | rfl
      · refine readConcl_same ⟨hal, hP.2⟩ (fun _ T0 hT0 => ?_)
        cases hT0 with
        | top hl hc => exact ⟨_, hl, fun _ h' => h'⟩
      · obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1
          (by simp [Expr.IsSizeOf])
        obtain ⟨T0, -, hP0⟩ := Typed.principal hT
        cases hP0 with
        | top hl hc => exact readConcl_elem ⟨han, hP.2⟩ hc
    · refine outOK_of fun v hv hrig d Γ ns a hP T0 hT0 => ?_
      subst hv
      cases hT0 with
      | top hl hc =>
      obtain ⟨al, an, hap, hal, -⟩ := occ_two H hP.1 hpe hb hg
      have hlen : al.length ≤ a.length := occ_self H hP.1 al an hap
      cases hg' with
      | cons hm1 hr2 =>
      rename_i o₁ os'
      cases hr2 with
      | cons hm2 hr3 =>
      rename_i o₂ os''
      cases hr3
      rcases FSeek.strict_cases ho with ⟨S, hS, hvio⟩ | ⟨vs, hvs, hf⟩
      · cases hvio
      · cases o₁ with
        | violation _ _ => simp [Outcome.value?] at hvs
        | val v1 =>
          cases o₂ with
          | violation _ _ => simp [Outcome.value?] at hvs
          | val v2 =>
            simp [Outcome.value?] at hvs
            subst hvs
            obtain ⟨l', q, ts, k, hvs', hl', rfl⟩ := QuerySimStepStrict.topOut_inv hf
            simp only [List.cons.injEq, and_true] at hvs'
            obtain ⟨rfl, -⟩ := hvs'
            obtain ⟨hlt, hts⟩ := seekOperand_elems (hr _ (by simp) _ hm1) hl' ⟨hal, hP.2⟩ hl
            exact ValTyW.list ((List.length_take_le' _ _).trans (hlt.trans hlen))
              (fun t ht => hts t (List.mem_of_mem_take ht))

/-- The forms that seek in a list. -/
theorem stepOK_seek (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.seek e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  intro hr
  cases e with
  | find l c => exact find_ok H h hr
  | any l c => exact any_ok H h hr
  | all l c => exact all_ok H h hr
  | first l => exact first_ok H h hr
  | last l => exact last_ok H h hr
  | top l n => exact top_ok H h hr
  | _ => exact hf.elim

end TS

end QueryDepthW

end Lemma.Ir
