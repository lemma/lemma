module
public import Proofs.Query.RustSearchTotalExt
public import Proofs.Steps.WitnessTyped
public import Proofs.QueryAbsStepSup

/-! Part C7a of goal 5 (`SearchTotal`), the memo of witnesses: a memo of witnesses of exact records
of good places (the memo of a node of the search) is what the step over its extension needs
(`NodeOk`, typed values, booleans at the conditions of `choose`), and so a place that `search` steps
has a step over an extension of it, of bounded dimension (`witnesses_ext_step`).

The walk to an instance at a path asks of a list of rows that every outcome its place may have is
what its rule gives (`RowsFixed`): the widening world has it (`rows_pinned`), and the accepting world
has no request value. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo AbsStep Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Rigid witnesses -/

/-- **A rigid witness** is a value the place may have, of a place that may have no `present` source,
or a boolean of the mode `cond`. -/
theorem witness_rigid {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (c' : Ctx) (m : Mode) {v : Value}
    (ho : .val v ∈ witnesses c' ρ a.rep m) (hr : v.Rigid) :
    MayOut w ρ (.val v) ∧ (¬ MayBePresent w ρ ∨ (m = .cond ∧ ∃ x : Bool, v = .bool x)) := by
  obtain ⟨x, hx, -, hxe⟩ := witness_real h c' m ho
  rw [hxe v rfl] at hx
  refine ⟨hx, ?_⟩
  by_cases hp : MayBePresent w ρ
  swap
  · exact Or.inl hp
  obtain ⟨p, hrep⟩ := h.top.mpr hp
  have hparts : .val v ∉ partOuts p := fun hv => by
    obtain ⟨v', hv', hk⟩ := partOuts_cases hv
    cases hv'
    rcases hk with ⟨j, rfl, -⟩ | hl | ho'
    · exact rigid_not_inst hr j rfl
    · exact Decide.listLike_not_rigid (h.listsLike v (by rw [hrep]; exact hl)) hr
    · exact (h.otherKind v (by rw [hrep]; exact ho')).1 hr
  rw [hrep] at ho
  cases m with
  | values => exact absurd ho hparts
  | pass =>
    simp only [witnesses, List.mem_cons] at ho
    rcases ho with ho | ho
    · simp [presentWitness, Ctx.raise] at ho
    · exact absurd ho hparts
  | cond =>
    simp only [witnesses, List.mem_cons] at ho
    rcases ho with ho | ho | ho | ho
    · simp [presentWitness, Ctx.raise] at ho
    · cases ho; exact Or.inr ⟨rfl, _, rfl⟩
    · cases ho; exact Or.inr ⟨rfl, _, rfl⟩
    · exact absurd ho hparts

/-! ## Sizes -/

theorem sizeOut_pos {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (ho : sizeOut c Φ m u oe = some (.val v)) : ∃ q, numOf v = some q ∧ 0 < q := by
  cases oe with
  | violation => simp [sizeOut] at ho
  | val v' =>
    simp only [sizeOut] at ho
    split at ho
    · rename_i q hq
      split_ifs at ho with hle
      · simp [Ctx.raise] at ho
      · cases ho
        exact ⟨q, hq, lt_of_not_ge hle⟩
    · cases ho

/-- **A witness of the size of a unit** is a number greater than zero, but in the mode `cond`. -/
theorem witness_size {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) {m : Mode} (hm : m ≠ .cond)
    {Φ : Frame} {mm u : Nat} (hρ : ρ = ⟨Φ, .sizeOf mm u⟩) {v : Value}
    (ho : .val v ∈ witnesses w.ctx ρ a.rep m) : ∃ q, numOf v = some q ∧ 0 < q := by
  obtain ⟨x, hx, -, hxe⟩ := witness_real h w.ctx m ho
  rw [hxe v rfl] at hx
  subst hρ
  have hrig : v.Rigid := QuerySimGiven.mayOut_sizeOf_scalar hx v rfl
  obtain ⟨-, hnp | ⟨hc, -⟩⟩ := witness_rigid h w.ctx m ho hrig
  swap
  · exact absurd hc hm
  rcases classify hx with hp | ⟨M, rs, hA, -⟩
  · exact absurd hp hnp
  cases hA with
  | step hs _ _ _ =>
    cases hs with
    | sizeOf _ _ _ _ ho' => exact sizeOut_pos ho'
  | keys hx' => rcases hx' with ⟨hx', -⟩ | ⟨hx', -⟩ <;> cases hx'

/-! ## Bounded dimension, booleans -/

/-- **A witness at a good place that is no size is of bounded dimension.** -/
theorem witness_dim (H : Hyp w A L) {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (hg : GoodP w A ρ)
    (hs : ¬ ρ.expr.IsSizeOf) (m : Mode) {v : Value} (ho : .val v ∈ witnesses w.ctx ρ a.rep m) :
    v.DimBounded := by
  by_cases hr : v.Rigid
  · obtain ⟨hx, hnp | ⟨-, b, rfl⟩⟩ := witness_rigid h w.ctx m ho hr
    · obtain ⟨d, Γ, ns, a', hP⟩ := Family.good_placeTyW hg
      exact dim_of_outAll H (pinned_typed H ρ hg v hx hnp) hP hs
    · simp [Value.DimBounded]
  · exact dim_of_not_rigid hr

/-- **A witness at a good place of the type boolean is a boolean**, in every mode. -/
theorem witness_bool (H : Hyp w A L) {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (hg : GoodP w A ρ)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a' : Ann} (hP : PlaceTyW w.ctx.prog A ρ d Γ ns a')
    (hT : Typed w.ctx.prog Γ ρ.expr (.elem .boolean)) (m : Mode) {v : Value}
    (ho : .val v ∈ witnesses w.ctx ρ a.rep m) : ∃ x : Bool, v = .bool x := by
  have hb : ∀ v, OutAll w A ρ v → ∃ x : Bool, v = .bool x := by
    intro v hv
    have h' := valTyW_ofElem (hv d Γ ns a' hP _ hT) (by simp [Elem.NoInstance])
    cases v <;> simp [Value.OfElem] at h'
    exact ⟨_, rfl⟩
  by_cases hr : v.Rigid
  · obtain ⟨hx, hnp | ⟨-, hb'⟩⟩ := witness_rigid h w.ctx m ho hr
    · exact hb v (pinned_typed H ρ hg v hx hnp)
    · exact hb'
  · obtain ⟨x, hx, -, hxe⟩ := witness_real h w.ctx m ho
    rw [hxe v rfl] at hx
    exact hb v (outAll_of_not_rigid H hx hr)

/-! ## The walk -/

/-- The list of rows of a `given` that the request gives rows: every outcome the place may have is
what its rule gives from every memo, reading nothing. -/
def RowsFixed (w : World) : Prop :=
  ∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (o : Outcome), MayOut w ⟨Φ, .given l fb⟩ o →
    Φ.instance.argument l = none →
    (∃ k, w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows k)) →
    (∃ (D : Definition) (m : MemberDecl), w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.expr = .given l fb ∧ ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
    ∀ M, Step w.ctx M ⟨Φ, .given l fb⟩ [] o

/-- **The widening world fixes the rows** (`rows_pinned`). -/
theorem rowsFixed_widening {c : Ctx} (hS : Setup c A L) (Ch : Place → Prop) :
    RowsFixed (c.wideningCh A L Ch) := by
  rintro Φ l fb o hmay hb ⟨k, hk⟩ ⟨D, m, hD, hm, -, dd, hT⟩ M
  have ho := rows_pinned (Ch := Ch) hS hb hk hD hm hT hmay fb rfl
  subst ho
  rcases hT with hT | hT
  · exact Step.givenSupplied hb hD hm hk (hT ▸ ReadsSup.rowsInst (dd := dd) rfl)
  · exact Step.givenSupplied hb hD hm hk (hT ▸ ReadsSup.rowsRow (dd := dd))

/-- **The accepting world has no rows to fix**: its request supplies nothing. -/
theorem rowsFixed_accepting {c : Ctx} (Ch : Place → Prop) : RowsFixed (c.acceptingCh A L Ch) := by
  rintro Φ l fb o - - ⟨k, hk⟩
  cases hk

/-- The rule of a list of rows of a type of rows gives a value. -/
theorem rows_step_val {c : Ctx} {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {rs : List Place}
    {o : Outcome} {D : Definition} {mm : MemberDecl} (hb : Φ.instance.argument l = none)
    (hrows : ∃ k, c.req (Φ.instance.path ++ [.label l]) = some (.rows k))
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hmm : D.member l = some mm)
    (hT : ∃ dd, mm.ty = .list (.inst {dd}) ∨ mm.ty = .list (.row dd))
    (hs : Step c M ⟨Φ, .given l fb⟩ rs o) : ∃ v, o = .val v := by
  obtain ⟨dd, hT'⟩ := hT
  obtain ⟨k, hk⟩ := hrows
  cases hs with
  | givenBound hb' => rw [hb] at hb'; cases hb'
  | givenSupplied _ hD' hm' hr' hsup =>
    rw [hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    rw [hk] at hr'
    cases hr'
    rcases hT' with hT' | hT' <;> rw [hT'] at hsup
    · cases hsup with
      | wrong hw => exact absurd Shape.rowsInst hw
      | rowsInst => exact ⟨_, rfl⟩
    · cases hsup with
      | wrong hw => exact absurd Shape.rowsRow hw
      | rowsRow => exact ⟨_, rfl⟩
  | givenFallback _ hr' => rw [hk] at hr'; cases hr'
  | givenPresent _ hr' => rw [hk] at hr'; cases hr'

/-- **A memo of witnesses not of the mode `cond` holds at the places of the walk what their rules
give** (`WalkN`): an application its instance (`apply_mayOut`), a `given` with no request value and
no fallback `present` (`pendingOk_witnesses`), and a list of rows its rows (`RowsFixed`). -/
theorem witnesses_walk (hRF : RowsFixed w) {R : Place → ARec} {m : Mode} {rs : List Place}
    {N : Memo} (hm : m ≠ .cond) (hW : WitMemo w.ctx R m rs N) (hdom : ∀ ρ x, N ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ)) : WalkN w.ctx N := by
  intro ρ o hN hwp M
  have hρ := hdom _ _ hN
  have h := hA _ hρ
  have ho := hW _ hρ _ hN
  obtain ⟨x, hx, hcov, hxe⟩ := witness_real h w.ctx m ho
  obtain ⟨Φ, e⟩ := ρ
  rcases hwp with ⟨f, n, args, he⟩ | ⟨l, fb, he, hb, hr, hmem⟩
  · simp only at he
    subst he
    have hx' := apply_mayOut hx
    have hox : o = x := by
      cases hcov with
      | same => rfl
      | present _ hp =>
        obtain ⟨p, hrep⟩ := witness_top_of_present ho hp
        obtain ⟨y, hy, hyp⟩ := h.top.mp ⟨p, hrep⟩
        rw [apply_mayOut hy] at hyp
        exact absurd hyp (val_notPresent _)
      | final hxn => exact absurd hx' (hxn _)
    rw [hox, hx']
    exact Step.apply
  · simp only at he hb hr hmem
    subst he
    rcases hr with hrows | ⟨hr, rfl⟩
    · obtain ⟨D, mm, hD, hmm, hme, hT⟩ := hmem
      have hfix := hRF Φ l fb x hx hb hrows ⟨D, mm, hD, hmm, hme, hT hrows⟩
      have hval : ∀ p, MayOut w ⟨Φ, .given l fb⟩ p → ∃ v, p = .val v := fun p hp =>
        rows_step_val hb hrows hD hmm (hT hrows)
          (hRF Φ l fb p hp hb hrows ⟨D, mm, hD, hmm, hme, hT hrows⟩ (fun _ => none))
      have hox : o = x := by
        cases hcov with
        | same => rfl
        | present _ hp =>
          obtain ⟨p, hrep⟩ := witness_top_of_present ho hp
          obtain ⟨y, hy, hyp⟩ := h.top.mp ⟨p, hrep⟩
          obtain ⟨v, rfl⟩ := hval y hy
          exact absurd hyp (val_notPresent _)
        | final hxn =>
          obtain ⟨v, rfl⟩ := hval x hx
          exact absurd rfl (hxn v)
      rw [hox]
      exact hfix M
    · have hpend := pendingOk_witnesses hm hW hdom hA Φ l o hN hb hr
      subst hpend
      exact Step.givenPresent hb hr

end Lemma.Ir.QueryDepthW.TS

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo AbsStep Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The step over the extension of a memo of witnesses -/

/-- **A place that `search` steps has a step over the extension of a memo of witnesses**, of bounded
dimension: the memo is of witnesses of exact records (`hA`) of good places (`hg`) it is at (`hdom`),
in the mode `m` of the place (`hst`: `cond` only for `and`, `or` and `choose`). The place is good,
no unknown element, of the families `search` steps; a size of a unit is in the frame of sizes of
an instance whose table has the unit (`hsize`). -/
theorem witnesses_ext_step (H : Hyp w A L) (hRF : RowsFixed w) {R : Place → ARec} {m : Mode}
    {rs : List Place} {N : Memo} (hW : WitMemo w.ctx R m rs N)
    (hdom : ∀ ρ x, N ρ = some x → ρ ∈ rs) (hA : ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ rs, GoodP w A ρ) {π : Place} (hgπ : GoodP w A π) (hel : ¬ π.IsElement)
    (hfam : Searched π.expr ∨ Folded π.expr)
    (hst : m = .cond → (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨
      ∃ d bs ty, π.expr = .choose d bs ty)
    (hsize : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e) :
    ∃ rs' o, Step w.ctx (extend w.ctx N) π rs' o ∧ o.DimBounded := by
  obtain ⟨d, Γ, ns, a, hP⟩ := Family.good_placeTyW hgπ
  have hdimN : DimMemo N := fun ρ v hv hs =>
    witness_dim H (hA ρ (hdom _ _ hv)) (hg ρ (hdom _ _ hv)) hs m (hW ρ (hdom _ _ hv) _ hv)
  obtain ⟨Φ, e⟩ := π
  by_cases hj : (∃ es, e = .and es) ∨ ∃ es, e = .or es
  · exact ext_step_andOr hj
  by_cases hc : ∃ dd bs ty, e = .choose dd bs ty
  · obtain ⟨dd, bs, ty, rfl⟩ := hc
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | choose htd hcd hbb hw =>
    refine ext_step_choose H hdimN hP fun b hb v hv => ?_
    have hρ := hdom _ _ hv
    have hp : b.1 ∈ (Expr.choose dd bs ty).parts := by
      simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨b, hb, Or.inl rfl⟩
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven]) hp
    exact witness_bool H (hA _ hρ) (hg _ hρ) (a' := pa) ⟨hpa, hP.2⟩ (hcd b hb) m (hW _ hρ _ hv)
  have hm : m ≠ .cond := by
    intro hm
    rcases hst hm with ⟨os, h | h⟩ | ⟨dd, bs, ty, h⟩
    · exact hj (Or.inl ⟨os, h⟩)
    · exact hj (Or.inr ⟨os, h⟩)
    · exact hc ⟨dd, bs, ty, h⟩
  have hty : ∀ ρ v, N ρ = some (.val v) → OutAll w A ρ v :=
    memoTyW_witnesses_of_ne_cond H w.ctx hm hW hdom hA hg
  have hN : NodeOk w.ctx N :=
    { dim := hdimN
      lit := litMemo_witnesses w.ctx hW hdom hA
      size := fun Φ' mm u v hv => witness_size (hA _ (hdom _ _ hv)) hm rfl (hW _ (hdom _ _ hv) _ hv)
      walk := witnesses_walk hRF hm hW hdom hA }
  by_cases hs : e.IsSizeOf
  · obtain ⟨mm, u, rfl⟩ : ∃ mm u, e = .sizeOf mm u := by
      cases e <;> first | exact ⟨_, _, rfl⟩ | exact hs.elim
    obtain ⟨hΦ, hsz⟩ := hsize mm u rfl
    simp only at hΦ hsz
    have hj' := (frameW_inv hP.2).2.1
    obtain ⟨rs', o, h, hd⟩ := ext_step_sizeOf H hN hty hj' hsz
    rw [← hΦ] at h
    exact ⟨rs', o, h, hd⟩
  · exact ext_step H hN hty hP hel hfam (fun dd bs ty h => hc ⟨dd, bs, ty, h⟩) hs

end Lemma.Ir.QueryDepthW.TS
