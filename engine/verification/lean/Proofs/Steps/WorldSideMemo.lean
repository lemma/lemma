module
public import Proofs.Steps.SizeFactor
public import Proofs.Steps.WitnessTyped
public import Proofs.Steps.PinnedKeyed
public import Proofs.Steps.WorldSideKeyed

/-! What a step of `search` of `astep.rs` needs of its memo of
witnesses (`WitMemo`), in a world of a plan (`Hyp`: the widening world and the accepting world).

- `apply_mayOut`: an application may only be the instance its rule makes.
- `listLike_witness_notPresent`: a witness that is a list or a table is of a place that may have no
  `present` source.
- `entryOk_witness`, `memoOk_witnesses`: every witness at an application is the instance its rule
  makes, and every list at a `given` is what its rule gives (`MemoOk`).
- `pendingOk_witnesses`: a memo of witnesses not of the mode `cond` holds `present` at a `given` with
  no argument, no fallback and no request value (`PendingOk`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo AbsStep Lemma.Link

variable {w : Late.World} {A : Annotations}

/-! ## Rigid witnesses -/

/-- **A rigid witness** is a value the place may have, of a place that may have no `present` source,
or a boolean of the mode `cond`. -/
theorem witness_rigid {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (c' : Ctx) (m : Mode) {v : Value}
    (ho : .val v ∈ witnesses c' ρ a.rep m) (hr : v.Rigid) :
    Late.MayOut w ρ (.val v) ∧ (¬ Late.MayBePresent w ρ ∨ (m = .cond ∧ ∃ x : Bool, v = .bool x)) := by
  obtain ⟨x, hx, -, hxe⟩ := witness_real h c' m ho
  rw [hxe v rfl] at hx
  refine ⟨hx, ?_⟩
  by_cases hp : Late.MayBePresent w ρ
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

/-- **A witness of the size of a unit** is a number greater than zero, but in the mode `cond`. -/
theorem witness_size (F : Family.FamWorld w A) {ρ : Place} (hg : Late.GoodP w A ρ) {a : ARec} (h : Late.ARec.Rep w ρ a) {m : Mode} (hm : m ≠ .cond)
    {Φ : Frame} {mm u : Nat} (hρ : ρ = ⟨Φ, .sizeOf mm u⟩) {v : Value}
    (ho : .val v ∈ witnesses w.ctx ρ a.rep m) : ∃ x, scaleFactor v = some x := by
  obtain ⟨x, hx, -, hxe⟩ := witness_real h w.ctx m ho
  rw [hxe v rfl] at hx
  subst hρ
  have hrig : v.Rigid := QuerySimGiven.mayOut_sizeOf_scalar (hx.sound F.sound) v rfl
  obtain ⟨-, hnp | ⟨hc, -⟩⟩ := witness_rigid h w.ctx m ho hrig
  swap
  · exact absurd hc hm
  exact pinned_size_factor F hg hx hnp

theorem witness_size_memo (F : Family.FamWorld w A) {R : Place → ARec} {m : Mode}
    {rs : List Place} {N : Memo} (hm : m ≠ .cond) (hW : WitMemo w.ctx R m rs N)
    (hdom : ∀ ρ x, N ρ = some x → ρ ∈ rs) (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ))
    (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ) : SizeInputsOk N := by
  intro Φ mm u v hv
  have mem := hdom _ _ hv
  exact witness_size F (hg _ mem) (hA _ mem) hm rfl (hW _ mem _ hv)

/-- The instance that the rule of an application makes. -/
def applyInst (Φ : Frame) (f n : Nat) (args : List (Nat × Expr)) : Instance :=
  .mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
    (args.map fun a => (a.1, Thunk.pending a.2 Φ))

/-- An application may only be the instance its rule makes, at any place (the induction). -/
theorem apply_mayOut_gen : ∀ {π : Place} {o : Outcome}, Late.MayOut w π o → ∀ f n args,
    π.expr = .apply f n args → o = .val (.inst (applyInst π.frame f n args))
  | _, _, .step hA _, f, n, args, he => by
    cases hA with
    | step hs _ _ =>
      cases hs <;> simp at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rfl
    | supplied => simp at he
    | openReads => simp at he
    | member => simp at he
    | head => simp at he
    | tail => simp at he
    | found => simp at he
    | keys hx => simp only at he; rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;> simp at he
  | _, _, .free h₁ hp _, f, n, args, he => by
    rw [apply_mayOut_gen h₁ f n args he] at hp
    exact absurd hp (val_notPresent _)
  | _, _, .split h₁ h₂ hne _, f, n, args, he => by
    have e1 := apply_mayOut_gen h₁ f n args he
    have e2 := apply_mayOut_gen h₂ f n args he
    exact absurd (e1.trans e2.symm) hne.1
  | _, _, .opened .., _, _, _, he => by simp at he
  | _, _, .unknown hel _, _, _, _, he => by
    obtain ⟨k, hk, -⟩ := hel
    rw [hk] at he
    cases he
  | _, _, .element .., _, _, _, he => by simp at he
  | _, _, .pick hx .., _, _, _, he => by simp only at he; simp [he, Expr.picksFrom?] at hx
  | _, _, .pickFree hx .., _, _, _, he => by simp only at he; simp [he, Expr.picksFrom?] at hx
  | _, _, .product .., _, _, _, he => by simp at he
  | _, _, .changing hb .., _, _, _, he => by simp only at he; simp [he, Expr.bodyOp?] at hb
  | _, _, .lateMember .., _, _, _, he => by simp at he

/-- **An application may only be the instance its rule makes**: no violation, no rigid value. -/
theorem apply_mayOut {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} {o : Outcome}
    (h : Late.MayOut w ⟨Φ, .apply f n args⟩ o) : o = .val (.inst (applyInst Φ f n args)) :=
  apply_mayOut_gen h f n args rfl

/-! ## Witnesses of lists and of pending places -/

/-- **A witness that is a list or a table is of a place that may have no `present` source**: a `top`
record holds no lists (`topLists`), and its other witnesses are violations, booleans, instances and
values that are no lists. -/
theorem listLike_witness_notPresent {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (c : Ctx) (m : Mode)
    {v : Value} (ho : .val v ∈ witnesses c ρ a.rep m) (hl : v.IsListLike) : ¬ Late.MayBePresent w ρ := by
  intro hp
  obtain ⟨p, hrep⟩ := h.top.mpr hp
  have hparts : .val v ∉ partOuts p := fun hv => by
    obtain ⟨v', hv', hk⟩ := partOuts_cases hv
    cases hv'
    rcases hk with ⟨j, rfl, -⟩ | hl' | ho'
    · obtain ⟨ts, hts⟩ := hl
      simp [Value.asList?] at hts
    · rw [h.topLists p hrep] at hl'
      simp at hl'
    · exact (h.otherKind v (by rw [hrep]; exact ho')).2.1 hl
  rw [hrep] at ho
  cases m with
  | values => exact hparts ho
  | pass =>
    simp only [witnesses, List.mem_cons] at ho
    rcases ho with ho | ho
    · simp [presentWitness, Ctx.raise] at ho
    · exact hparts ho
  | cond =>
    simp only [witnesses, List.mem_cons] at ho
    rcases ho with ho | ho | ho | ho
    · simp [presentWitness, Ctx.raise] at ho
    · cases ho
      exact bool_not_listLike true hl
    · cases ho
      exact bool_not_listLike false hl
    · exact hparts ho

/-- A value of a `given` with no argument, no fallback and no request value is rigid, or the list of
rows of `Supplied`: its rule gives only `present`. -/
theorem pendingGiven_val {Φ : Frame} {l : Nat} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = none) {v : Value}
    (h : Late.MayOut w ⟨Φ, .given l none⟩ (.val v)) : v.Rigid ∨ v.IsListLike := by
  generalize hq : Outcome.val v = q at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | givenBound hb' _ =>
        rw [hb] at hb'
        cases hb'
      | givenSupplied _ _ _ hr' _ =>
        rw [hr] at hr'
        cases hr'
      | givenPresent => exact absurd hq (Ne.symm (raise_not_val _ _ _ _))
    | supplied _ _ _ _ ho =>
      cases ho with
      | shape => exact absurd hq (Ne.symm (raise_not_val _ _ _ _))
      | rows =>
        cases hq
        exact Or.inr ⟨_, rfl⟩
    | openReads => exact absurd hq (Ne.symm (raise_not_val _ _ _ _))
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | free _ _ hv => exact Or.inl (hv v hq.symm)
  | split _ _ _ hv => exact Or.inl (hv v hq.symm)
  | opened _ _ _ _ hv => exact Or.inl (hv v hq.symm)
  | unknown _ hv => exact Or.inl (hv v hq.symm)
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- A `given` with no argument, no fallback and no request value may have a `present` source: its
rule gives `present`. -/
theorem pendingGiven_present {Φ : Frame} {l : Nat} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = none) :
    Late.MayBePresent w ⟨Φ, .given l none⟩ :=
  ⟨_, Late.MayOut.step (M := fun _ => none)
    (Late.AStep.step (Step.givenPresent hb hr) (fun ⟨k, hk, _⟩ => by cases hk)
      (fun l' b' hb' => by simp [Expr.bodyOp?] at hb')) (none_reads _),
    Outcome.raise_present_hasPresent _ _⟩

/-! ## `EntryOk` and `MemoOk` -/

/-- **A witness is an entry that its rule gives** (`EntryOk`), in any mode: at an application the
instance its rule makes (an application may be nothing else), and a list at a `given` is of a place
that may have no `present` source, so its rule gives it (`AStep.step`; `AStep.supplied` makes the place
`present`). -/
theorem entryOk_witness (T : w.Tops) {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (m : Mode) {o : Outcome}
    (ho : o ∈ witnesses w.ctx ρ a.rep m) : Lemma.Link.EntryOk w.ctx ρ o := by
  obtain ⟨x, hx, hcov, hxe⟩ := witness_real h w.ctx m ho
  obtain ⟨Φ, e⟩ := ρ
  constructor
  · intro f n args he
    simp only at he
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
    exact ⟨fun _ => none, [], Step.apply⟩
  · intro l fb ts he hot
    simp only at he
    subst he hot
    have hxo := hxe _ rfl
    subst hxo
    have hnp := listLike_witness_notPresent h w.ctx m ho ⟨ts, rfl⟩
    rcases classify T hx with hp | ⟨M, rs, hA, -⟩
    · exact absurd hp hnp
    generalize hq : Outcome.val (Value.list ts) = q at hA
    cases hA with
    | step hs _ _ =>
      subst hq
      exact ⟨_, _, hs⟩
    | supplied hb hD hm hs _ =>
      exact absurd (present_of fun _ hv => Late.MayOut.opened hb hD hm hs hv) hnp
    | openReads => exact absurd hq (Ne.symm (raise_not_val _ _ _ _))
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

/-- **The memo of witnesses is a memo of a rule** (`MemoOk`): one entry per place (the Rust memo keeps
one, `hnd`), each a witness of the exact record of its place. -/
theorem memoOk_witnesses (T : w.Tops) {R : Place → ARec} {m : Mode} {rs : List Place} {ws : List Entry}
    (hnd : (ws.map (·.place)).Nodup) (hW : WitMemo w.ctx R m rs (Memo.ofEntries ws))
    (hdom : ∀ ρ x, Memo.ofEntries ws ρ = some x → ρ ∈ rs) (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) :
    Lemma.Link.MemoOk w.ctx ws := by
  refine ⟨hnd, fun e he => ?_⟩
  have hM := Memo.ofEntries_of_mem hnd he
  have hρ := hdom _ _ hM
  exact entryOk_witness T (hA _ hρ) m (hW _ hρ _ hM)

/-! ## `PendingOk` -/

/-- **A memo of witnesses not of the mode `cond` holds `present` at a pending `given`**
(`PendingOk`): such a place may have a `present` source, so its record is `top`, whose witnesses are
`present` (the mode `pass`) and values of parts, of which a pending `given` has none (its values are
rigid or lists, and a `top` record holds no lists). In the mode `cond` the witness `true` of a
boolean `given` is not `present`, so the statement needs `m ≠ .cond`. -/
theorem pendingOk_witnesses {R : Place → ARec} {m : Mode} {rs : List Place} {M : Memo}
    (hm : m ≠ .cond) (hW : WitMemo w.ctx R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) : Lemma.Link.PendingGivenOk w.ctx M := by
  intro Φ l o hM hb hr
  have hρ := hdom _ _ hM
  have h := hA _ hρ
  have ho := hW _ hρ _ hM
  obtain ⟨p, hrep⟩ := h.top.mpr (pendingGiven_present hb hr)
  have hparts : o ∉ partOuts p := fun hv => by
    obtain ⟨v, rfl, hk⟩ := partOuts_cases hv
    obtain ⟨y, hy, -, hye⟩ := witness_real h w.ctx m ho
    rw [hye v rfl] at hy
    have hv := pendingGiven_val hb hr hy
    rcases hk with ⟨j, rfl, -⟩ | hl' | ho'
    · rcases hv with hv | ⟨ts, hts⟩
      · exact rigid_not_inst hv j rfl
      · simp [Value.asList?] at hts
    · rw [h.topLists p hrep] at hl'
      simp at hl'
    · obtain ⟨h1, h2, -⟩ := h.otherKind v (by rw [hrep]; exact ho')
      rcases hv with hv | hv
      · exact h1 hv
      · exact h2 hv
  rw [hrep] at ho
  cases m with
  | cond => exact absurd rfl hm
  | values => exact absurd ho hparts
  | pass =>
    simp only [witnesses, List.mem_cons] at ho
    rcases ho with rfl | ho
    · rfl
    · exact absurd ho hparts

/-! ## `StepSide` -/

/-- The field `cost` of `StepSide`: the distinct places that the rule reads, and the elements of what
a rule that goes through them gives, have the room of a step. `rule_room` of `machine.rs` checks
it before `search` steps a rule, so it is a premise of `stepSide_witnesses`. -/
def SideCost (c : Ctx) (M : Memo) (π : Place) : Prop :=
  ∀ rs o, Step c M π rs o → rs.dedup.length ≤ Aeneas.Std.Usize.max / 64 ∧
    (π.expr.GivesRows → o.listLen ≤ Aeneas.Std.Usize.max / 64)

/-- The field `keyedRaw` of `StepSide`: the outcomes that a `unique` or an `index` reads, each as
often as it is read, have room. `step_room` of the reads of the keys in `lists.rs` checks it before
`search` steps the rule, so it is a premise of `stepSide_witnesses`. -/
def SideRaw (c : Ctx) (M : Memo) (π : Place) : Prop :=
  ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ v ts rs os,
    M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts → Keys c M ts rs os →
    os.length ≤ Aeneas.Std.Usize.max / 8

/-- Only `unique` and `index` have the premise `SideRaw`. -/
theorem sideRaw_of_ne {c : Ctx} {M : Memo} {π : Place}
    (h : ∀ le, π.expr ≠ .unique le ∧ π.expr ≠ .index le) : SideRaw c M π :=
  fun le hx => False.elim (hx.elim (h le).1 (h le).2)

/-- The places that `search` of `astep.rs` steps in the mode `m`: the mode `cond` is only for
`and`, `or` and `choose`. -/
def SearchStep (m : Mode) (π : Place) : Prop :=
  m = .cond → (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨ ∃ d bs ty, π.expr = .choose d bs ty

/-- **`StepSide` of a memo of witnesses** at a good place that `search` steps (`SearchStep`), in a
world of a plan: every field but `cost` and `keyedRaw`, which are the premises `hcost` (`SideCost`)
and `hraw` (`SideRaw`). The memo is one
of witnesses of the exact records `R` of good places `rs` that it is at. -/
theorem stepSide_witnesses (F : Family.FamWorld w A) (hR : Lemma.Link.StepInput w.ctx)
    {R : Place → ARec} {m : Mode} {rs : List Place} {M : Memo}
    (hW : WitMemo w.ctx R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ)
    {π : Place} (hgπ : Late.GoodP w A π) (hst : SearchStep m π)
    (hcost : SideCost w.ctx M π) (hraw : SideRaw w.ctx M π) : Lemma.Link.StepSide w.ctx M π := by
  obtain ⟨d, Γ, a, hP⟩ := Family.good_placeTyW hgπ
  have hM : ∀ e, π.expr = e → (∀ os, e ≠ .and os ∧ e ≠ .or os) → (∀ d bs ty, e ≠ .choose d bs ty) →
      MemoTyW w.ctx.prog A M := by
    intro e he hj hc
    refine memoTyW_witnesses_of_ne_cond F w.ctx (fun hm => ?_) hW hdom hA hg
    rcases hst hm with ⟨os, h | h⟩ | ⟨d, bs, ty, h⟩
    · exact (hj os).1 (he ▸ h)
    · exact (hj os).2 (he ▸ h)
    · exact hc d bs ty (he ▸ h)
  have hlit : LitMemo M := litMemo_witnesses w.ctx hW hdom hA
  obtain ⟨Φ, x⟩ := π
  refine
    { cost := hcost
      positions := fun _ _ _ _ => side_positions hR hP
      unitFits := ?_
      unitSizes := ?_
      prim := ?_
      sum := ?_
      product := ?_
      sort := ?_
      keyedTable := ?_
      keyedRaw := hraw
      keyedRangeLast := ?_
      lookupDistinct := ?_
      lookupRangeLast := ?_
      pending := ?_
      unitFactors := ?_ }
  · intro fl hx
    simp only at hx
    subst hx
    exact side_unitFits F.hyp hP
  · intro fl os hx hgs
    simp only at hx hgs
    subst hx
    exact side_unitSizes F.hyp (hM _ rfl (by simp) (by simp)) hP hgs
  · intro op xs hx os vals hgs hvals
    simp only at hx hgs ⊢
    subst hx
    exact side_prim F.hyp (hM _ rfl (by simp) (by simp)) hlit hP hgs hvals
  · intro l b ty hx
    simp only at hx ⊢
    subst hx
    exact side_sum F.hyp (hM _ rfl (by simp) (by simp)) hP
  · intro l b hx
    simp only at hx ⊢
    subst hx
    exact side_product F.hyp (hM _ rfl (by simp) (by simp)) hP
  · intro l k dir hx
    simp only at hx ⊢
    subst hx
    exact side_sort F.hyp (hM _ rfl (by simp) (by simp)) hP
  · intro le _ rl hm
    have hρ := hdom _ _ hm
    have ho := hW _ hρ _ hm
    obtain ⟨y, hy, -, hye⟩ := witness_real (hA _ hρ) w.ctx m ho
    rw [hye _ rfl] at hy
    exact (pinned_keyed F _ (hg _ hρ) _ hy
      (listLike_witness_notPresent (hA _ hρ) w.ctx m ho ⟨_, rfl⟩) rl rfl).2
  · intro le hx
    simp only at hx ⊢
    exact side_keyedRangeLast F.hyp
      (hM _ rfl (by rcases hx with rfl | rfl <;> simp) (by rcases hx with rfl | rfl <;> simp)) hx hP
  · intro xt xks hx
    simp only at hx ⊢
    subst hx
    exact side_lookupDistinct F.hyp (hM _ rfl (by simp) (by simp)) hP
  · intro xt xks hx rows hm r hr
    simp only at hm
    have hρ := hdom _ _ hm
    have ho := hW _ hρ _ hm
    obtain ⟨y, hy, -, hye⟩ := witness_real (hA _ hρ) w.ctx m ho
    rw [hye _ rfl] at hy
    exact (pinned_keyed F _ (hg _ hρ) _ hy
      (listLike_witness_notPresent (hA _ hρ) w.ctx m ho ⟨_, rfl⟩) rows rfl).1 r hr
  · intro l fb hx
    simp only at hx
    subst hx
    have ne : m ≠ .cond := by
      intro hm
      rcases hst hm with ⟨os, h | h⟩ | ⟨d, bs, ty, h⟩ <;> cases h
    exact ⟨pendingOk_witnesses ne hW hdom hA,witness_size_memo F ne hW hdom hA hg⟩
  · intro fs hx
    simp only at hx
    subst hx
    refine witness_size_memo F (fun hm => ?_) hW hdom hA hg
    rcases hst hm with ⟨os, h | h⟩ | ⟨d, bs, ty, h⟩ <;> cases h

/-! ## `StepAt` and `StepCursor` for a step of `search` -/

/-- **A step of `search` over a memo of witnesses has the memo and the side that `StepAt` and
`StepCursor` need**: `StepEnv` (its `MemoOk` by `memoOk_witnesses`, `Setup` of the world by `Hyp`)
and `StepSide` (`stepSide_witnesses`, `cost` the premise `hcost`). The Rust facts are the premises
of the first two lines: the context and the heap, and the Rust memo `memo` stands for the entries
`ws`, one per place (`hnd`). -/
theorem witnesses_stepReady (F : Family.FamWorld w A) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {ws : List Entry}
    (hC : Lemma.Link.CtxRep ctx heap w.ctx) (hWf : Lemma.Link.WfCtx ctx heap)
    (hR : Lemma.Link.StepInput w.ctx) (hδ : w.ctx.δ = Lemma.Proofs.δRust)
    (hE : Lemma.Link.MemoEntriesRep ctx.program.exprs.nodes.val heap memo ws)
    (hroom : Lemma.Link.HeapStepRoom heap) (hsmall : Lemma.Link.CellsSmall heap)
    (hnd : (ws.map (·.place)).Nodup)
    {R : Place → ARec} {m : Mode} {rs : List Place}
    (hW : WitMemo w.ctx R m rs (Memo.ofEntries ws))
    (hdom : ∀ ρ x, Memo.ofEntries ws ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ)
    {π : Place} (hgπ : Late.GoodP w A π) (hst : SearchStep m π)
    (hcost : SideCost w.ctx (Memo.ofEntries ws) π)
    (hraw : SideRaw w.ctx (Memo.ofEntries ws) π) :
    Lemma.Link.StepEnv ctx heap w.ctx memo ws ∧
      Lemma.Link.StepSide w.ctx (Memo.ofEntries ws) π :=
  ⟨⟨hC, hWf, hR, hδ, hann ▸ F.hyp.setup, hE, memoOk_witnesses F.tops hnd hW hdom hA, hroom, hsmall⟩,
    stepSide_witnesses F hR hW hdom hA hg hgπ hst hcost hraw⟩

open Aeneas.Std in
/-- **The cursor of a step of `search`**: from `StepCursor`, a rule stepped over a memo of witnesses
with a cursor of `CursorFrom` gives what it gives with the cursor `0`. -/
theorem witnesses_cursor (hSC : Lemma.Link.StepCursor) (F : Family.FamWorld w A) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {ws : List Entry}
    (hC : Lemma.Link.CtxRep ctx heap w.ctx) (hWf : Lemma.Link.WfCtx ctx heap)
    (hR : Lemma.Link.StepInput w.ctx) (hδ : w.ctx.δ = Lemma.Proofs.δRust)
    (hE : Lemma.Link.MemoEntriesRep ctx.program.exprs.nodes.val heap memo ws)
    (hroom : Lemma.Link.HeapStepRoom heap) (hsmall : Lemma.Link.CellsSmall heap)
    (hnd : (ws.map (·.place)).Nodup)
    {R : Place → ARec} {m : Mode} {rs : List Place}
    (hW : WitMemo w.ctx R m rs (Memo.ofEntries ws))
    (hdom : ∀ ρ x, Memo.ofEntries ws ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ)
    {place : eval.outcome.Place} {π : Place} {k : Usize}
    (hp : Lemma.Link.PlaceRep ctx.program.exprs.nodes.val heap place π)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hgπ : Late.GoodP w A π) (hst : SearchStep m π)
    (hcost : SideCost w.ctx (Memo.ofEntries ws) π)
    (hraw : SideRaw w.ctx (Memo.ofEntries ws) π)
    (hk : Lemma.Link.CursorFrom ctx w.ctx place heap memo k) :
    eval.steps.step ctx heap memo place k = eval.steps.step ctx heap memo place 0#usize := by
  obtain ⟨hEnv, hSide⟩ := witnesses_stepReady F hann hC hWf hR hδ hE hroom hsmall hnd hW hdom hA hg
    hgπ hst hcost hraw
  exact hSC ctx heap w.ctx memo ws place π k hEnv hp hfits hx hSide hk

end Lemma.Ir.QueryDepthW.TS
