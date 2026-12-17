module

public import Proofs.QueryOutcomeProgressShift
public import Proofs.QueryOutcomeProgress
public import Proofs.QueryOutcomeProgressGood
public import Proofs.Steps.WorldSideMemo

/-! **`TypedPrefix` from three named facts of the world**
(`typedPrefix_of`).

A read `σ` of the rule of a reached place after outcomes of the world (`ReadsAfter`) is also read
after outcomes that the completion can take (`TypedOut`): every outcome of the prefix that is not
one is changed for the violation `present` of its place (`fixMemo`), which is one
(`canon_typedOut`: the place may have a `present` source), and the rule reads the same places over
the changed memo (`OutcomeShift.step_shift`), because no outcome it reads on past is changed:

- an instance is `TypedOut` (`inst_typedOut`): it is no rigid value, so typed (`mayOut_ok`), no
  size, and at a place of the walk the instance of the application (`apply_mayOut`);
- a list is `TypedOut` at a place that is no `given` with no fallback and no request value
  (`list_typedOut`), and there `Shift` lets it change: the rule reads on past a list only at the
  list operand of a list operator (no `given`: `PartsNotGiven`) and on the walk to an instance at a
  path the request makes (the request gives the rows: `instanceAt_shift`);
- the violation `present` of the place of a `given` with no fallback is the outcome of its rule
  (`present_typedOut`);
- a boolean at a condition (`CondTyped`).

`RowsTyped` (a `given` whose rows the request gives has only what its rule gives) holds in the worlds
of a plan (`rowsTyped_of`, `reached_rowsSettled`), and so does `PartsNotGiven`
(`goodP_parts_notGiven`). Named premise left: `CondTyped` (`typedPrefix_of_cond`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW QueryDepthW.TS QueryDepthW.QueryTwo OutcomeShift

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The premises -/

/-- A place of the walk at a `given` whose rows the request gives. -/
def RowsPlace (c : Ctx) (ρ : Place) : Prop :=
  WalkPlace c ρ ∧ ∃ l fb k, ρ.expr = .given l fb ∧
    c.req (ρ.frame.instance.path ++ [.label l]) = some (.rows k)

/-- **Premise**: at a `given` whose rows the request gives, every outcome of the world is one the
completion can take (what its rule gives). -/
def RowsTyped (w : World) (A : Annotations) : Prop :=
  ∀ ρ o, RowsPlace w.ctx ρ → MayOut w ρ o → TypedOut w A ρ o

/-- **Premise**: a boolean of the world at a condition of a reached place is one the completion can
take. -/
def CondTyped (w : World) (A : Annotations) : Prop :=
  ∀ π ρ x, Reached w A π → Reached w A ρ → CondPlace π ρ → MayOut w ρ (.val (.bool x)) →
    TypedOut w A ρ (.val (.bool x))

/-- **Premise**: no part of the expression of a reached place is a `given` (what
`Reports.givenNotWhole` rejects). -/
def PartsNotGiven (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → ∀ x ∈ π.expr.parts, ¬ x.IsGiven

/-- **Premise (smaller)**: what a `given` reads whose rows the request gives does not change in the
world. -/
def RowsSettled (w : World) : Prop :=
  ∀ (Φ : Frame) (l k : Nat) (T : Ty),
    w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows k) → ¬ w.Unsettled Φ l T

/-! ## A `given` whose rows the request gives -/

/-- The rule of a `given` whose rows the request gives reads nothing and gives its list of rows,
from every memo, and only it. -/
theorem rows_step {c : Ctx} {ρ : Place} (hR : RowsPlace c ρ) {M : Memo} {rs : List Place}
    {o : Outcome} (hs : Step c M ρ rs o) :
    rs = [] ∧ (∃ ts, o = .val (.list ts)) ∧ (∀ M', Step c M' ρ [] o) ∧
      ∀ M' rs' o', Step c M' ρ rs' o' → o' = o := by
  obtain ⟨hW, l, fb, k, he, hk⟩ := hR
  rcases hW with ⟨f, n, args, he'⟩ | ⟨l', fb', he', hb, -, D, m, hD, hm, hme, hty⟩
  · rw [he] at he'; cases he'
  rw [he] at he'
  cases he'
  obtain ⟨Φ, e⟩ := ρ
  simp only at he hb hk hD hty
  subst he
  obtain ⟨dd, hdd⟩ := hty ⟨k, hk⟩
  have hsh : Shape c Φ.instance.definition l m.ty (.rows k) := by
    rcases hdd with h | h <;> rw [h]
    · exact Shape.rowsInst
    · exact Shape.rowsRow
  -- every step of the rule is `givenSupplied` with the rows
  have key : ∀ M' rs' o', Step c M' ⟨Φ, .given l fb⟩ rs' o' → rs' = [] ∧
      o' = .val (.list ((List.range k).map fun j =>
          Thunk.ready (.inst (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) [])))) := by
    intro M' rs' o' h'
    cases h' with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD' hm' hr' hS' =>
      rw [hD] at hD'; cases hD'
      rw [hm] at hm'; cases hm'
      rw [hk] at hr'; cases hr'
      rcases hdd with h | h
      · rw [h] at hS'
        cases hS' with
        | wrong hn => exact absurd (h ▸ hsh) hn
        | rowsInst hS =>
          rw [Finset.singleton_inj] at hS
          subst hS
          exact ⟨rfl, rfl⟩
      · rw [h] at hS'
        cases hS' with
        | wrong hn => exact absurd (h ▸ hsh) hn
        | rowsRow => exact ⟨rfl, rfl⟩
    | givenFallback _ hr' => rw [hk] at hr'; cases hr'
    | givenPresent _ hr' => rw [hk] at hr'; cases hr'
  have hstep : ∀ M', ∃ o', Step c M' ⟨Φ, .given l fb⟩ [] o' := by
    intro M'
    rcases hdd with h | h
    · exact ⟨_, Step.givenSupplied hb hD hm hk (h ▸ ReadsSup.rowsInst (dd := dd) rfl)⟩
    · exact ⟨_, Step.givenSupplied hb hD hm hk (h ▸ ReadsSup.rowsRow (dd := dd))⟩
  obtain ⟨hrs, rfl⟩ := key M rs o hs
  have huniq : ∀ M' rs' o', Step c M' ⟨Φ, .given l fb⟩ rs' o' → o' = _ :=
    fun M' rs' o' h' => (key M' rs' o' h').2
  refine ⟨hrs, ⟨_, rfl⟩, fun M' => ?_, huniq⟩
  obtain ⟨o', h'⟩ := hstep M'
  rw [← huniq M' [] o' h']
  exact h'

/-- At a `given` whose rows the request gives and that does not change, the world has only what the
rule gives (the induction). -/
theorem rows_mayOut_gen (hRS : RowsSettled w) : ∀ {ρ : Place} {o : Outcome}, MayOut w ρ o →
    RowsPlace w.ctx ρ → (∃ ts, o = .val (.list ts)) ∧ ∀ M, Step w.ctx M ρ [] o
  | _, _, .step hA _, hR => by
    cases hA with
    | step hs _ _ _ =>
      obtain ⟨-, hv, hall, -⟩ := rows_step hR hs
      exact ⟨hv, hall⟩
    | supplied _ _ _ hs _ =>
      obtain ⟨-, l', fb', k, he, hk⟩ := hR
      simp only [Expr.given.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact absurd hs (hRS _ _ _ _ hk)
    | openReads _ _ _ hs =>
      obtain ⟨-, l', fb', k, he, hk⟩ := hR
      simp only [Expr.given.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact absurd (Or.inl hs) (hRS _ _ _ (.elem .boolean) hk)
    | member => obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
    | head => obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
    | tail => obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
    | found => obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
    | keys hx =>
      obtain ⟨-, _, _, _, he, -⟩ := hR
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;> simp at he
  | _, _, .free h₁ hp _, hR => by
    obtain ⟨⟨ts, rfl⟩, -⟩ := rows_mayOut_gen hRS h₁ hR
    exact absurd hp (AbsStep.val_notPresent _)
  | _, _, .split h₁ h₂ hne _, hR => by
    obtain ⟨-, a1⟩ := rows_mayOut_gen hRS h₁ hR
    obtain ⟨-, a2⟩ := rows_mayOut_gen hRS h₂ hR
    obtain ⟨-, -, -, hu⟩ := rows_step hR (a1 (fun _ => none))
    exact absurd (hu _ _ _ (a2 (fun _ => none))).symm hne.1
  | _, _, .opened _ _ _ hs _, hR => by
    obtain ⟨-, l', fb', k, he, hk⟩ := hR
    simp only [Expr.given.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact absurd hs (hRS _ _ _ _ hk)
  | _, _, .unknown hel _, hR => by
    obtain ⟨-, _, _, _, he, -⟩ := hR
    obtain ⟨k, hk, -⟩ := hel
    rw [hk] at he
    cases he
  | _, _, .element .., hR => by obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
  | _, _, .pick hx .., hR => by
    obtain ⟨-, _, _, _, he, -⟩ := hR; simp only at he; simp [he, Expr.picksFrom?] at hx
  | _, _, .pickFree hx .., hR => by
    obtain ⟨-, _, _, _, he, -⟩ := hR; simp only at he; simp [he, Expr.picksFrom?] at hx
  | _, _, .product .., hR => by obtain ⟨-, _, _, _, he, -⟩ := hR; simp at he
  | _, _, .changing hb .., hR => by
    obtain ⟨-, _, _, _, he, -⟩ := hR; simp only at he; simp [he, Expr.bodyOp?] at hb

/-- **`RowsTyped` from `RowsSettled`.** -/
theorem rowsTyped_of (H : Hyp w A L) (hRS : RowsSettled w) : RowsTyped w A := by
  intro ρ o hR h
  obtain ⟨⟨ts, rfl⟩, hall⟩ := rows_mayOut_gen hRS h hR
  obtain ⟨-, l, fb, k, he, -⟩ := hR
  refine ⟨h, ⟨fun v hv => ?_, fun m u v he' _ => ?_, fun _ => hall⟩⟩
  · cases hv
    exact outAll_of_not_rigid H h (Decide.listLike_not_rigid ⟨ts, rfl⟩)
  · rw [he] at he'
    cases he'

/-! ## `RowsSettled` in the worlds of a plan -/

/-- A site has no position `0`. -/
theorem site_noZero {P : Program} {ev : Evidence} {p : Key} {d : Nat} (h : Site P ev p d) :
    ∀ s ∈ p, s ≠ .position 0 := by
  induction h with
  | root => intro s hs; cases hs
  | app _ _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ih s hs
    · simp only [List.mem_singleton] at hs; subst hs; simp
  | row _ _ _ _ _ hj ih =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ih s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp
      · intro h; cases h; omega

/-- A key with no position `0` matches only itself. -/
theorem matches_noZero {κ k : Key} (h : Key.Matches κ k) (hz : ∀ s ∈ κ, s ≠ .position 0) :
    k = κ := by
  induction h with
  | nil => rfl
  | @cons s s' κ k hs _ ih =>
    rw [ih fun x hx => hz x (List.mem_cons_of_mem _ hx)]
    have hs0 := hz s List.mem_cons_self
    have e : s' = s := by
      cases s with
      | position n =>
        cases n with
        | zero => exact absurd rfl hs0
        | succ n => exact hs.symm
      | label => exact hs.symm
      | application => exact hs.symm
    rw [e]

/-- **`RowsSettled` in the widening world**: a key the request gives has no position `0` (it is
the key of a site, `Ctx.Intake`, `Ctx.sitesRight`), so it matches only itself, which is no key the
world may yet supply; and rows name no unit. -/
theorem rowsSettled_widening (c : Ctx) (A : Annotations) (L : Limits) (hI : c.Intake L.rows) :
    RowsSettled (c.widening A L) := by
  intro Φ l k T hk hU
  have hk' : c.req (Φ.instance.path ++ [.label l]) = some (.rows k) := hk
  rcases hU with ⟨k', hm, hopen, -, -⟩ | ⟨rv, f, hrv, -, hn, -⟩
  · obtain ⟨p, l', d, D, m, he, hs, -⟩ := hI.1 _ (by rw [hk']; simp)
    have hsite := ((Ctx.sitesRight c) p d).mp hs
    have hz : ∀ s ∈ Φ.keyOf l, s ≠ .position 0 := by
      intro s hs'
      unfold Frame.keyOf at hs'
      rw [he] at hs'
      rcases List.mem_append.mp hs' with hs' | hs'
      · exact site_noZero hsite s hs'
      · simp only [List.mem_singleton] at hs'; subst hs'; simp
    have e := matches_noZero hm hz
    subst e
    have : c.req (Φ.keyOf l) = none := hopen
    unfold Frame.keyOf at this
    rw [hk'] at this
    cases this
  · have : c.req (Φ.keyOf l) = some rv := hrv
    unfold Frame.keyOf at this
    rw [hk'] at this
    cases this
    cases hn

/-- **`RowsSettled` in the accepting world**: its request gives no rows. -/
theorem rowsSettled_accepting (c : Ctx) (A : Annotations) (L : Limits) :
    RowsSettled (c.accepting A L) := by
  intro Φ l k T hk
  cases hk

/-- `RowsSettled` in the world of a reached place. -/
theorem reached_rowsSettled {π : Place} (h : Reached w A π) : RowsSettled w := by
  obtain ⟨c, L', es, e, hS, hw, -, -, -⟩ := h
  rcases hw with rfl | rfl
  · exact rowsSettled_widening c A L' hS.intake
  · exact rowsSettled_accepting c A L'

/-! ## `PartsNotGiven` in the worlds of a plan -/

/-- Every occurrence of an expression whose evidence has its shape has evidence of its shape. -/
theorem occFuel_fits : ∀ (n : Nat) (e : Expr) (F : Nat) (b : Bool) (a : Ann), Ann.Fits a e →
    ∀ x ∈ Expr.occFuel n F b a e, Ann.Fits x.2.2.2 x.1
  | 0, _, _, _, _, _, x, h => by simp [Expr.occFuel] at h
  | k + 1, e, F, b, a, hF, x, h => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact hF
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      exact occFuel_fits k c.1 _ _ c.2.1 (Expr.fits_child hF hc) x hx

/-- **No part of the expression of a good place is a `given`** (`Reports.givenNotWhole`): the
expression occurs in a root of its definition, and so does the part, smaller than the root; a
`given` that occurs in a root is the whole of a member. -/
theorem goodP_parts_notGiven (H : Hyp w A L) {π : Place} (hg : GoodP w A π) :
    ∀ x ∈ π.expr.parts, ¬ x.IsGiven := by
  intro x hx hgx
  obtain ⟨⟨-, -, d, Γ, ns, ops, a, -, hocc, -, -⟩, -⟩ := hg
  have ho := hocc.toOcc
  have hns : ¬ π.expr.IsSizeOf := by
    intro hs
    obtain ⟨m, u, he⟩ : ∃ m u, π.expr = .sizeOf m u := by
      revert hs; cases π.expr <;> simp [Expr.IsSizeOf]
    rw [he] at hx
    simp [Expr.parts] at hx
  obtain ⟨D, hD, r, hr, ⟨F, b, hm⟩, -⟩ := occ_reach ho hns
  have hacc := H.setup.planned.haccepted
  have hfitr := hacc.hshaped d D hD r (by simpa [Definition.roots] using hr)
  have hfit : Ann.Fits a π.expr := occFuel_fits _ _ _ _ _ hfitr _ hm
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  have hlen : a.parts.length = π.expr.parts.length := by cases hfit with | node hl _ => exact hl
  have hz : (x, a.parts[i]'(by omega)) ∈ π.expr.parts.zip a.parts := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp [hxi]⟩
  obtain ⟨c, hc, h1, -⟩ := Expr.children_cover (F := F) (b := b) hz
  have hmc := Expr.mem_occ_child hm hc
  have hsz := Expr.occFuel_size _ _ _ _ _ _ hm
  have hxlt := Expr.sizeOf_lt_of_mem_parts hx
  have hdef := H.setup.definitionOk hD
  rcases Definition.mem_roots.mp hr with ⟨m, hmD, rfl⟩ | ⟨t, ht, r', hr', rfl⟩
  · have h5 := (hdef.2.1 m hmD).2.2.2.2.1 _ hmc
    simp only at h1 h5 hsz
    rw [h1] at h5
    have heq := h5 hgx
    rw [heq] at hxlt
    omega
  · have hso := hdef.2.2 t ht r' hr'
    simp only at h1
    exact hso.2.2.1 (List.any_eq_true.mpr ⟨_, hmc, by rw [h1]; exact decide_eq_true hgx⟩)

/-! ## The world of a reached place -/

theorem reached_hyp {π : Place} (h : Reached w A π) : ∃ L, Hyp w A L := by
  obtain ⟨c, L', es, e, hS, hw, -, -, -⟩ := h
  rcases hw with rfl | rfl
  · exact ⟨L', (env_widening hS).hyp⟩
  · exact ⟨L', (env_accepting hS).hyp⟩

/-- In a world of a plan every `given` is of the label of its member. -/
theorem hyp_labeled (H : Hyp w A L) : Labeled w.ctx.prog := by
  intro d D l m l' fb hD hm he
  have hdef := H.setup.definitionOk hD
  have hmD : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hml : m.label = l := by simpa using List.find?_some hm
  rw [← hml]
  exact (hdef.2.1 m hmD).2.2.2.2.2.1 l' fb he

/-! ## Outcomes that the completion can take -/

theorem sizeOf_nonRigid {ρ : Place} {o : Outcome} (h : MayOut w ρ o) {m u : Nat}
    (he : ρ.expr = .sizeOf m u) {v : Value} (hv : o = .val v) (hr : ¬ v.Rigid) :
    ∃ x, scaleFactor v = some x := by
  obtain ⟨Φ, e⟩ := ρ
  simp only at he
  subst he hv
  generalize hq : Outcome.val v = q at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      subst hq
      obtain ⟨_,mag,_⟩ := step_sizeOf_val hs v rfl
      exact (hr (QuerySimStepStrict.magnitude_rigid mag)).elim
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | free _ _ hv' => exact absurd (hv' v hq.symm) hr
  | split _ _ _ hv' => exact absurd (hv' v hq.symm) hr
  | unknown _ hv' => exact absurd (hv' v hq.symm) hr
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- A place of the walk is an application, a `given` whose rows the request gives, or a `given` with
no argument, no fallback and no request value. -/
theorem walk_cases {c : Ctx} {ρ : Place} (h : WalkPlace c ρ) :
    (∃ f n args, ρ.expr = .apply f n args) ∨ RowsPlace c ρ ∨
      ∃ l, ρ.expr = .given l none ∧ ρ.frame.instance.argument l = none ∧
        c.req (ρ.frame.instance.path ++ [.label l]) = none := by
  rcases h with h' | ⟨l, fb, he, hb, hr, hrest⟩
  · exact Or.inl h'
  · rcases hr with ⟨k, hk⟩ | ⟨hr, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inr ⟨l, fb, he, hb, Or.inl ⟨k, hk⟩, hrest⟩, l, fb, k, he, hk⟩)
    · exact Or.inr (Or.inr ⟨l, he, hb, hr⟩)

/-- A value that is no rigid value, of a good place that is no place of the walk, is one the
completion can take. -/
theorem nonRigid_typedOut (H : Hyp w A L) {ρ : Place} {v : Value} (h : MayOut w ρ (.val v))
    (hr : ¬ v.Rigid) (hw : ¬ WalkPlace w.ctx ρ) : TypedOut w A ρ (.val v) :=
  ⟨h, fun v' hv' => by cases hv'; exact outAll_of_not_rigid H h hr,
    fun m u v' he hv' => by cases hv'; exact sizeOf_nonRigid h he rfl hr, fun hw' => absurd hw' hw⟩

/-- The instance of an application is one the completion can take. -/
theorem apply_typedOut (H : Hyp w A L) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    {o : Outcome} (h : MayOut w ⟨Φ, .apply f n args⟩ o) : TypedOut w A ⟨Φ, .apply f n args⟩ o := by
  have e := apply_mayOut h
  subst e
  refine ⟨h, fun v hv => ?_, fun m u v he _ => by simp at he, fun _ M => Step.apply⟩
  cases hv
  exact outAll_of_not_rigid H h (fun hr => rigid_not_inst hr _ rfl)

/-- **An instance of the world is one the completion can take.** -/
theorem inst_typedOut (H : Hyp w A L) (hRT : RowsTyped w A) {ρ : Place} {j : Instance}
    (h : MayOut w ρ (.val (.inst j))) : TypedOut w A ρ (.val (.inst j)) := by
  have hr : ¬ (Value.inst j).Rigid := fun hr => rigid_not_inst hr j rfl
  by_cases hw : WalkPlace w.ctx ρ
  · rcases walk_cases hw with ⟨f, n, args, he⟩ | hR | ⟨l, he, hb, hq⟩
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he
      subst he
      exact apply_typedOut H h
    · exact hRT _ _ hR h
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he hb hq
      subst he
      rcases pendingGiven_val hb hq h with hr' | ⟨ts, hts⟩
      · exact absurd hr' hr
      · simp [Value.asList?] at hts
  · exact nonRigid_typedOut H h hr hw

/-- **A list of the world is one the completion can take**, at a place that is no `given` with no
fallback and no request value. -/
theorem list_typedOut (H : Hyp w A L) (hRT : RowsTyped w A) {ρ : Place} {v : Value}
    (h : MayOut w ρ (.val v)) (hl : v.asList? ≠ none) (hG : ¬ GivenNone w.ctx ρ) :
    TypedOut w A ρ (.val v) := by
  have hr : ¬ v.Rigid := Decide.listLike_not_rigid (by
    obtain ⟨ts, hts⟩ := Option.ne_none_iff_exists'.mp hl
    exact ⟨ts, hts⟩)
  by_cases hw : WalkPlace w.ctx ρ
  · rcases walk_cases hw with ⟨f, n, args, he⟩ | hR | ⟨l, he, hb, hq⟩
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he
      subst he
      exact apply_typedOut H h
    · exact hRT _ _ hR h
    · exact absurd ⟨l, he, hq⟩ hG
  · exact nonRigid_typedOut H h hr hw

/-- **The violation `present` of the place of a `given` with no fallback is one the completion can
take**: at a place of no walk any violation is, and at a place of the walk with no request value it
is what the rule gives. -/
theorem present_typedOut (hRT : RowsTyped w A) {ρ : Place}
    (h : MayOut w ρ (w.ctx.raise ρ.frame .present)) :
    TypedOut w A ρ (w.ctx.raise ρ.frame .present) := by
  have hn : (w.ctx.raise ρ.frame .present).NoValue := fun v hv => QueryTwo.raise_not_val _ _ _ _ hv
  by_cases hw : WalkPlace w.ctx ρ
  · rcases walk_cases hw with ⟨f, n, args, he⟩ | hR | ⟨l, he, hb, hq⟩
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he
      subst he
      exact absurd (apply_mayOut h) (QueryTwo.raise_not_val _ _ _ _)
    · exact hRT _ _ hR h
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he hb hq
      subst he
      exact ⟨h, fun v hv => absurd hv (fun h' => hn v h'), fun _ _ v _ hv => absurd hv (fun h' => hn v h'),
        fun _ M => Step.givenPresent hb hq⟩
  · exact ⟨h, outOk_violation hn hw⟩

/-- **A place with an outcome of the world that the completion cannot take may have the violation
`present` of its place, and that one the completion can take.** -/
theorem canon_typedOut (H : Hyp w A L) (hRT : RowsTyped w A) {ρ : Place} (hg : GoodP w A ρ)
    {o : Outcome} (h : MayOut w ρ o) (hno : ¬ TypedOut w A ρ o) :
    TypedOut w A ρ (w.ctx.raise ρ.frame .present) := by
  have hn : (w.ctx.raise ρ.frame .present).NoValue := fun v hv => QueryTwo.raise_not_val _ _ _ _ hv
  have hpres : MayBePresent w ρ → TypedOut w A ρ (w.ctx.raise ρ.frame .present) := fun hp =>
    present_typedOut hRT (mayOut_noValue_of_present hp hn)
  by_cases hw : WalkPlace w.ctx ρ
  · rcases walk_cases hw with ⟨f, n, args, he⟩ | hR | ⟨l, he, hb, hq⟩
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he
      subst he
      exact absurd (apply_typedOut H h) hno
    · exact absurd (hRT _ _ hR h) hno
    · obtain ⟨Φ, e⟩ := ρ
      simp only at he hb hq
      subst he
      exact hpres (pendingGiven_present hb hq)
  · cases o with
    | violation S hS => exact absurd ⟨h, outOk_violation (fun v hv => by cases hv) hw⟩ hno
    | val v =>
      rcases typedVal_or_present H hg h with ⟨hty, hsz⟩ | hp
      · exact absurd ⟨h, fun v' hv' => by cases hv'; exact hty,
          fun m u v' he hv' => by cases hv'; exact hsz m u he, fun hw' => absurd hw' hw⟩ hno
      · exact hpres hp

/-! ## The changed memo -/

/-- The memo that keeps the outcomes of `M` that the completion can take on the places `pre`, and
changes the others there for the violation `present` of their place. -/
noncomputable def fixMemo (w : World) (A : Annotations) (pre : List Place) (M : Memo) : Memo :=
  fun r => (M r).map fun o => if r ∈ pre ∧ ¬ TypedOut w A r o then w.ctx.raise r.frame .present else o

theorem fixMemo_some {pre : List Place} {M : Memo} {r : Place} {o' : Outcome}
    (h : fixMemo w A pre M r = some o') :
    ∃ o, M r = some o ∧ ((r ∈ pre ∧ ¬ TypedOut w A r o ∧ o' = w.ctx.raise r.frame .present) ∨
      (¬ (r ∈ pre ∧ ¬ TypedOut w A r o) ∧ o' = o)) := by
  unfold fixMemo at h
  cases hM : M r with
  | none => rw [hM] at h; cases h
  | some o =>
    rw [hM] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨o, rfl, ?_⟩
    split_ifs at h with hc
    · exact Or.inl ⟨hc.1, hc.2, h.symm⟩
    · exact Or.inr ⟨hc, h.symm⟩

theorem fixMemo_of {pre : List Place} {M : Memo} {r : Place} {o : Outcome} (h : M r = some o) :
    fixMemo w A pre M r =
      some (if r ∈ pre ∧ ¬ TypedOut w A r o then w.ctx.raise r.frame .present else o) := by
  unfold fixMemo
  rw [h]
  rfl

/-- The reads before a read after outcomes of the world are read after them too. -/
theorem readsAfter_pre {π : Place} {M : Memo} {rs : List Place} {o : Outcome} {k : Nat}
    (he : ¬ π.IsElement) (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hs : Step w.ctx M π rs o)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o')
    {r : Place} (hr : r ∈ rs.take k) : ReadsAfter w π r := by
  obtain ⟨i, hi, hri⟩ := RankPrefix.mem_take_index hr
  exact ⟨he, hc, M, rs, o, i, hs, hri, fun j hj => hpre j (by omega)⟩

/-- **`TypedPrefix` from the three facts of the world.** -/
theorem typedPrefix_of (hRT : RowsTyped w A) (hCT : CondTyped w A) (hPG : PartsNotGiven w A) :
    TypedPrefix w A := by
  intro π σ hπ hr
  obtain ⟨L, H⟩ := reached_hyp hπ
  obtain ⟨he, hc, M, rs, o, k, hs, hk, hpre⟩ := hr
  have hmay := RankPrefix.pre_of_index hpre
  have hreach : ∀ r ∈ rs.take k, Reached w A r := fun r hr =>
    reached_reads hπ (readsAfter_pre he hc hs hpre hr)
  have hS : Shift w.ctx (CondPlace π) M (fixMemo w A (rs.take k) M) := by
    intro r o0 hM
    refine ⟨_, fixMemo_of hM, ?_⟩
    split_ifs with hfix
    · obtain ⟨hrp, hno⟩ := hfix
      have hm := hmay r hrp o0 hM
      have hg := reached_good (hreach r hrp)
      refine Or.inr ⟨fun v hv => QueryTwo.raise_not_val _ _ _ _ hv, ?_, ?_, ?_, ?_⟩
      · rintro j rfl
        exact hno (inst_typedOut H hRT hm)
      · rintro v rfl hl
        by_contra hG
        exact hno (list_typedOut H hRT hm hl hG)
      · rintro hB x rfl
        exact hno (hCT π r x hπ (hreach r hrp) hB hm)
      · rintro rfl
        exact hno (present_typedOut hRT hm)
    · exact Or.inl rfl
  obtain ⟨o', hs'⟩ := step_shift hS (hyp_labeled H) (fun _ h => h) (hPG π hπ) hs
  refine ⟨_, rs, o', k, hs', hk, fun j hj r o'' hrj hM' => ?_⟩
  have hrp : r ∈ rs.take k := by
    rw [List.mem_iff_getElem?]
    exact ⟨j, by rw [List.getElem?_take]; simp [hj, hrj]⟩
  obtain ⟨o0, hM, hcase⟩ := fixMemo_some hM'
  have hm := hmay r hrp o0 hM
  rcases hcase with ⟨-, hno, rfl⟩ | ⟨hkeep, rfl⟩
  · exact canon_typedOut H hRT (reached_good (hreach r hrp)) hm hno
  · by_contra hno
    exact hkeep ⟨hrp, hno⟩

/-- **`PartsNotGiven` holds** in every world. -/
theorem partsNotGiven : PartsNotGiven w A := by
  intro π hπ
  obtain ⟨L, H⟩ := reached_hyp hπ
  exact goodP_parts_notGiven H (reached_good hπ)

/-- **`TypedPrefix` from one fact of the world, `CondTyped`** (`RowsTyped` holds in the worlds of a
plan: `rowsTyped_of`, `reached_rowsSettled`; `PartsNotGiven`: `partsNotGiven`). -/
theorem typedPrefix_of_cond (hCT : CondTyped w A) : TypedPrefix w A := by
  intro π σ hπ hr
  obtain ⟨L, H⟩ := reached_hyp hπ
  exact typedPrefix_of (rowsTyped_of H (reached_rowsSettled hπ)) hCT partsNotGiven π σ hπ hr

/-- **`ReachedThrough` from typed progress, `CondTyped` and the world depth** (`ReadsBelow`:
`readsBelow`; `TypedPrefix`: `typedPrefix_of_cond`). -/
theorem reachedThrough_of_cond (hP : WorldProgressTyped w A) (hCT : CondTyped w A)
    (hD : WorldDepth w A) : ReachedThrough w A :=
  reachedThrough_of hP (typedPrefix_of_cond hCT) hD readsBelow

end OutcomeReach

end Lemma.Ir
