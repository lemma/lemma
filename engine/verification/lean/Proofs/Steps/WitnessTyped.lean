module
public import Proofs.Steps.RigidStep
public import Proofs.QueryAbsStepSim
public import Proofs.QueryOutcomeProgressScope

/-! In a world of a plan (`Hyp`: the widening world
and the accepting world), a memo of witnesses of
the reads of a rule (`AbsStep.WitMemo`, `search` of `astep.rs`) holds typed values (`MemoTyW`), and
the number at the place of a literal number (`LitMemo`).

A witness that is a value is a value of its place (`AbsStep.witness_real`). It is typed when it is
not rigid (`mayOut_ok`), and when the place may have no `present` source (`pinned_typed`). A rigid
witness of a place that may have a `present` source is a boolean of the mode `cond`; it is typed when
the place is of the type boolean (a condition of `choose`, an operand of `and` and `or`). A body of
`choose` read in the mode `cond` is not: there the memo of witnesses may hold `true` at a place of a
number, which `StepSide` of `choose` does not read. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo AbsStep

variable {A : Annotations}

/-- A witness with a `present` source is a witness of `top`. -/
theorem witness_top_of_present {c : Ctx} {ρ : Place} {a : ARep} {m : Mode} {o : Outcome}
    (ho : o ∈ witnesses c ρ a m) (hp : o.HasPresent) : ∃ p, a = .top p := by
  have hval : ∀ p, o ∈ partOuts p → False := fun p h => by
    obtain ⟨v, rfl, -⟩ := partOuts_cases h
    exact Decide.present_noValue hp v rfl
  rcases a with p | r | ⟨f, p⟩
  · exact ⟨p, rfl⟩
  · exfalso
    have : o = .val r := by cases m <;> simpa [witnesses] using ho
    exact Decide.present_noValue hp r this
  · exfalso
    cases m with
    | values => exact hval p ho
    | pass | cond =>
      simp only [witnesses, List.mem_append] at ho
      rcases ho with ho | ho
      · cases f with
        | false => simp at ho
        | true =>
          simp only [↓reduceIte, List.mem_singleton] at ho
          subst ho
          exact finalWitness_notPresent c ρ hp
      · exact hval p ho

/-- A boolean is typed at a place that every scope of the place types boolean. -/
theorem outAll_bool_scoped {w : Late.World} {π : Place} {x : Bool}
    (hb : ∀ d Γ a, PlaceTyW w.ctx.prog A π d Γ a → ∀ T, TypedP w.ctx.prog Γ π.expr T →
      T = .elem .boolean) :
    OutAll w A π (.bool x) :=
  outAll_of fun d Γ a hP T hT => by
    rw [hb d Γ a hP T hT]
    exact ValTyW.scalar (E := .boolean) trivial

/-- **A witness that is a value is typed** in a world of a plan, at a good place: by `mayOut_ok` when
it is not rigid, by `pinned_typed` when the place may have no `present` source, and as a boolean of
the mode `cond` at a place of the type boolean. -/
theorem witness_typed {w : Late.World} (F : Family.FamWorld w A) {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a)
    (hg : Late.GoodP w A ρ) (c' : Ctx) (m : Mode)
    (hcond : m = .cond → Late.MayBePresent w ρ →
      ∀ d Γ a, PlaceTyW w.ctx.prog A ρ d Γ a → ∀ T, TypedP w.ctx.prog Γ ρ.expr T →
        T = .elem .boolean)
    {v : Value} (ho : .val v ∈ witnesses c' ρ a.rep m) : OutAll w A ρ v := by
  obtain ⟨x, hx, -, hxe⟩ := witness_real h c' m ho
  rw [hxe v rfl] at hx
  by_cases hr : v.Rigid
  swap
  · exact outAll_of_not_rigid F.sound F.hyp hx hr
  by_cases hp : Late.MayBePresent w ρ
  swap
  · exact pinned_typed F ρ hg v hx hp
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
    · cases ho
      exact outAll_bool_scoped (hcond rfl hp)
    · cases ho
      exact outAll_bool_scoped (hcond rfl hp)
    · exact absurd ho hparts

/-- **The memo of witnesses is typed** (`MemoTyW`) in a world of a plan: a memo whose entries are
at good places read, with exact records, each a witness of its record; in the mode `cond`, the places
read that may have a `present` source are of the type boolean. -/
theorem memoTyW_witnesses {w : Late.World} (F : Family.FamWorld w A) (c' : Ctx)
    {R : Place → ARec} {m : Mode} {rs : List Place} {M : Memo}
    (hW : WitMemo c' R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ)
    (hcond : m = .cond → ∀ ρ ∈ rs, Late.MayBePresent w ρ →
      ∀ d Γ a, PlaceTyW w.ctx.prog A ρ d Γ a → ∀ T, TypedP w.ctx.prog Γ ρ.expr T →
        T = .elem .boolean) :
    MemoTyW w.ctx.prog A M := by
  intro ρ v hv
  have hρ := hdom ρ _ hv
  exact witness_typed F (hA ρ hρ) (hg ρ hρ) c' m (fun hm => hcond hm ρ hρ) (hW ρ hρ _ hv)

/-- **The memo of witnesses is typed when the places read in the mode `cond` are conditions**: a
place read that may have a `present` source is typed boolean in one of its scopes; then every scope
of it types it boolean (`ScopeSkel.place_boolean`), which discharges `hcond` of
`memoTyW_witnesses`. -/
theorem memoTyW_witnesses_of_place {w : Late.World} (F : Family.FamWorld w A) (c' : Ctx)
    {R : Place → ARec} {m : Mode} {rs : List Place} {M : Memo}
    (hW : WitMemo c' R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ)
    (hcond : m = .cond → ∀ ρ ∈ rs, Late.MayBePresent w ρ →
      ∃ d0 Γ0 a0, PlaceTyW w.ctx.prog A ρ d0 Γ0 a0 ∧
        Typed w.ctx.prog Γ0 ρ.expr (.elem .boolean)) :
    MemoTyW w.ctx.prog A M :=
  memoTyW_witnesses F c' hW hdom hA hg fun hm ρ hρ hp => by
    obtain ⟨d0, Γ0, a0, h0, t0⟩ := hcond hm ρ hρ hp
    obtain ⟨-, hF⟩ := (hg ρ hρ).1
    exact ScopeSkel.place_boolean hF h0 t0

/-- **The memo of witnesses of a search not in the mode `cond` is typed**: `search` of `astep.rs`
reads in the mode `cond` only for `choose`, `and` and `or`, at whose places no field of `StepSide`
reads a type; every other search (`Mode::Pass`, `Mode::Values`) has a typed memo. -/
theorem memoTyW_witnesses_of_ne_cond {w : Late.World} (F : Family.FamWorld w A) (c' : Ctx)
    {R : Place → ARec} {m : Mode} {rs : List Place} {M : Memo} (hm : m ≠ .cond)
    (hW : WitMemo c' R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ) :
    MemoTyW w.ctx.prog A M :=
  memoTyW_witnesses F c' hW hdom hA hg (fun h => absurd h hm)

/-- **The memo of witnesses has the number of a literal** (`LitMemo`), in any world: a place of a
literal number has only that number, so its record is not `top`, and its witnesses are that number. -/
theorem litMemo_witnesses {w : Late.World} (c' : Ctx) {R : Place → ARec} {m : Mode} {rs : List Place}
    {M : Memo} (hW : WitMemo c' R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) : LitMemo M := by
  intro Φ q o hM
  have hρ := hdom _ _ hM
  have hR := hA _ hρ
  have ho := hW _ hρ _ hM
  obtain ⟨x, hx, hcov, hxe⟩ := witness_real hR c' m ho
  have hxq := mayOut_number hx rfl
  subst hxq
  cases o with
  | val v => exact (hxe v rfl).symm
  | violation S hS =>
    exfalso
    cases hcov with
    | present _ hp =>
      obtain ⟨p, hrep⟩ := witness_top_of_present ho hp
      obtain ⟨y, hy, hyp⟩ := hR.top.mp ⟨p, hrep⟩
      exact Decide.present_noValue hyp _ (mayOut_number hy rfl)
    | final hx' => exact hx' _ rfl

end Lemma.Ir.QueryDepthW.TS
