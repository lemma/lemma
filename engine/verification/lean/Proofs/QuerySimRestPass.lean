module
public import Proofs.QuerySimChange
public import Proofs.QueryFiniteReadsBase

/-! `SimOkAtR.pass` at the places of the source, for every family but `given`: a read along which
a value flows in the source, which the target place reads at a related place, is read by the target
place at a related place along which the value flows.

- `project`, `first`, `last`, `find`: no value flows along a read by `Place.Flows` (they pass on by
  `ElemFrom.member` and `ElemFrom.picked`).
- `index`: a target `index` that reads anything reads its list.
- `choose`, `append`, `filter`, `sort`, `top`, `product`, `range`, `lower`, `upper`: a target read is
  in the frame of the place or in a frame of its body, which the number of binders tells apart. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW QuerySimStepBasic QuerySimStepList

/-- A place that a thunk forces is the place of the thunk. -/
theorem p8p_forces_mem {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o)
    {ρ : Place} (hm : ρ ∈ rt) : t = .pending ρ.expr ρ.frame := by
  cases h with
  | ready => simp at hm
  | pending => simp at hm; subst hm; rfl

/-! ## `index` -/

/-- A target `index` that reads anything reads its list. -/
theorem index_reads_list {w : World} {Ψ : Frame} {l : Expr} {ρ : Place}
    (h : MayRead' w ⟨Ψ, .index l⟩ ρ) : MayRead' w ⟨Ψ, .index l⟩ ⟨Ψ, l⟩ := by
  have hA : ∀ (l' : Expr), (Expr.index l = .unique l' ∨ Expr.index l = .index l') →
      MayBePresent w ⟨Ψ, l'⟩ → MayRead' w ⟨Ψ, .index l⟩ ⟨Ψ, l⟩ := by
    intro l' hx hp
    rcases hx with hx | hx
    · cases hx
    · cases hx
      exact (pres_setup hp (fun o' hn => p5_stepN (Step.indexNone (memo1_self _ _) hn)
        (fun k h => by cases h) rfl)).2
  cases h with
  | step hA' hr hρ =>
    cases hA' with
    | step hs he hc =>
      cases hs with
      | index hl hv hK ho => exact .step (.step (.index hl hv hK ho) he hc) hr (by simp)
      | indexNone hl hn => exact .step (.step (.indexNone hl hn) he hc) hr (by simp)
    | keys hx hl hv hK ho =>
      rcases hx with ⟨hx, -⟩ | ⟨hx, hb⟩
      · cases hx
      · cases hx
        exact .step (.keys (Or.inr ⟨rfl, hb⟩) hl hv hK ho) hr (by simp)
  | listOf hb => simp [Expr.bodyOp?] at hb
  | body hb => simp [Expr.bodyOp?] at hb
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx h₁ hp => exact hA _ hx ⟨_, h₁, hp⟩
  | keyPlace hx h₁ hp => exact hA _ hx ⟨_, h₁, hp⟩

/-! ## The frames of what the target reads -/

/-- The families whose reads along which a value flows are in the frame of the place or in a frame of
its body: `choose`, `append`, `filter`, `sort`, `top`, `product`, `range`, `lower`, `upper`. -/
def Expr.FlowsInFrame : Expr → Prop
  | .choose .. | .append .. | .filter .. | .sort .. | .top .. | .product .. | .range ..
  | .lower _ | .upper _ => True
  | _ => False

/-- A place of such a family reads in its frame or in a frame of its body. -/
theorem reads_frame {w : World} {Ψ : Frame} {x : Expr} {ρ : Place} (hx : x.FlowsInFrame)
    (h : MayRead' w ⟨Ψ, x⟩ ρ) : ρ.frame = Ψ ∨ ∃ t j, ρ.frame = Ψ.extend x t j := by
  cases x <;> simp only [Expr.FlowsInFrame] at hx
  all_goals cases h with
    | step hA hr hρ =>
      cases hA with
      | step hs =>
        cases hs
        all_goals first
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
             rcases hρ with rfl | rfl <;> exact Or.inl rfl)
          | (rcases List.mem_cons.mp hρ with rfl | hm
             · exact Or.inl rfl
             · obtain ⟨t, -, n, -, rfl⟩ := Rank.finB_elementPlaces_mem hm
               exact Or.inr ⟨t, n, rfl⟩)
          | (rename_i hC
             obtain ⟨p, -, rfl⟩ := Rank.finB_chooses_sub hC ρ hρ
             exact Or.inl rfl)
      | keys hx' => rcases hx' with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
    | listOf hb => exact Or.inl rfl
    | body hb => exact Or.inr ⟨_, _, rfl⟩
    | pick hx' => simp [Expr.picksFrom?] at hx'
    | keyElem hx' => rcases hx' with h' | h' <;> cases h'
    | keyPlace hx' => rcases hx' with h' | h' <;> cases h'

/-- A value flows along a target read of a place of such a family that is in the frame of the place
exactly where the source read is, and of the same expression. -/
theorem flows_inFrame {π₁ π₂ ρ₁ ρ₂ : Place} (he : π₁.expr = π₂.expr) (hρ : ρ₁.expr = ρ₂.expr)
    (hx : π₁.expr.FlowsInFrame)
    (hsame : ρ₁.frame = π₁.frame → ρ₂.frame = π₂.frame)
    (hext : (∃ t j, ρ₁.frame = π₁.frame.extend π₁.expr t j) →
      ∃ t j, ρ₂.frame = π₂.frame.extend π₂.expr t j)
    (h : Place.Flows π₁ ρ₁) : Place.Flows π₂ ρ₂ := by
  obtain ⟨Φ₁, x⟩ := π₁
  obtain ⟨Φ₂, x'⟩ := π₂
  obtain ⟨F₁, y⟩ := ρ₁
  obtain ⟨F₂, y'⟩ := ρ₂
  simp only at he hρ hsame hext hx
  subst he hρ
  have hpl : ∀ e, (⟨F₁, y⟩ : Place) = ⟨Φ₁, e⟩ → (⟨F₂, y⟩ : Place) = ⟨Φ₂, e⟩ := by
    intro e h1
    simp only [Place.mk.injEq] at h1 ⊢
    exact ⟨hsame h1.1, h1.2⟩
  cases x <;> simp only [Place.Flows, Expr.FlowsInFrame] at h hx ⊢
  all_goals first
    | (rcases h with h | h
       · exact Or.inl (hpl _ h)
       · exact Or.inr (hpl _ h))
    | exact hpl _ h
    | (obtain ⟨h1, h2⟩ := h; exact ⟨hsame h1, h2⟩)
    | (obtain ⟨h1, h2⟩ := h; exact ⟨h1, hext h2⟩)

/-! ## `pass` at a good place -/

theorem extend_bound_length (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).bound.length = Φ.bound.length + 1 := by
  cases Φ; simp [Frame.extend, Frame.bound]

/-- The families whose reads along which a value flows are told apart by the frame. -/
theorem pass_inFrame {w₂ : World} {Φ Ψ : Frame} {x : Expr} (hin : x.FlowsInFrame)
    (hΦ : FRel w₂ Φ Ψ) {ρ₁ ρ₂ : Place} (hf : Place.Flows ⟨Φ, x⟩ ρ₁) (hp : PRel w₂ ρ₁ ρ₂)
    (hrd : MayRead' w₂ ⟨Ψ, x⟩ ρ₂) : Place.Flows ⟨Ψ, x⟩ ρ₂ := by
  have hl₁ := QuerySimBasic.FRel.length hΦ
  have hl₂ := QuerySimBasic.FRel.length hp.2
  refine flows_inFrame (π₁ := ⟨Φ, x⟩) (π₂ := ⟨Ψ, x⟩) rfl hp.1 hin (fun hs => ?_)
    (fun ⟨t, j, hs⟩ => ?_) hf
  · rcases reads_frame hin hrd with h | ⟨t, j, h⟩
    · exact h
    · exfalso
      simp only at hs h ⊢
      rw [h, hs, extend_bound_length] at hl₂
      omega
  · rcases reads_frame hin hrd with h | h
    · exfalso
      simp only at hs h
      rw [h, hs, extend_bound_length] at hl₂
      omega
    · exact h

/-- `SimOkAtR.pass` at a place that is no `given`. -/
theorem rest_pass {w₁ w₂ : World} {π π₂ : Place} (hng : ¬ π.expr.IsGiven)
    (hπ : PRel w₂ π π₂) :
    ∀ ρ₁ ρ₂, MayRead' w₁ π ρ₁ → Place.Flows π ρ₁ → PRel w₂ ρ₁ ρ₂ →
      MayRead' w₂ π₂ ρ₂ → ∃ ρ₂', PRel w₂ ρ₁ ρ₂' ∧ MayRead' w₂ π₂ ρ₂' ∧ Place.Flows π₂ ρ₂' := by
  intro ρ₁ ρ₂ hr hf hp hrd
  obtain ⟨Φ, x⟩ := π
  obtain ⟨Ψ, x₂⟩ := π₂
  obtain ⟨hx₂, hΦ⟩ := hπ
  simp only at hx₂ hΦ hng
  subst hx₂
  by_cases hin : x.FlowsInFrame
  · exact ⟨ρ₂, hp, hrd, pass_inFrame hin hΦ hf hp hrd⟩
  by_cases hix : ∃ l, x = .index l
  · obtain ⟨l, rfl⟩ := hix
    have hρ₁ : ρ₁ = ⟨Φ, l⟩ := hf
    subst hρ₁
    exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, index_reads_list hrd, rfl⟩
  refine ⟨ρ₂, hp, hrd, ?_⟩
  cases x with
  | given => exact absurd trivial hng
  | «name» => trivial
  | binder => trivial
  | index l => exact absurd ⟨l, rfl⟩ hix
  | _ => first
    | exact hf.elim
    | exact absurd trivial hin

/-! ## `given` -/

/-- A `given` that an argument binds reads only the place of the argument. -/
theorem given_reads_arg {w : World} {Ψ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    {t : Thunk} (h : MayRead' w ⟨Ψ, .given l fb⟩ ρ) (ha : Ψ.instance.argument l = some t) :
    t = .pending ρ.expr ρ.frame := by
  cases h with
  | step hA hr hρ =>
    cases hA with
    | step hs =>
      cases hs with
      | givenBound hb hf =>
        rw [ha] at hb
        cases hb
        exact p8p_forces_mem hf hρ
      | givenSupplied hb => rw [ha] at hb; cases hb
      | givenFallback hb => rw [ha] at hb; cases hb
      | givenPresent hb => rw [ha] at hb; cases hb
    | supplied hb => rw [ha] at hb; cases hb
    | openReads hb => rw [ha] at hb; cases hb
    | keys hx => rcases hx with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
  | listOf hb => simp [Expr.bodyOp?] at hb
  | body hb => simp [Expr.bodyOp?] at hb
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h' | h' <;> cases h'
  | keyPlace hx => rcases hx with h' | h' <;> cases h'
  | supplied hb => rw [ha] at hb; cases hb

/-- `SimOkAtR.pass` at a `given`: a value flows only along the argument that binds it, which the
target reads as its related argument outside ordinary data at possible rows. -/
theorem rest_pass_given {w₁ w₂ : World} {π π₂ : Place} (hgv : π.expr.IsGiven) (hπ : PRel w₂ π π₂) :
    ∀ ρ₁ ρ₂, (w₂.Rows → ¬ DataRead w₂ ρ₁) → MayRead' w₁ π ρ₁ → Place.Flows π ρ₁ → PRel w₂ ρ₁ ρ₂ →
      MayRead' w₂ π₂ ρ₂ → ∃ ρ₂', PRel w₂ ρ₁ ρ₂' ∧ MayRead' w₂ π₂ ρ₂' ∧ Place.Flows π₂ ρ₂' := by
  intro ρ₁ ρ₂ hn _ hf hp hrd
  obtain ⟨Φ, x⟩ := π
  obtain ⟨Ψ, x₂⟩ := π₂
  obtain ⟨hx₂, hΦ⟩ := hπ
  simp only at hx₂ hΦ hgv
  subst hx₂
  cases x with
  | given l fb =>
    obtain ⟨e, Ψa, ha, rfl⟩ := hf
    rcases IRel.argument_cases (FRel.instance hΦ) ha with ⟨t', ha', -⟩ | ⟨hw, -, -, _, _, _, _, _, _, _, _, eq, hd⟩
    case inr => cases eq; exact absurd hd (hn hw)
    have h₂ := given_reads_arg hrd ha'
    refine ⟨ρ₂, hp, hrd, ρ₂.expr, ρ₂.frame, ?_, rfl⟩
    rw [ha', h₂]
  | _ => exact hgv.elim

/-- `SimOkAtR` holds at every place. -/
theorem simOkAtR_all {w₁ w₂ : World} {κ κ₂ : Place} (hκ : PRel w₂ κ κ₂) : SimOkAtR w₁ w₂ κ κ₂ :=
  ⟨if hgv : κ.expr.IsGiven then rest_pass_given hgv hκ else fun r r' _ => rest_pass hgv hκ r r'⟩

end Lemma.Ir
