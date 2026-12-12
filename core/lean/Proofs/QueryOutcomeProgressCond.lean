module

public import Proofs.QueryOutcomeProgressTyped
public import Proofs.QueryOutcomeProgressScope
public import Proofs.RankOcc

/-! Part OE of goal 5, run 16: **`CondTyped` holds** (`condTyped`), so `TypedPrefix` holds with no
premise (`typedPrefix`) and `ReachedThrough` follows from typed progress and the world depth
(`reachedThrough_of_progress`).

A boolean of the world at a condition of a reached place is typed: the condition is typed boolean
in one scope whose binders agree, up to `Ty.skel`, with those of a scope of the condition place
(`cond_scope`), and the scopes of one good frame agree (`ScopeSkel.frame_skel`), so every scope of
the place types it boolean (`ScopeSkel.typedP_skel`, `ScopeSkel.skel_boolean`).

- `choose`, `and`, `or`: the condition is in the frame of the place, so the scope of the place
  types the frame of the condition, and the typing of the place types the condition boolean
  (`choose_conds`, `and_parts`, `or_parts`, through `Typed.sub`).
- `find`, `any`, `all`: the occurrence of the condition tied to its frame is the body of the operator
  of the binder its frame adds (`occR_head`), in the scope of an occurrence of the operator with a
  binder of an element type of the operand; the typing of the operator types the condition boolean
  with a binder of an element type of the operand, which agrees with it up to `Ty.skel`
  (`ScopeSkel.typed_skel`).

The condition is a part of the place, so no `given` (`goodP_parts_notGiven`), and typed boolean, so
no application and no size: no place of the walk. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW QueryDepthW.TS QueryDepthW.QueryTwo OutcomeShift ScopeSkel

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Inverting the typing of a condition -/

theorem sub_boolean {T : Ty} (h : Ty.Sub T (.elem .boolean)) : T = .elem .boolean := by
  cases h with
  | refl => rfl
  | elem h => cases h; rfl

/-- An expression typed boolean is no application and no size. -/
theorem typed_bool_shape {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    T = .elem .boolean → (∀ f n args, e ≠ .apply f n args) ∧ (∀ m u, e ≠ .sizeOf m u) := by
  induction h with
  | sub _ hs _ ih => intro hT; subst hT; exact ih (sub_boolean hs)
  | apply => intro hT; cases hT
  | _ =>
    intro _
    refine ⟨?_, ?_⟩
    · intro f n args h; cases h
    · intro m u h; cases h

theorem choose_conds {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ d bs ty, e = .choose d bs ty → ∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | choose _ hc _ _ => intro d bs ty he; cases he; exact hc
  | _ => intro d bs ty he; cases he

theorem and_parts {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ es, e = .and es → ∀ x ∈ es, Typed P Γ x (.elem .boolean) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | «and» hc => intro es he; cases he; exact hc
  | _ => intro es he; cases he

theorem or_parts {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ es, e = .or es → ∀ x ∈ es, Typed P Γ x (.elem .boolean) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | «or» hc => intro es he; cases he; exact hc
  | _ => intro es he; cases he

/-- The condition of `find`, `any` or `all` is typed boolean with a binder of an element type of the
operand. -/
theorem seek_cond {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ l c, (e = .find l c ∨ e = .any l c ∨ e = .all l c) →
      ∃ E, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) c (.elem .boolean) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | find hl hc =>
    intro l c he
    rcases he with he | he | he <;> cases he
    exact ⟨_, hl, hc⟩
  | any hl hc =>
    intro l c he
    rcases he with he | he | he <;> cases he
    exact ⟨_, hl, hc⟩
  | all hl hc =>
    intro l c he
    rcases he with he | he | he <;> cases he
    exact ⟨_, hl, hc⟩
  | _ => intro l c he; rcases he with he | he | he <;> cases he

/-! ## The scope of the operator of the first binder -/

/-- An occurrence tied to operators `e :: oe` is in the scope of an occurrence of `e` with a binder
of an element type of its operand. -/
theorem occR_head {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {x : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow x a) :
    ∀ e oe0, oe = e :: oe0 → ∃ (Γ' : Scope) (ns' : List Nat) (ops' : List (Nat × Nat)) (a' : Ann)
      (l b : Expr) (E : Elem), e.bodyOp? = some (l, b) ∧ OccR P A d Γ' ns' ops' oe0 ow e a' ∧
      Typed P Γ' l (.list E) ∧ Γ = Γ'.push (.elem E) := by
  induction h with
  | member => intro e oe0 he; cases he
  | size => intro e oe0 he; cases he
  | sizeOf => intro e oe0 he; cases he
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body ho hb _ hT _ _ _ =>
    intro e oe0 he
    cases he
    exact ⟨_, _, _, _, _, _, _, hb, ho, hT, rfl⟩
  | fallback _ _ ih => exact ih

theorem SkC.trans {Γ1 Γ2 Γ3 : Scope} (h1 : SkC Γ1 Γ2) (h2 : SkC Γ2 Γ3) : SkC Γ1 Γ3 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem SkC.rfl' {Γ : Scope} : SkC Γ Γ := ⟨rfl, rfl⟩

/-! ## A condition is typed boolean -/

/-- **A condition place of a reached place has a scope typing its frame, and a scope typing it
boolean whose binders agree with it.** -/
theorem cond_scope (H : Hyp w A L) {π ρ : Place} (hπ : GoodP w A π) (hρ : GoodP w A ρ)
    (hC : CondPlace π ρ) :
    ∃ d0 Γ0 ns0 a0 Γ1, PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0 ∧ SkC Γ0 Γ1 ∧
      Typed w.ctx.prog Γ1 ρ.expr (.elem .boolean) := by
  have hFρ := goodP_frame hρ
  obtain ⟨⟨r0, l0, d0, Γ0, ns0, ops0, a0, -, hocc0, hfr0, -⟩, -⟩ := hρ
  have h0 : PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0 := ⟨hocc0.toOcc, hfr0⟩
  -- the scope of the place `π`, for the conditions in its frame
  have same : ρ.frame = π.frame →
      (∀ {Γ T}, Typed w.ctx.prog Γ π.expr T → Typed w.ctx.prog Γ ρ.expr (.elem .boolean)) →
      ∃ d0 Γ0 ns0 a0 Γ1, PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0 ∧ SkC Γ0 Γ1 ∧
        Typed w.ctx.prog Γ1 ρ.expr (.elem .boolean) := by
    intro hfe hinv
    obtain ⟨⟨r1, l1, d1, Γ1, ns1, ops1, a1, -, hocc1, hfr1, -⟩, -⟩ := hπ
    have hnsz : ¬ π.expr.IsSizeOf := by
      cases hC <;> simp [Expr.IsSizeOf]
    obtain ⟨T, hT⟩ := occTyped w.ctx A L d1 Γ1 ns1 _ a1 H.setup hocc1.toOcc hnsz
    rw [← hfe] at hfr1
    exact ⟨d0, Γ0, ns0, a0, Γ1, h0,
      frame_skel (sizeOf ρ.frame + 1) _ (by omega) hFρ _ _ _ _ hfr0 hfr1
        (occ_elemScope hocc0.toOcc) (occ_elemScope hocc1.toOcc), hinv hT⟩
  -- the scope of the operator of the binder that the frame of the condition adds
  have seek : ∀ (op l c : Expr), (op = .find l c ∨ op = .any l c ∨ op = .all l c) →
      ρ.expr = c → (∃ oe0, ρ.frame.operators = op :: oe0) →
      ∃ d0 Γ0 ns0 a0 Γ1, PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0 ∧ SkC Γ0 Γ1 ∧
        Typed w.ctx.prog Γ1 ρ.expr (.elem .boolean) := by
    intro op l c hop hc ⟨oe0, hoe⟩
    obtain ⟨Γ', ns', ops', a', l', b', E, hb, ho', hT', hΓ⟩ := occR_head hocc0 op oe0 hoe
    have hlb : l' = l ∧ b' = c := by
      rcases hop with rfl | rfl | rfl <;> simp [Expr.bodyOp?] at hb <;> exact ⟨hb.1.symm, hb.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hlb
    have hnsz : ¬ op.IsSizeOf := by rcases hop with rfl | rfl | rfl <;> simp [Expr.IsSizeOf]
    obtain ⟨T, hT⟩ := occTyped w.ctx A L _ Γ' ns' _ a' H.setup ho'.toOcc hnsz
    obtain ⟨E', hl', hc'⟩ := seek_cond hT l' b' hop
    have hs := typed_skel hT' hl' SkC.rfl'
    simp only [Ty.skel, Ty.list.injEq] at hs
    refine ⟨d0, Γ0, ns0, a0, Γ'.push (.elem E'), h0, ?_, hc ▸ hc'⟩
    rw [hΓ]
    exact SkC.push SkC.rfl' (by simp [Ty.skel, hs])
  cases hC with
  | choose hb =>
    exact same rfl fun hT => choose_conds hT _ _ _ rfl _ hb
  | «and» he => exact same rfl fun hT => and_parts hT _ rfl _ he
  | «or» he => exact same rfl fun hT => or_parts hT _ rfl _ he
  | find => exact seek _ _ _ (Or.inl rfl) rfl ⟨_, rfl⟩
  | any => exact seek _ _ _ (Or.inr (Or.inl rfl)) rfl ⟨_, rfl⟩
  | all => exact seek _ _ _ (Or.inr (Or.inr rfl)) rfl ⟨_, rfl⟩

/-- **A boolean is typed at a place of a good frame typed boolean in a scope that agrees with one of
its scopes.** -/
theorem outAll_bool_skel {ρ : Place} (hF : GoodF w A ρ.frame) {d0 : Nat} {Γ0 Γ1 : Scope}
    {ns0 : List Nat} {a0 : Ann} (h0 : PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0) (hS : SkC Γ0 Γ1)
    (t1 : Typed w.ctx.prog Γ1 ρ.expr (.elem .boolean)) (x : Bool) : OutAll w A ρ (.bool x) :=
  outAll_of fun d Γ ns a hP T hT => by
    have hc := frame_skel (sizeOf ρ.frame + 1) _ (by omega) hF _ _ _ _ hP.2 h0.2
      (occ_elemScope hP.1) (occ_elemScope h0.1)
    rw [skel_boolean (typedP_skel hT t1 (SkC.trans hc hS))]
    exact ValTyW.scalar (E := .boolean) trivial

theorem condPlace_part {π ρ : Place} (h : CondPlace π ρ) : ρ.expr ∈ π.expr.parts := by
  cases h with
  | choose hb =>
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨_, hb, by simp⟩
  | «and» he => simpa [Expr.parts] using he
  | «or» he => simpa [Expr.parts] using he
  | find => simp [Expr.parts]
  | any => simp [Expr.parts]
  | all => simp [Expr.parts]

/-- **`CondTyped` holds.** -/
theorem condTyped : CondTyped w A := by
  intro π ρ x hπ hρ hC hm
  obtain ⟨L, H⟩ := reached_hyp hπ
  have hgπ := reached_good hπ
  have hgρ := reached_good hρ
  have hng := goodP_parts_notGiven H hgπ ρ.expr (condPlace_part hC)
  obtain ⟨d0, Γ0, ns0, a0, Γ1, h0, hS, t1⟩ := cond_scope H hgπ hgρ hC
  obtain ⟨hna, hns⟩ := typed_bool_shape t1 rfl
  have hall := outAll_bool_skel (goodP_frame hgρ) h0 hS t1 x
  refine ⟨hm, fun v hv => by cases hv; exact hall, fun m u v he _ => absurd he (hns m u), ?_⟩
  intro hw
  rcases hw with ⟨f, n, args, he⟩ | ⟨l, fb, he, -⟩
  · exact absurd he (hna f n args)
  · exact absurd (he ▸ trivial : ρ.expr.IsGiven) hng

/-- **`TypedPrefix` holds.** -/
theorem typedPrefix : TypedPrefix w A := typedPrefix_of_cond condTyped

/-- **`ReachedThrough` from typed progress and the world depth.** -/
theorem reachedThrough_of_progress (hP : WorldProgressTyped w A) (hD : WorldDepth w A) :
    ReachedThrough w A :=
  reachedThrough_of_cond hP condTyped hD

end OutcomeReach

end Lemma.Ir
