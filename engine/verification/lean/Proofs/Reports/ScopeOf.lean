module

public import Specification.Ir.Reports
public import Proofs.Plan.TypingLeastNarrow

/-! The scope of a body of a list operator, for the reports (package Q6). The binder of a body has
any element type `E` such that the operand is typed at `list E`; a body typed in the scope of a larger
`E` is typed in the scope of a smaller one (`Typed.mono_binder`, `Ranked.mono_binder`), so that the
scope of the least element type (`Typed.LeastElem`) is the one that decides. -/

@[expose] public section

namespace Lemma.Ir

open Classical
open Lemma.Ir.Typing

/-! ## Q-a: the typing is monotone in the binder type -/

/-- Q-a. A body typed with a binder of the type `E1` is typed, at the same type, with a binder of a
type `E0` below `E1`. It needs the scope and `E1` to be well formed: `Typed.binder` has no `hw`, and
`Typed.sub` asks one of the type it serves (`Typed.mono_binder_needs_wf` below). -/
theorem Typed.mono_binder {P : Program} {Γ : Scope} {b : Expr} {T : Ty} {E0 E1 : Elem}
    (hs : Elem.Sub E0 E1) (hΓ : Scope.WF P Γ) (hE : Elem.WF P Γ.definition E1)
    (h : Typed P (Γ.push (.elem E1)) b T) : Typed P (Γ.push (.elem E0)) b T :=
  Typed.narrow h _ (scopeLe_push (scopeLe_refl Γ) hs) (scopeWF_push hΓ hE)

/-- The same, for a body typed in a scope where the operand is typed at `list E1`: the well
formedness of `E1` follows (`Typed.wf`). -/
theorem Typed.mono_binder_of_operand {P : Program} {Γ : Scope} {l b : Expr} {T : Ty} {E0 E1 : Elem}
    (hs : Elem.Sub E0 E1) (hΓ : Scope.WF P Γ) (hl : Typed P Γ l (.list E1))
    (h : Typed P (Γ.push (.elem E1)) b T) : Typed P (Γ.push (.elem E0)) b T :=
  Typed.mono_binder hs hΓ (Typed.wf hl hΓ) h

/-- A typing of a `binder` is the binder's type, or one above it that is well formed. -/
theorem Typed.binder_inv {P : Program} {Γ : Scope} {k : Nat} {T : Ty}
    (h : Typed P Γ (.binder k) T) :
    ∃ T0, Γ.binders[k]? = some T0 ∧ (T0 = T ∨ (Ty.Sub T0 T ∧ Ty.WF P Γ.definition T)) := by
  generalize he : Expr.binder k = e at h
  induction h with
  | sub _ hs hw ih =>
    obtain ⟨T0, h0, h1⟩ := ih he
    refine ⟨T0, h0, Or.inr ⟨?_, hw⟩⟩
    rcases h1 with rfl | ⟨h2, _⟩
    · exact hs
    · exact tySub_trans h2 hs
  | binder hb =>
    cases he
    exact ⟨_, hb, Or.inl rfl⟩
  | _ => cases he

/-- Without the well formedness of `E1` the statement is false: in a program with no definition, a
body `binder 0` typed with the binder `inst {0}` is not typed so with the binder `inst ∅` below it. -/
theorem Typed.mono_binder_needs_wf :
    ∃ (P : Program) (Γ : Scope) (b : Expr) (T : Ty) (E0 E1 : Elem),
      Elem.Sub E0 E1 ∧ Scope.WF P Γ ∧ ¬ Elem.WF P Γ.definition E1 ∧
      Typed P (Γ.push (.elem E1)) b T ∧ ¬ Typed P (Γ.push (.elem E0)) b T := by
  refine ⟨⟨[], [], 0⟩, ⟨0, []⟩, .binder 0, .elem (.inst {0}), .inst ∅, .inst {0},
    Elem.Sub.inst (Finset.empty_subset _), fun T hT => by simp at hT, ?_,
    Typed.binder (by simp [Scope.push]), ?_⟩
  · intro h
    simp [Elem.WF] at h
  · intro h
    obtain ⟨T0, h0, h1⟩ := Typed.binder_inv h
    simp [Scope.push] at h0
    subst h0
    rcases h1 with h1 | ⟨_, hw⟩
    · simp at h1
    · simp [Ty.WF, Elem.WF] at hw

/-! ## Q-b: the ranking is monotone in the binder type -/

/-- A ranking in a scope is a ranking in a scope below it. -/
theorem Ranked.narrow {P : Program} {A : Annotations} {Γb : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {a : Ann} (h : Ranked P A Γb ops e a) :
    ∀ Γs, ScopeLe Γs Γb → Scope.WF P Γb → Scope.WF P Γs → Ranked P A Γs ops e a := by
  induction h with
  | plain hp hl hb _ ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.plain hp hl hb fun p hp' => ih p hp' Γs hle hΓ hΓs
  | name hp hb =>
    intro Γs hle _ _
    exact Ranked.name hp (by rw [hle.1]; exact hb)
  | binder hp h => intro Γs _ _ _; exact Ranked.binder hp h
  | project hp hb _ hd ih =>
    intro Γs hle hΓ hΓs
    refine Ranked.project hp hb (ih Γs hle hΓ hΓs) fun d hd' => ?_
    rcases hd d hd' with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨Typed.narrow h1 Γs hle hΓ, h2⟩
  | apply hl hb _ hk ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.apply hl hb (fun p hp => ih p hp Γs hle hΓ hΓs) hk
  | @unit Γb' ops' fs ss a hl hb _ hss ht hu ih =>
    intro Γs hle hΓ hΓs
    obtain ⟨ss', hss', hq⟩ := zip_choice (fun (f : Expr × Nat × Nat × Int) (s' : Finset Nat) =>
        (∃ E, Typed.Least P Γs f.1 (.elem E) ∧ E.instDefs = some s') ∧
          ∀ d ∈ s', A.unitRank d f.2.1 f.2.2.1 < a.rank) fs (by
      intro f hf
      obtain ⟨s, ⟨E, hL, hs⟩, hus⟩ := zip_choice_of (fun (f : Expr × Nat × Nat × Int) s =>
          (∃ E, Typed.Least P Γb' f.1 (.elem E) ∧ E.instDefs = some s) ∧
            ∀ d ∈ s, A.unitRank d f.2.1 f.2.2.1 < a.rank) fs ss hss
        (fun p hp => ⟨ht p hp, hu p hp⟩) f hf
      obtain ⟨E', s', hL', hs', hsub⟩ := Typed.least_instDefs hΓs (Typed.narrow hL.1 Γs hle hΓ) hs
      exact ⟨s', ⟨E', hL', hs'⟩, fun d hd => hus d (hsub hd)⟩)
    exact Ranked.unit hl hb (fun p hp => ih p hp Γs hle hΓ hΓs) hss'
      (fun p hp => (hq p hp).1) (fun p hp => (hq p hp).2)
  | given hT hl hfb _ ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.given (by rw [hle.1]; exact hT) hl hfb fun p hp => ih p hp Γs hle hΓ hΓs
  | body ho hp hbl hbb _ hT hty _ ihl ihb =>
    intro Γs hle hΓ hΓs
    have hw := Typed.wf hT hΓ
    have hws := hw
    rw [← hle.1] at hws
    exact Ranked.body ho hp hbl hbb (ihl Γs hle hΓ hΓs) (Typed.narrow hT Γs hle hΓ)
      (Typed.narrow hty _ (scopeLe_push_same hle _) (scopeWF_push hΓ hw))
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ hw) (scopeWF_push hΓs hws))
  | keyed hx hp hb _ hT hs hk ih =>
    intro Γs hle hΓ hΓs
    obtain ⟨E', s', hT', hs', hsub⟩ :=
      Typed.leastElem_instDefs hΓs (Typed.narrow hT.1 Γs hle hΓ) hs
    exact Ranked.keyed hx hp hb (ih Γs hle hΓ hΓs) hT' hs'
      (fun d hd => hk d (hsub hd))

/-- Q-b. A body ranked with a binder of the type `E1` is ranked with a binder of a type `E0` below
`E1`, with the same ranks of the binders. -/
theorem Ranked.mono_binder {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {b : Expr} {a : Ann} {E0 E1 : Elem} (hs : Elem.Sub E0 E1) (hΓ : Scope.WF P Γ)
    (hE : Elem.WF P Γ.definition E1) (hE0 : Elem.WF P Γ.definition E0)
    (h : Ranked P A (Γ.push (.elem E1)) ops b a) :
    Ranked P A (Γ.push (.elem E0)) ops b a :=
  Ranked.narrow h _ (scopeLe_push (scopeLe_refl Γ) hs) (scopeWF_push hΓ hE) (scopeWF_push hΓ hE0)

/-! ## Q-c: the least element type of an operand -/

theorem elemSub_antisymm {a b : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b a) : a = b := by
  cases h with
  | refl => rfl
  | inst h1 =>
    cases h' with
    | refl => rfl
    | inst h2 => rw [Finset.Subset.antisymm h1 h2]
  | row h1 => cases h'

/-- The operand is typed at a list exactly when it has a least element type. -/
theorem Typed.exists_leastElem_iff {P : Program} {Γ : Scope} {l : Expr} (hΓ : Scope.WF P Γ) :
    (∃ E, Typed P Γ l (.list E)) ↔ ∃ E0, Typed.LeastElem P Γ l E0 :=
  ⟨fun ⟨_, h⟩ => let ⟨_, E0, _, _, h0⟩ := Typed.exists_leastElem hΓ h; ⟨E0, h0⟩,
    fun ⟨E0, h0⟩ => ⟨E0, h0.1⟩⟩

/-- Q-c, the typing. A body is typed in the scope of some element type of the operand exactly when
it is typed in the scope of the least one. -/
theorem Typed.canonical_iff {P : Program} {Γ : Scope} {l b : Expr} {T : Ty} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (h0 : Typed.LeastElem P Γ l E0) :
    (∃ E, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T) ↔
      Typed P (Γ.push (.elem E0)) b T :=
  ⟨fun ⟨_, hl, hb⟩ => Typed.mono_binder_of_operand (h0.2 _ hl) hΓ hl hb,
    fun hb => ⟨E0, h0.1, hb⟩⟩

/-- Q-c, the typing, for an expression with a body: it has a typed body in some scope exactly when it
has one in the scope of the least element type. -/
theorem Typed.canonical_has_iff {P : Program} {Γ : Scope} {l b : Expr} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (h0 : Typed.LeastElem P Γ l E0) :
    (∃ E T, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T) ↔
      ∃ T, Typed P (Γ.push (.elem E0)) b T :=
  ⟨fun ⟨_, T, hl, hb⟩ => ⟨T, Typed.mono_binder_of_operand (h0.2 _ hl) hΓ hl hb⟩,
    fun ⟨T, hb⟩ => ⟨E0, T, h0.1, hb⟩⟩

/-- An expression typed in `Γ` that has a body has a typed body in the scope of the least element
type of its operand (`Typed.hd`, `hd_body`). -/
theorem Typed.has_body_canonical {P : Program} {Γ : Scope} {e l b : Expr} {T : Ty} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (h : Typed P Γ e T) (hb : e.bodyOp? = some (l, b))
    (h0 : Typed.LeastElem P Γ l E0) : ∃ T', Typed P (Γ.push (.elem E0)) b T' := by
  obtain ⟨T0, hT0, _⟩ := Typed.hd h
  obtain ⟨E, T', h1, h2⟩ := hd_body hT0 hb
  exact ⟨T', Typed.mono_binder_of_operand (h0.2 _ h1) hΓ h1 h2⟩

/-! ### The ranking of a node with a body -/

theorem Expr.plain_bodyOp {e : Expr} (h : e.Plain) : e.bodyOp? = none := by
  cases e <;> simp_all [Expr.Plain, Expr.bodyOp?]

/-- The rule of the ranking of an expression with a body is `Ranked.body`, and nothing else. -/
theorem Ranked.body_iff {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e l b : Expr} {a : Ann} (ho : e.bodyOp? = some (l, b)) :
    Ranked P A Γ ops e a ↔ ∃ al ab, a.parts = [al, ab] ∧ Ann.Below al a ∧ Ann.Below ab a ∧
      Ranked P A Γ ops l al ∧ ∃ E T₀, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T₀ ∧
        Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab := by
  constructor
  · intro h
    cases h with
    | plain hp => rw [Expr.plain_bodyOp hp] at ho; cases ho
    | name => simp [Expr.bodyOp?] at ho
    | binder => simp [Expr.bodyOp?] at ho
    | project => simp [Expr.bodyOp?] at ho
    | apply => simp [Expr.bodyOp?] at ho
    | unit => simp [Expr.bodyOp?] at ho
    | given => simp [Expr.bodyOp?] at ho
    | body ho' hp hbl hbb hl hT hty hb =>
      rw [ho] at ho'
      cases ho'
      exact ⟨_, _, hp, hbl, hbb, hl, _, _, hT, hty, hb⟩
    | keyed hx => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at ho
  · rintro ⟨al, ab, hp, hbl, hbb, hl, E, T₀, hT, hty, hb⟩
    exact Ranked.body ho hp hbl hbb hl hT hty hb

/-- Q-c, the ranking. The body of an operator is ranked in the scope of some element type of the
operand exactly when it has a type and is ranked in the scope of the least one. -/
theorem Ranked.canonical_iff {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {l b : Expr} {ab : Ann} {E0 : Elem} (hΓ : Scope.WF P Γ) (h0 : Typed.LeastElem P Γ l E0) :
    (∃ E T₀, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T₀ ∧
        Ranked P A (Γ.push (.elem E)) ops b ab) ↔
      (∃ T₀, Typed P (Γ.push (.elem E0)) b T₀) ∧ Ranked P A (Γ.push (.elem E0)) ops b ab := by
  constructor
  · rintro ⟨E, T₀, hl, hty, hb⟩
    exact ⟨⟨T₀, Typed.mono_binder_of_operand (h0.2 _ hl) hΓ hl hty⟩,
      Ranked.mono_binder (h0.2 _ hl) hΓ (Typed.wf hl hΓ) (Typed.wf h0.1 hΓ) hb⟩
  · rintro ⟨⟨T₀, hty⟩, hb⟩
    exact ⟨E0, T₀, h0.1, hty, hb⟩

/-- Q-c, the ranking of a node with a body, in the scope of the least element type of its operand. -/
theorem Ranked.body_canonical_iff {P : Program} {A : Annotations} {Γ : Scope}
    {ops : List (Nat × Nat)} {e l b : Expr} {a : Ann} {E0 : Elem} (hΓ : Scope.WF P Γ)
    (ho : e.bodyOp? = some (l, b)) (h0 : Typed.LeastElem P Γ l E0) :
    Ranked P A Γ ops e a ↔ ∃ al ab, a.parts = [al, ab] ∧ Ann.Below al a ∧ Ann.Below ab a ∧
      Ranked P A Γ ops l al ∧ (∃ T₀, Typed P (Γ.push (.elem E0)) b T₀) ∧
        Ranked P A (Γ.push (.elem E0)) ((al.rank, al.layer) :: ops) b ab := by
  rw [Ranked.body_iff ho]
  constructor
  · rintro ⟨al, ab, hp, hbl, hbb, hl, hE⟩
    exact ⟨al, ab, hp, hbl, hbb, hl, (Ranked.canonical_iff hΓ h0).mp hE⟩
  · rintro ⟨al, ab, hp, hbl, hbb, hl, hE⟩
    exact ⟨al, ab, hp, hbl, hbb, hl, (Ranked.canonical_iff hΓ h0).mpr hE⟩

end Lemma.Ir
