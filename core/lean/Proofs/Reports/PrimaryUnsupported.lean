module

public import Specification.Ir.Reports
public import Proofs.Plan.TypingLeastNarrow

/-! `ReportsPrimary`: what `Ranked.Unsupported` says of the typing at its node, for a node that is no
projection. A rule of the ranking that asks a typing is not derivable at the node only if the
expression there has no type at all. -/

@[expose] public section

namespace Lemma.Ir

namespace Primary

open Classical

variable {P : Program}

/-- A list operator that has a type has an operand of a list type and a body that has a type in the
scope of an element. -/
theorem typed_body {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) {l b : Expr}
    (hb : e.bodyOp? = some (l, b)) :
    ∃ E T₀, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T₀ := by
  induction h with
  | sub _ _ _ ih => exact ih hb
  | map hl hb' => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hb'⟩
  | filter hl hc => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hc⟩
  | sort hl hk _ => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hk⟩
  | find hl hc => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hc⟩
  | any hl hc => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hc⟩
  | all hl hc => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hc⟩
  | sum hl hb' _ _ => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hb'⟩
  | product hl hb' _ => simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact ⟨_, _, hl, hb'⟩
  | _ => simp [Expr.bodyOp?] at hb

/-- A `unit` that has a type has factors that are instances of some definitions. -/
theorem typed_unit {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) {fs : List (Expr × Nat × Nat × Int)}
    (he : e = .unit fs) :
    ∃ ss : List (Finset Nat), ss.length = fs.length ∧
      ∀ p ∈ fs.zip ss, Typed P Γ p.1.1 (.elem (.inst p.2)) := by
  induction h with
  | sub _ _ _ ih => exact ih he
  | unit hne hf hss hi ht hone hd hw =>
    injection he with he; subst he
    exact ⟨_, hss, hi⟩
  | _ => simp at he

/-- A `unique` or an `index` that has a type has an operand that is a list of instances or rows. -/
theorem typed_keyed {Γ : Scope} {e x : Expr} {T : Ty} (h : Typed P Γ e T)
    (he : e = .unique x ∨ e = .index x) :
    ∃ E s, Typed P Γ x (.list E) ∧ E.instDefs = some s := by
  induction h with
  | sub _ _ _ ih => exact ih he
  | unique hl hs hk =>
    rcases he with he | he
    · injection he with he; subst he; exact ⟨_, _, hl, hs⟩
    · simp at he
  | index hl hs hk hw =>
    rcases he with he | he
    · simp at he
    · injection he with he; subst he; exact ⟨_, _, hl, hs⟩
  | _ => simp at he

/-- At a node that is no projection, `Ranked.Unsupported` says that the expression has no type in the
scope: the cause is a typing that the rule asks and the node has not. -/
theorem unsupported_not_has {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    (hΓ : Scope.WF P Γ) (hu : Ranked.Unsupported P A Γ e a) (hp : ∀ x l s T, e ≠ .project x l s T) :
    ¬ Typed.Has P Γ e := by
  rintro ⟨T, hT⟩
  rcases hu with ⟨x, l, s, T', he, -⟩ | ⟨fs, he, hn⟩ | ⟨l, b, hb, hn⟩ | ⟨x, he, hn⟩
  · exact hp x l s T' he
  · obtain ⟨ss, hss, hi⟩ := typed_unit hT he
    refine hn (Typing.zip_choice (fun (f : Expr × Nat × Nat × Int) s =>
      ∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s) fs fun f hf => ?_)
    obtain ⟨s, hs⟩ := Typing.zip_choice_of (fun (f : Expr × Nat × Nat × Int) s =>
      Typed P Γ f.1 (.elem (.inst s))) fs ss hss hi f hf
    obtain ⟨E', s', hL, hs', -⟩ := Typing.Typed.least_instDefs hΓ hs (s := s) rfl
    exact ⟨s', E', hL, hs'⟩
  · obtain ⟨E, T₀, h1, h2⟩ := typed_body hT hb
    exact hn ⟨E, T₀, h1, h2⟩
  · obtain ⟨E, s, h1, h2⟩ := typed_keyed hT he
    obtain ⟨E', s', hL, hs', -⟩ := Typing.Typed.leastElem_instDefs hΓ h1 h2
    exact hn ⟨E', s', hL, hs'⟩

end Primary

end Lemma.Ir
