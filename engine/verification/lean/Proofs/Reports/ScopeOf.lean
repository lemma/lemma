module

public import Specification.Ir.Reports
public import Proofs.Plan.TypingLeastNarrow
public import Proofs.Plan.RankingInv
public import Proofs.Plan.RankingNarrow

/-! The scope of a body of a list operator, for the reports. The binder of a body has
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
`Typed.sub` asks one of the type it serves. -/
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

/-! ## Q-c: the least element type of an operand -/

/-- The operand is typed at a list exactly when it has a least element type. -/
theorem Typed.exists_leastElem_iff {P : Program} {Γ : Scope} {l : Expr} (hΓ : Scope.WF P Γ) :
    (∃ E, Typed P Γ l (.list E)) ↔ ∃ E0, Typed.LeastElem P Γ l E0 :=
  ⟨fun ⟨_, h⟩ => let ⟨_, E0, _, _, h0⟩ := Typed.exists_leastElem hΓ h; ⟨E0, h0⟩,
    fun ⟨E0, h0⟩ => ⟨E0, h0.1⟩⟩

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

end Lemma.Ir
