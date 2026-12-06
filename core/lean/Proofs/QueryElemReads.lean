module
public import Proofs.QueryDepthW

/-! The reads by which the rules of `ElemFrom` take an element (`Specification/Ir/QueryWorld.lean`):
`picked`, `head`, `tail`, `found` and `fallback` take it from a place that the rule of the place
may read (`MayRead'`), and `head`, `tail`, `found` from an element that the lists of their list
may hold. So every element of a place is one of a list it may have, of `map` at the unknown element,
or one of a place it may read (`elems_cover`). -/

@[expose] public section

namespace Lemma.Ir

namespace ElemReads

open Classical

variable {w : World}

/-- The memo with one outcome. -/
noncomputable def single (ρ : Place) (o : Outcome) : Memo := fun r => if r = ρ then some o else none

theorem single_self (ρ : Place) (o : Outcome) : single ρ o ρ = some o := by simp [single]

theorem single_reads {ρ : Place} {o : Outcome} (h : MayOut w ρ o) (rs : List Place) :
    ∀ r ∈ rs, ∀ o', single ρ o r = some o' → MayOut w r o' := by
  intro r _ o' hM
  unfold single at hM
  split at hM
  · rename_i hr; subst hr; cases hM; exact h
  · cases hM

/-! ## 1. The new rules give the premises of the approved ones -/

/-- `picked`: its element is read by `MayRead'.pick`. -/
theorem picked_read {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome}
    (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
    (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) : MayRead' w ⟨Φ, x⟩ ⟨Ψ, e⟩ :=
  MayRead'.pick hx h₁ hp hl

/-- `head`: its element is an element of its list, read by `AStep.head`. -/
theorem head_read {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts))
    (ho : MayOut w ⟨Ψ, e⟩ o) :
    ElemFrom w ⟨Φ, l⟩ (.pending e Ψ) ∧ MayRead' w ⟨Φ, .first l⟩ ⟨Ψ, e⟩ :=
  ⟨.list hl hv List.mem_cons_self,
    MayRead'.step (AStep.head (M := single ⟨Ψ, e⟩ o) hl hv (.pending (single_self _ _)))
      (single_reads ho _) (by simp)⟩

/-- `tail`: its element is an element of its list, read by `AStep.tail`. -/
theorem tail_read {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o) :
    ElemFrom w ⟨Φ, l⟩ (.pending e Ψ) ∧ MayRead' w ⟨Φ, .last l⟩ ⟨Ψ, e⟩ :=
  ⟨.list hl hv (List.mem_of_getLast? hlt),
    MayRead'.step (AStep.tail (M := single ⟨Ψ, e⟩ o) hl hv hlt (.pending (single_self _ _)))
      (single_reads ho _) (by simp)⟩

/-- `found`: the rule `AStep.found` that takes its element, with the memo of the element. -/
theorem found_aStep {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    {k : Nat} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ))
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    AStep w (single ⟨Ψ, e⟩ o) ⟨Φ, .find l cond⟩
      ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ [⟨Ψ, e⟩]) o :=
  AStep.found hl hv hk hf hc (.pending (single_self _ _)) hch

/-- `found`: its element is an element of its list, read by `AStep.found`. -/
theorem found_read {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    {k : Nat} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ))
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
    (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) :
    ElemFrom w ⟨Φ, l⟩ (.pending e Ψ) ∧ MayRead' w ⟨Φ, .find l cond⟩ ⟨Ψ, e⟩ :=
  ⟨.list hl hv (List.mem_of_getElem? hk),
    MayRead'.step (found_aStep hl hv hk hf hc hch) (single_reads ho _) (by simp)⟩

/-- `fallback`: its fallback is read by `Step.givenFallback`. -/
theorem fallback_read {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
    (ho : MayOut w ⟨Φ, e⟩ o) : MayRead' w ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩ :=
  MayRead'.step (AStep.step (M := single ⟨Φ, e⟩ o) (Step.givenFallback hb hr (single_self _ _))
      (by rintro ⟨k, hk, -⟩; cases hk) (by intro l b h; simp [Expr.bodyOp?] at h)
      (MayOut.depth ho))
    (single_reads ho _) (by simp)

/-- The elements of a place, by the rule that passes them on: of a list it may have, of `map` at the
unknown element, or of a place that it may read. The shape of `fin_elems_cover`
(`Proofs/QueryFiniteParts.lean`) holds in the new world. -/
theorem elems_cover {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    (∃ v ts, MayOut w π (.val v) ∧ v.asList? = some ts ∧ t ∈ ts) ∨
    (∃ l b, π.expr = .map l b ∧ t = .pending b (π.frame.extend (.map l b) (.pending l π.frame) 0)) ∨
    (∃ ρ, MayRead' w π ρ ∧ ElemFrom w ρ t) := by
  cases h with
  | list h hv ht => exact Or.inl ⟨_, _, h, hv, ht⟩
  | map _ _ => exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
  | pass hr _ ht => exact Or.inr (Or.inr ⟨_, hr, ht⟩)
  | member _ _ _ hr ht => exact Or.inr (Or.inr ⟨_, hr, ht⟩)
  | picked hx h₁ hp hl ht => exact Or.inr (Or.inr ⟨_, picked_read hx h₁ hp hl, ht⟩)
  | head hl hv ho ht => exact Or.inr (Or.inr ⟨_, (head_read hl hv ho).2, ht⟩)
  | tail hl hv hlt ho ht => exact Or.inr (Or.inr ⟨_, (tail_read hl hv hlt ho).2, ht⟩)
  | found hl hv hk hf hc hch ho ht =>
    exact Or.inr (Or.inr ⟨_, (found_read hl hv hk hf hc hch ho).2, ht⟩)
  | fallback hb hr ho ht => exact Or.inr (Or.inr ⟨_, fallback_read hb hr ho, ht⟩)

end ElemReads

end Lemma.Ir
