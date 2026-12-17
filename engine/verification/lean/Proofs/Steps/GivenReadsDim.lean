module
public import Proofs.Math.UnitProductType
public import Proofs.Steps.GivenReadsRatio
public import Specification.Link.Reads

/-! The dimensions that the outcomes of a reading have are those of its element
type: if the exponents of the type are within `2^40`, so are those of every outcome of a reading of
an item of that type (`Outcome.DimBounded`). -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem gvr_needed_dim {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.DimBounded := by
  unfold Outcome.combined violationOf at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [Outcome.DimBounded]

theorem gvr_raise_dim (c : Ctx) (Φ : Frame) (r : Requirement) : (c.raise Φ r).DimBounded := by
  simp [Ctx.raise, Outcome.DimBounded]

theorem gvr_strict_dim {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hf : ∀ vs o, f vs = some o → o.DimBounded) (h : strict os f = some o) : o.DimBounded := by
  unfold strict at h
  split at h
  · obtain ⟨vs, _, hv⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs o hv
  · exact gvr_needed_dim h

theorem gvr_supplied_dim {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome} (hd : ∀ m, (dim m).natAbs ≤ 2 ^ 40)
    (h : suppliedOut c Φ names n exps dim vs = some o) : o.DimBounded := by
  unfold suppliedOut at h
  split at h
  · split at h
    · rcases symbolicAmount_cases h with ⟨_,_,rfl⟩ | ⟨v,rfl,typed⟩
      · trivial
      cases v with
      | amt _ m =>
        obtain ⟨rfl,_⟩ := typed
        exact hd
      | radical =>
        obtain ⟨rfl,_⟩ := typed
        exact hd
      | _ => exact False.elim typed
    · contradiction
  have h2 := h
  split at h2
  · split at h2
    · simp only [Option.some.injEq] at h2
      subst h2
      split <;> simp_all [Outcome.DimBounded, Value.DimBounded]
    · simp only [Option.some.injEq] at h2
      subst h2
      exact gvr_raise_dim _ _ _
  · simp at h2

theorem gvr_range_dim {xs : List Value} {o : Outcome} (h : rangeOut xs = some o) : o.DimBounded := by
  unfold rangeOut at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    unfold orderedRange
    split <;> simp [Outcome.DimBounded, Value.DimBounded]
  · simp at h

/-- The outcome of the reading of an item of an element type whose exponents are bounded is
bounded. -/
theorem gvr_readsSup_dim {c : Ctx} {M : Memo} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {E : Elem} {x : ReqVal} {rs : List Place} {o : Outcome} (hE : GvDimElem E)
    (h : ReadsSup c M Φ I l Tm (.elem E) x rs o) : o.DimBounded := by
  cases h with
  | wrong _ => exact gvr_raise_dim _ _ _
  | bool => simp [Outcome.DimBounded, Value.DimBounded]
  | num _ => simp [Outcome.DimBounded, Value.DimBounded]
  | text _ => simp [Outcome.DimBounded, Value.DimBounded]
  | amount hs hj hg ho =>
    refine gvr_strict_dim (fun vs o' hv => gvr_supplied_dim ?_ hv) ho
    cases hs with
    | amount _ _ _ hd =>
      rw [hd]
      exact hE
  | ratio hs ho =>
    rw [gvr_mul_nums] at ho
    split at ho
    · simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      simp [Outcome.DimBounded, Value.DimBounded]
    · simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      simp [Ctx.raise, Outcome.DimBounded]
  | range hs ha hb ho => exact gvr_strict_dim (fun vs o' hv => gvr_range_dim hv) ho

end Lemma.Link
