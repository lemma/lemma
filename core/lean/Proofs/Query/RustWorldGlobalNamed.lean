module
public import Proofs.Query.RustWorldGlobalUnits
public import Proofs.Query.RustWorldGlobalReads

/-! Part C9d of goal 5, toward the completeness of `World::global_reads_of`: a unit that a value of
the shape of a member names is one of `nameable_units`, and `NUGate` holds (`named_units`). A value
of a shape of amounts names what an amount of its dimension names (`names_amount`), and the
dimension of such an amount is in the integer span of the dimensions of the measures of the units
it names (`nuGate_member`, the forward direction of `Hnf.nameable_iff` without a row key). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Hnf

/-- **A value of a shape names what an amount of the dimension of its type names.** -/
theorem names_amount {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv) :
    ∀ {f : Key × Nat × Nat × Int}, rv.Names f → ∃ dim n fs, amountDim T = some dim ∧
      Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧ f ∈ fs := by
  induction h with
  | @amount n fs dim hn hf hu hd =>
    intro f hnm
    cases hnm with
    | amount hm => exact ⟨dim, n, fs, rfl, .amount hn hf hu hd, hm⟩
  | @range r a b _ _ iha ihb =>
    intro f hnm
    have key : ∀ {dim : Dimension}, amountDim (.elem r.elem) = some dim →
        amountDim (.elem (.range r)) = some dim := by
      intro dim h
      rcases r with _ | ⟨_ | dm⟩ <;>
        simp_all [amountDim, amountElemDim, RangeOf.elem]
    cases hnm with
    | rangeLo h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := iha h
      exact ⟨dim, n, fs, key h1, h2, h3⟩
    | rangeHi h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := ihb h
      exact ⟨dim, n, fs, key h1, h2, h3⟩
  | @list e items _ _ ih =>
    intro f hnm
    cases hnm with
    | item hx h =>
      obtain ⟨dim, n, fs, h1, h2, h3⟩ := ih _ hx h
      exact ⟨dim, n, fs, by simpa [amountDim] using h1, h2, h3⟩
  | _ => intro f hnm; cases hnm

/-- **The dimension of an amount of the shape of a member is in the span of the dimensions of the
measures of `nameable_units`** (the forward direction of `nameable_iff`, without a row key). -/
theorem nuGate_member (c : Ctx) {d l : Nat} {dim : Dimension} {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)}
    (hsh : Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs)) :
    member (unitVectors c.prog c.ann d l dim) (unitTarget c.prog c.ann d l dim) = true := by
  have hms := mem_unitMeasures c d l
  unfold unitVectors unitTarget
  rw [member_iff_width _ _ (unitAxes c.prog c.ann d l dim).length (by simp), range_get_eq_rowSet,
    vec_axes]
  have hrow : ∀ m ∈ unitMeasures c.prog c.ann d l, dense (unitAxes c.prog c.ann d l dim)
      (c.prog.dim m) ∈ rowSet (unitAxes c.prog c.ann d l dim).length
        ((unitMeasures c.prog c.ann d l).map fun m =>
          (unitAxes c.prog c.ann d l dim).map fun i => c.prog.dim m i) := by
    intro m hm
    exact ⟨_, List.mem_map_of_mem hm, vec_axes _ _⟩
  generalize unitAxes c.prog c.ann d l dim = ax at hrow ⊢
  cases hsh with
  | amount h hf hu hd =>
    rw [← hd, Program.factorsDim]
    clear hd hf
    induction fs with
    | nil => simp
    | cons f fs ih =>
      rw [List.map_cons, List.sum_cons, map_add, map_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (ih fun g hg => hu g (by simp [hg]))
      obtain ⟨dd, e, h1, h2, h3⟩ := hu f (by simp)
      exact hrow _ ((hms _).2 ⟨_, _, dd, e, h1, h2, h3⟩)

/-- **A unit that a value of the shape of a member names is one of `nameable_units`, and
`NUGate` holds.** -/
theorem named_units {w : World} {d l : Nat} {f : Key × Nat × Nat × Int}
    (h : NamedUnit w d l f) :
    NUGate w.ctx.prog w.ctx.ann d l ∧ ∃ dd, w.ctx.evidence.site f.1 = some dd ∧
      (dd, f.2.1, f.2.2.1) ∈ nameableUnits w.ctx.prog w.ctx.ann d l := by
  obtain ⟨D, m, rv, hD, hm, hsh, hn⟩ := h
  obtain ⟨dim, n, fs, hdim, hsh', hf⟩ := names_amount hsh hn
  refine ⟨⟨D, m, dim, hD, hm, hdim, nuGate_member w.ctx hsh'⟩, ?_⟩
  cases hsh' with
  | amount _ _ hu _ =>
    obtain ⟨dd, e, h1, h2, h3⟩ := hu f hf
    exact ⟨dd, h1, (mem_nameableUnits w.ctx d l _).mpr ⟨f.1, ⟨dd, e, h1, h2, h3⟩, h1⟩⟩

end Lemma.Link.QueryWorld
