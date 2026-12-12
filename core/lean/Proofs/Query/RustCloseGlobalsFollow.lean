module
public import Proofs.Query.RustCloseGlobalsMeet
public import Proofs.Query.RustWorldGlobalChild
public import Proofs.Query.RustWorldGlobalPlaces
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.RustMustUnion

/-! Part C10a of goal 5, run 3: **the first loop of `Machine::globals`**: each place of the global
reads that the closure follows (`follows`), paired with the path of its innermost root (`met`),
and the nonempty roots once (`needed`). Each turn is a step of the world, its measure grown by at
most `gF`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {wid : Bool} {G : List Key → Prop}

/-- The bound of the measure of the world after `follows`. -/
noncomputable def folF (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  recF g (canF gE D x) + canF gE D x

/-- The bound of the measure of the world after one turn of the first loop of `globals`:
`follows`, then `path_of`. -/
noncomputable def gF (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  stepF g (folF gE g D x)

/-- **A pair met by the first loop of `globals`**: a place of `P` (in the table `ps`) that the
closure follows, with its innermost root. -/
def MetOf (w : World) (kind : ClosureKind) (ps : List Place) (P : List Nat) (m : Key × Place) :
    Prop :=
  ∃ x ∈ P, ∃ n, ps[x]? = some m.2 ∧ Innermost (Place.path m.2) n ∧
    m.1 = (Place.path m.2).take n ∧ Closure.Follows w kind m.2

/-- The roots `needed` of the Rust: the nonzero roots of `met`, once each. -/
def NeededOf (met : List (Usize × Usize)) (needed : List Usize) : Prop :=
  needed.Nodup ∧ ∀ k, k ∈ needed ↔ k ≠ 0#usize ∧ ∃ c, (k, c) ∈ met

theorem neededOf_snoc {met : List (Usize × Usize)} {needed : List Usize} (h : NeededOf met needed)
    {root c : Usize} (hr : root = 0#usize ∨ root ∈ needed) :
    NeededOf (met ++ [(root, c)]) needed := by
  refine ⟨h.1, fun k => ?_⟩
  rw [h.2 k]
  constructor
  · rintro ⟨hk, c', hc'⟩; exact ⟨hk, c', List.mem_append_left _ hc'⟩
  · rintro ⟨hk, c', hc'⟩
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact ⟨hk, c', hc'⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hc'
      obtain ⟨rfl, -⟩ := hc'
      rcases hr with hr | hr
      · exact absurd hr hk
      · exact (h.2 k).mp hr

theorem neededOf_push {met : List (Usize × Usize)} {needed : List Usize} (h : NeededOf met needed)
    {root c : Usize} (hr : ¬ root = 0#usize) (hin : root ∉ needed) :
    NeededOf (met ++ [(root, c)]) (needed ++ [root]) := by
  refine ⟨List.nodup_append.mpr ⟨h.1, by simp, by simpa using fun x hx (e : x = root) => hin (e ▸ hx)⟩,
    fun k => ?_⟩
  simp only [List.mem_append, List.mem_singleton, h.2 k]
  constructor
  · rintro (⟨hk, c', hc'⟩ | rfl)
    · exact ⟨hk, c', Or.inl hc'⟩
    · exact ⟨hr, c, Or.inr rfl⟩
  · rintro ⟨hk, c', hc' | hc'⟩
    · exact Or.inl ⟨hk, c', hc'⟩
    · simp only [Prod.mk.injEq] at hc'
      exact Or.inr hc'.1

theorem need_le_met {met : List (Usize × Usize)} {needed : List Usize} (h : NeededOf met needed) :
    needed.length ≤ met.length := by
  have hsub : needed ⊆ met.map (·.1) := fun k hk => by
    obtain ⟨-, c, hc⟩ := (h.2 k).mp hk
    exact List.mem_map.mpr ⟨_, hc, rfl⟩
  have := (List.subperm_of_subset h.1 hsub).length_le
  simpa using this

end Lemma.Link.QueryClose
