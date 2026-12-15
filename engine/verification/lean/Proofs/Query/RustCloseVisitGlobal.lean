module
public import Proofs.Query.RustCloseGlobalRead
public import Proofs.Query.RustCloseGlobalsRun
public import Proofs.Query.RustWorldGlobalExact

/-! Part C10a of goal 5, run 6: **the branch of the global reads of `Machine::visit`**: for a
visited open `given` `π` (the canonical place of a place asked for), `World::global_reads` of its
member (`global_reads_spec`, over the tables of the run that extend the table of the call), then
`Machine::globals` of the `Globals` (`globals_specL`, its places asked for by `globals_asked`). The
closure grows (`AExt`, `WorkMet`), every place met new is asked for and met in a node of its
innermost root, and every global read of `π` that the closure follows is a place of a node at the
end of a walk from node 0, renamed to the root that walk spells (the field `globals` of
`ClosedCore`).

The runs are those of the entry `π₀`: the places asked for `GA w π₀` (`Asked`, which is `QAsk` for
the run of `query`) and the tables `GR w π₀` (`Demand.Run`, `QRun`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-- The places asked for in the run of the entry `π₀`. -/
abbrev GA (w : World) (π₀ : Place) : List Key → Place → Prop := fun T ρ => Asked w T π₀ ρ

/-- The tables of the run of the entry `π₀`. -/
abbrev GR (w : World) (π₀ : Place) : List Key → Prop := Demand.Run w (GA w π₀)

/-- **A place met new by the global reads of `π`**: asked for at every table after `T`, and the
canonical place of a place asked for there (its global read), met in a node with no entry whose root is its innermost root and a prefix of its path, a place of the
table. -/
def GlobalMet (w : World) (π₀ : Place) (T : List Key) (ps : List Place) (a : AClosed) (n : Nat)
    (σ : Place) : Prop :=
  (∀ T'', T <+: T'' → Asked w T'' π₀ σ ∧ ∃ τ, Asked w T'' π₀ τ ∧ Done w T'' τ σ) ∧
    Innermost (Place.path σ) (a.base n).length ∧
    a.base n <+: Place.path σ ∧ a.entry n = none ∧ σ ∈ ps

/-- **A class edge of the closure** (`class_edge` of a `Globals` of the walk): between nodes, with a
path, from a root (or the empty key) whose path leads to a root of the class of the root of the node
it enters, which has no entry. -/
def ClassEdgeOK (w : World) (a : AClosed) (e : Nat × Key × Nat) : Prop :=
  e.1 < a.nodes ∧ e.2.2 < a.nodes ∧ e.2.1 ≠ [] ∧
    (∃ dd, IsRoot w (a.base e.1 ++ e.2.1) dd ∧ OneClass w (a.base e.1 ++ e.2.1) (a.base e.2.2) dd) ∧
    a.entry e.2.2 = none

/-- A place of a `Globals` is a global read when the place with its innermost root swapped for a
root of its class (or the empty key for itself) is. -/
theorem globalRead_unswap (E : Demand.Env w A L) {F C : Key}
    (h : (F = [] ∧ C = []) ∨ ∃ dd, OneClass w C F dd) {d l : Nat} {σ : Place}
    (hg : GlobalRead w d l (rP (swapK F C) σ)) : GlobalRead w d l σ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨dd, hc⟩
  · have hid : swapK ([] : Key) [] = fun k => k := by
      funext k
      rw [swap_one (List.nil_prefix)]
      simp
    rw [hid, Closure.rP_id] at hg
    exact hg
  · have h1 := globalRead_swap E hc.symm hg
    rwa [rP_rP (E.wlaws hc.symm).laws.inv] at h1

end Lemma.Link.QueryClose
