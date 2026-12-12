module
public import Proofs.Query.RustCloseGlobals

/-! Part C10a of goal 5, run 3: **`Machine::globals`, its four loops together** (`globals_specL`):
in a step of the world, the closure after `GEdge` and `GMeet`, and every place of the global
reads that the closure follows a place of a node at the end of a walk from node 0 along each path
that the edges spell for its innermost root (`globals_walks`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Ir.Closure Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (X : Nat) (h : ∀ x ∈ l, f x ≤ X) :
    (l.map f).sum ≤ l.length * X := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h y (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]
    omega

/-- The edges loop of `globals` grows the closure (`AExt`). -/
theorem gEdge_aExt {a a1 : AClosed} {Es : List (Key × Key × Key)} {Nd : Nat → Prop} {e : Nat}
    (h : GEdge a Es Nd e a1) : AExt a a1 := by
  refine ⟨h.same.2, h.old.1, fun n hn => ?_, h.edges.1, by rw [h.same.1]⟩
  obtain ⟨e1, e2, e3⟩ := h.old.2 n hn
  exact ⟨e1, e2, by rw [e3]⟩

/-- The edges loop of `globals` meets no place (`WorkMet` with no pair). -/
theorem gEdge_workMet {a a1 : AClosed} {Es : List (Key × Key × Key)} {Nd : Nat → Prop} {e : Nat}
    (h : GEdge a Es Nd e a1) (hpc : pcount a1 = pcount a) (ps : List Place)
    (work : List (Usize × Usize)) : WorkMet ps work work a a1 := by
  refine ⟨[], by simp, by rw [hpc]; simp, by simp, fun n π hn hπ => Or.inl ?_⟩
  by_cases hna : n < a.nodes
  · obtain ⟨-, -, e3⟩ := h.old.2 n hna
    rw [e3] at hπ
    exact ⟨hna, hπ⟩
  · obtain ⟨-, e2, -⟩ := h.fresh n (by omega) hn
    rw [e2] at hπ
    simp at hπ

/-- The meets loop of `globals` grows the closure (`AExt`). -/
theorem gMeet_aExt {a a' : AClosed} {ms : List (Key × Place)} (h : GMeet a ms a') : AExt a a' :=
  ⟨h.same.2.2, h.old.1, h.old.2, by rw [h.same.1], by rw [h.same.2.1]⟩

end Lemma.Link.QueryClose
