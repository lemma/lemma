module

public import Proofs.Query.WorldForce
public import Proofs.Steps.ListsFrame

/-! **The heap in the rules of `World::compute`**: a rule that only adds cells, and the id of a thunk
added to a set. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The heap -/

theorem At.exprs (A : At nodes c w R E id.val π pi W heap ps) : WfExprs nodes := by
  rw [← A.known.core.nodesEq]; exact A.known.core.wfCtx.1.1

/-- A rule that only adds cells to the heap. -/
theorem At.grew (A : At nodes c w R E id.val π pi W heap ps) {heap' : eval.heap.Heap} {k : Nat}
    (h : Grew nodes heap heap' k) :
    Move nodes c w id.val W heap ps W heap' ps 0 ∧ At nodes c w R E id.val π pi W heap' ps :=
  A.grow h.1 h.2.1 (h.2.2.2 A.known.core.small)

theorem Fit.grew {heap' : eval.heap.Heap} {j k : Nat} (h : Fit heap j)
    (hg : Grew nodes heap heap' k) : Fit heap' (j + k) := by
  have := hg.2.2.1
  unfold Fit at *; omega

theorem Fit.mono {j k : Nat} (h : Fit heap j) (hk : j ≤ k) : Fit heap k := by
  unfold Fit at *; omega

theorem Fit.room {j : Nat} (h : Fit heap j) (hj : j ≤ 2 ^ 20) :
    heap.cells.val.length + 2 ≤ Usize.max := by
  have := usize_big; unfold Fit at h; omega

/-- `IdSet::insert` of the id of a thunk. -/
theorem ThunksOf.insert {s : eval.query.table.IdSet} {E : Thunk → Prop}
    (h : ThunksOf nodes heap s E) {i : Usize} {t : Thunk} (hi : ThunkRep nodes heap i.val t)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert s i ⦃ r => ThunksOf nodes heap r.2 fun t' => E t' ∨ t' = t ⦄ := by
  have hlen := h.length
  obtain ⟨xs, hs, hx, hE⟩ := h
  rw [idSetRep_length hs] at hlen
  refine spec_mono (idSet_insert_spec hs i (by omega)) ?_
  rintro ⟨b, s'⟩ ⟨-, h'⟩
  dsimp only at h' ⊢
  have hmem : ∀ x, x ∈ (if i.val ∈ xs then xs else xs ++ [i.val]) ↔ x ∈ xs ∨ x = i.val := by
    intro x
    split
    · rename_i h
      exact ⟨Or.inl, fun hx => hx.elim _root_.id fun e => e ▸ h⟩
    · simp
  refine ⟨_, h', fun x hx' => ?_, fun t' => ?_⟩
  · rcases (hmem x).mp hx' with hx' | rfl
    · exact hx x hx'
    · exact ⟨t, hi⟩
  · show E t' ∨ t' = t ↔ _
    rw [hE t']
    constructor
    · rintro (⟨x, hx', ht⟩ | rfl)
      · exact ⟨x, (hmem x).mpr (Or.inl hx'), ht⟩
      · exact ⟨i.val, (hmem _).mpr (Or.inr rfl), hi⟩
    · rintro ⟨x, hx', ht⟩
      rcases (hmem x).mp hx' with hx' | rfl
      · exact Or.inl ⟨x, hx', ht⟩
      · exact Or.inr (Lists.thunkFun ht _ hi)

end Lemma.Link.WorldEnsure
