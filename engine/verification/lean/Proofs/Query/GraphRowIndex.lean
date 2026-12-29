module
public import Proofs.Query.GraphOuts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir QueryTable

/-- Only marked nodes can use a position as a direct subscript. -/
def IndexedRows (g : eval.query.graph.KeyGraph) (rows : List (alloc.vec.Vec Usize))
    (ids : List Nat) : Prop :=
  ∀ n ∈ ids, ∀ row : alloc.vec.Vec Usize, rows[n]? = some row → PositionRow g row.val

def RowIndex (g : eval.query.graph.KeyGraph) (rows : List (alloc.vec.Vec Usize)) :
    Option eval.query.table.IdSet → Prop
  | none => True
  | some dense => ∃ ids, IdSetRep dense ids ∧ IndexedRows g rows ids

structure RowsPrefix (g : eval.query.graph.KeyGraph) (rows : List (alloc.vec.Vec Usize))
    (ids : List Nat) (i : Nat) : Prop where
  outs : OutsRep g rows
  indexed : IndexedRows g rows ids
  prior : ∀ n ∈ ids, n < i

variable {g : eval.query.graph.KeyGraph} {rows : List (alloc.vec.Vec Usize)}
    {row indexed : alloc.vec.Vec Usize} {ids : List Nat} {i : Nat}

theorem RowsPrefix.skip (h : RowsPrefix g rows ids i) :
    RowsPrefix g rows ids (i+1) :=
  ⟨h.outs,h.indexed,fun n mem => Nat.lt_succ_of_lt (h.prior n mem)⟩

theorem RowsPrefix.write (h : RowsPrefix g rows ids i)
    (get : rows[i]? = some row) (perm : indexed.val.Perm row.val)
    (positions : PositionRow g indexed.val) :
    RowsPrefix g (rows.set i indexed) (ids ++ [i]) (i+1) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  refine ⟨⟨by rw [List.length_set,h.outs.1], ?_⟩, ?_, ?_⟩
  · intro j r atRow e
    rw [List.getElem?_set] at atRow
    by_cases same : i = j
    · subst j
      simp only [lt, ↓reduceIte, Option.some.injEq] at atRow
      subst r
      exact perm.mem_iff.trans (h.outs.2 _ _ get e)
    exact h.outs.2 _ _ (by simpa [same] using atRow) e
  · intro j mem r atRow
    rw [List.getElem?_set] at atRow
    rcases List.mem_append.mp mem with old | added
    · have ne := Nat.ne_of_gt (h.prior j old)
      exact h.indexed j old r (by simpa [ne] using atRow)
    obtain rfl := List.mem_singleton.mp added
    simp only [lt, ↓reduceIte, Option.some.injEq] at atRow
    exact atRow ▸ positions
  · intro j mem
    rcases List.mem_append.mp mem with old | added
    · exact Nat.lt_succ_of_lt (h.prior j old)
    obtain rfl := List.mem_singleton.mp added
    exact Nat.lt_succ_self _

theorem RowsBounded.write (h : RowsBounded g rows) (get : rows[i]? = some row)
    (perm : indexed.val.Perm row.val) : RowsBounded g (rows.set i indexed) := by
  intro j r atRow
  rw [List.getElem?_set] at atRow
  by_cases same : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp get).1
    simp only [lt, ↓reduceIte, Option.some.injEq] at atRow
    subst r
    rw [perm.length_eq]
    exact h _ _ get
  exact h _ _ (by simpa [same] using atRow)

theorem RowsPrefix.count (h : RowsPrefix g rows ids i) (nd : ids.Nodup) :
    ids.length ≤ i := by
  have sub : ids ⊆ List.range i := fun j mem => List.mem_range.mpr (h.prior j mem)
  simpa using (nd.subperm sub).length_le

end Lemma.Link.QueryGraph
