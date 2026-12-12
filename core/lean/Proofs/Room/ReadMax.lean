module
public import Proofs.Bytes.MemoHigh
public import Proofs.RankKey

/-! The two query read maxima include ordinary occurrences and synthetic unit sizes. -/

@[expose] public section

namespace Lemma.Ir.Room

variable {P : Program} {A : Annotations} {N : Nat} {o : Occ}

theorem rdW_le_rdmax (ho : o ∈ occs P A N) : o.rdW P A N ≤ rdmax P A N :=
  (Lemma.Bytes.le_foldr_max_of_mem (List.mem_map_of_mem (f := Occ.rdW P A N) ho)).trans
    (le_max_left _ _)

theorem rrOne_le_rrmax (ho : o ∈ occs P A N) : o.rrOne P A N ≤ rrmax P A N :=
  (Lemma.Bytes.le_foldr_max_of_mem (List.mem_map_of_mem (f := Occ.rrOne P A N) ho)).trans
    (le_max_left _ _)

/-- A declaration of this row provides a synthetic size site. Empty tables contribute zero. -/
theorem sizeReads_of_row {d : Nat} {D : Definition} {t : Table} {r : UnitRow}
    (hD : P.definitions[d]? = some D) (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
    sizeReads P = 1 := by
  have n := List.length_pos_of_mem hr
  have hrow : t.rows.length ≤ (D.tables.map (·.rows.length)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ht)
  have hdef : (D.tables.map (·.rows.length)).sum ≤ U P :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hD))
  exact Nat.min_eq_left (n.trans_le (hrow.trans hdef))

theorem sizeReads_of_size {d m u : Nat} {D : Definition} {e : Expr}
    (hD : P.definitions[d]? = some D) (hs : D.size m u = some e) : sizeReads P = 1 := by
  obtain ⟨_,ht,_,hr,-⟩ := Definition.size_mem hs
  exact sizeReads_of_row hD ht hr

theorem size_le_rrmax {d m u : Nat} {D : Definition} {e : Expr}
    (hD : P.definitions[d]? = some D) (hs : D.size m u = some e) : 1 ≤ rrmax P A N := by
  rw [← sizeReads_of_size hD hs]
  exact le_max_right _ _

theorem size_le_rdmax {d m u : Nat} {D : Definition} {e : Expr}
    (hD : P.definitions[d]? = some D) (hs : D.size m u = some e) : 1 ≤ rdmax P A N := by
  rw [← sizeReads_of_size hD hs]
  exact le_max_right _ _

end Lemma.Ir.Room
