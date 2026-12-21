module
public import Specification.Ir.WalkGrowth

@[expose] public section

namespace Lemma.Ir.Execution

variable {rs : List (Option Nat × Expr × Ann)} {i : Nat} {item : Option Nat × Expr × Ann}

theorem rootOffset_next (atRoot : rs[i]? = some item) :
    rootOffset rs (i+1) = rootOffset rs i + (Expr.occ item.2.2 item.2.1).length := by
  unfold rootOffset
  rw [List.take_add_one, atRoot, List.flatMap_append]
  simp only [Option.toList_some, List.flatMap_singleton, List.length_append]

theorem rootOffset_slice (atRoot : rs[i]? = some item) :
    let all := rs.flatMap fun r => Expr.occ r.2.2 r.2.1
    (all.drop (rootOffset rs i)).take (rootOffset rs (i+1) - rootOffset rs i) =
      Expr.occ item.2.2 item.2.1 := by
  have inside := List.getElem?_eq_some_iff.mp atRoot
  obtain ⟨hi, h⟩ := inside
  have divide : rs = rs.take i ++ item :: rs.drop (i+1) := by
    conv => lhs; rw [← List.take_append_drop i rs, List.drop_eq_getElem_cons hi, h]
  dsimp only
  rw [rootOffset_next atRoot, Nat.add_sub_cancel_left]
  unfold rootOffset
  conv => lhs; arg 2; arg 2; rw [divide]
  rw [List.flatMap_append, List.drop_left, List.flatMap_cons, List.take_left]

end Lemma.Ir.Execution
