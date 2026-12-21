module
public import Specification.Ir.SiteStorage
public import Proofs.Plan.FactLayouts
public import Proofs.Sites.U15AppEntries

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.RoomUnit
open PlanRoom TableSpec Lemma.Proofs

/-- On 32 bits the edge fits in three four-byte words. On 64 bits
the annotation format limits the number of edges even at 24 bytes each. -/
theorem site_row_layout {n edge : Nat} (count : n ≤ 2 * nodeLimit)
    (size : edge ≤ 3 * (Usize.numBits / 8)) :
    n * edge < 2 ^ (Usize.numBits - 1) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul count size)
  have platform : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rw [platform]
  unfold nodeLimit nameLimit wordLimit
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

theorem site_layout {P : Program} {A : Annotations} (fit : P.Fits)
    (ann : Annotations.Fits P A) {rows : List Nat}
    (length : rows.length = P.definitions.length)
    (total : rows.sum ≤ 2 * Annotations.spotNodes P A)
    {word header edge : Nat} (ws : word ≤ 8) (hs : header ≤ 24)
    (size : edge ≤ 3 * (Usize.numBits / 8)) :
    Addressable Usize.numBits (siteEvents rows word header edge) := by
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have bound : 64 * rows.length ≤ Usize.max := by omega
  have queue := layout_of_room bound (show word ≤ 32 by omega)
  have marks := layout_of_room bound (show 1 ≤ 32 by decide)
  rw [Nat.mul_one] at marks
  refine Addressable.append (Addressable.append ?_ (table_layout
    (layout_of_room bound (by omega)) ?_)) ?_
  · unfold freshEvents
    split <;> simp [Addressable,queue]
  · intro n mem
    have le := List.le_sum_of_mem mem
    have spots := ann.2.1
    exact site_row_layout (by simp only [id_eq]; omega) size
  · unfold freshEvents
    split <;> simp [Addressable,marks]

/-- The concrete rows retained by site discovery determine the reservation
sizes, including multiple edges with the same destination. -/
theorem site_edges_layout {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (prog : ProgramRep ctx.program P) (fit : P.Fits) (ann : Annotations.Fits P A)
    (shape : Shaped P A) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (apps : AppAgree ctx P A) {word header edge : Nat}
    (ws : word ≤ 8) (hs : header ≤ 24) (size : edge ≤ 3 * (Usize.numBits / 8)) :
    eval.query.graph.site_edges ctx ⦃ out =>
      Addressable Usize.numBits
        (siteEvents (out.val.map fun row => row.val.length) word header edge) ⦄ := by
  have applications := app_entries_le_spotNodes prog shape tables.2.2.2.2.1
  have members := memBefore_le_spotNodes P A
  have spots := ann.2.1
  have limit := nodeLimit_room.1
  obtain ⟨out,run,result⟩ := spec_imp_exists (site_edges_spec ctx P A tables prog apps (by omega))
  rw [run,spec_ok]
  exact site_layout fit ann (by rw [List.length_map,result.1])
    (le_trans result.2.2.2.2 (by omega)) ws hs size

end Lemma.Link.RoomUnit
