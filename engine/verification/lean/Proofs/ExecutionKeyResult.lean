module
public import Proofs.ExecutionTablePublish
public import Proofs.ExecutionKeyIssues
public import Proofs.ExecutionKeyParts
public import Proofs.ExecutionKept
public import Proofs.Steps.KeyedInputs

/-! Storage of a keyed result, including a failure after any prefix
of the scans. Diagnostics count distinct sources for cell growth and
all key parts for the scratch buffers. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom

abbrev KeyResultCost (base n values causes requests word : Nat) :=
  KeyResultWrites (KeyRowsCost values) (ConflictCost (max n values) word)
    (IssueCost base (base + 1 + causes) (max values requests))
    (Collection base 0 8) (TableCost base n values word)

theorem key_result_layout {bits base n values causes requests word writes work}
    (cost : KeyResultCost base n values causes requests word writes)
    (width : word ≤ 8) (rows : n ≤ work) (fields : values ≤ work)
    (diagnostics : requests ≤ work) (cells : base + 1 + causes ≤ work)
    (room : (base + 1) * 168 < 2 ^ (bits - 1))
    (steps : (work + 3) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 24 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  have scan {xs} (h : KeyRowsCost values xs) :=
    h.layout (bits := bits) (by omega) (by omega)
  have check {xs} (h : ConflictCost (max n values) word xs) :=
    conflict_layout (bits := bits) h width (max_le rows fields) (by omega) (by omega)
  cases cost with
  | parse a => exact scan a
  | emptyParts a b => exact (scan a).append (scan b)
  | check a b c => exact ((scan a).append (scan b)).append (check c)
  | finish a b c d =>
    apply (((scan a).append (scan b)).append (check c)).append
    rcases d with issue | flag | table
    · exact issue_layout issue (by omega) cells (by omega) steps (by omega)
    · exact flag.layout (by omega) (by omega)
    · exact table_layout table width rows fields room (by omega) items

end Lemma.Ir.Execution
