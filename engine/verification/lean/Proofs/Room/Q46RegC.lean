module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q45Ent

/-! `plan::room::regions`, the cells of the region of one root of `dd` (`Room.regC`): what the
walk of the region folds, the size places of its frames and its places (`regC_eq'`), and the facts
of the walk of `query_room` that the walks of the regions share (`W2`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The walk of `query_room` after `mem_max`: the tables of the members and of the arguments of
the program (`Room.rootEnv`), with the records of the members `M`, `e1` and `mm`. -/
structure W2 [ReadPolicy P] (ra : ir.annotations.Annotations) (M : Nat → Nat → Nat) (e1 mm : Nat)
    (w : plan.room.Walk) : Prop where
  hin : BudgetInputs w.program ra P A
  hw : WalkRep ra P A N false M e1 mm w
  low : TabRep w.low.val (member P A N)
  row : TabRep w.row.val (member P A N)
  arg : ∀ d < P.definitions.length, ∀ l, CntRep (tget w.arg.val d l) (argCnt P A N (member P A N) d l)
  rows : w.rows.val = cl N
  proj : ∀ d dd l, ProjOk P (envG (member P A N) (member P A N) (argCnt P A N (member P A N)) d) dd l

theorem envG_root : envG (member P A N) (member P A N) (argCnt P A N (member P A N)) = rootEnv P A N := by
  funext d
  exact (rootEnv_eq P A N d).symm

/-- The cells of a region by what its walk folds. -/
theorem regC_eq' [ReadPolicy P] (dd : Nat) :
    regC P A N dd =
      ((occWG P A N true (rootEnv P A N) true (regionFrames P A N dd)).map (Occ.cells P A N true)).sum +
        sized P (regionFrames P A N dd) * 67 +
      (((occWG P A N true (rootEnv P A N) true (regionFrames P A N dd)).map (·.F)).sum +
        2 * sized P (regionFrames P A N dd)) := by
  unfold regC regB
  rw [cellsSize_eq, occW_eq,
    occWG_skip_sum P A N _ _ (Occ.cells P A N true) (fun o h => cells_noFrames P A N o h),
    occWG_skip_sum P A N _ _ (·.F) (fun o h => h.1)]

end Lemma.Link.RoomQ
