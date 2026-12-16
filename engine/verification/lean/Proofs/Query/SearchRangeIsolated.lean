module
public import Proofs.Query.SearchRangeLoop
public import Proofs.Room.IsolatedHeap

/-! The isolated planner funds search steps at the admitted request size. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes

namespace Lemma.Link.QuerySearch

open RoomQ Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.AbsStep

theorem StepBuffers.isolated {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    StepBuffers c.prog A L.rows cost.val := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,_,hsup,walk,_,_,_,_,_,_,
    parts,items,ints,_,cap⟩ := admittedIsolatedPlaces inputs rowsEq rowsFit call admit
  rw [← rowsEq] at hsup cap ⊢
  let policy : ReadPolicy c.prog := .request c.prog cost.val
  have fields := walk.fields inputs hsh rowsFit hsup
  have below : AddressWidth.w32.roomLimit < planCap := by decide
  have exactBound {x y : Nat} (h : cl x * y ≤ AddressWidth.w32.roomLimit) (pos : 0 < y) :
      x * y ≤ AddressWidth.w32.roomLimit := by
    have short := ((Nat.le_mul_of_pos_right _ pos).trans h).trans_lt below
    rwa [cl_of_le ((min_lt_iff.mp short).resolve_right (lt_irrefl _)).le] at h
  have hp : folds.partsmax.val = cl (partsmax c.prog A rows.val) := fields.partsmax
  rw [hp] at parts
  have hl : folds.lmax.val = cl (Lmax c.prog A rows.val) := fields.lmax
  rw [hl] at items
  refine ⟨exactBound parts (by decide),exactBound items (by decide),
    (Nat.mul_le_mul_left _ (show dimBytes ≤ bInteger by decide)).trans ints,?_⟩
  intro used
  refine le_trans (Nat.mul_le_mul ?_ (show idBytes ≤ bCell by decide)) cap
  rw [Hsup,ite_eq_left used]
  omega

theorem StepBuffers.searchWrites {w : World} {A : Annotations} {LL : Limits}
    {π : Place} {look : eval.query.astep.Look} {L : LoopEnv} {p : eval.outcome.Place} {Lim cells : Nat}
    (buffers : StepBuffers w.ctx.prog A LL.rows cells) (request : w.ctx.RequestCostWithin cells)
    (hyp : TS.Hyp w A LL) (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ))
    (sites : ∀ ρ ∈ L.ps, GoodP w A ρ) (good : GoodP w A π) (search : TS.SearchStep L.m π)
    (cap : Lim * bCell ≤ AddressWidth.w32.roomLimit) :
    SearchWritesAt w LL π look L p Lim := by
  intro h m s hv es env wit dom place work ranges small used
  exact step_ranges_at hyp env wit dom records sites good place work ranges small
    ((Nat.mul_le_mul used (show idBytes ≤ bCell by decide)).trans cap) search buffers request

end Lemma.Link.QuerySearch
