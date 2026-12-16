module
public import Proofs.Room.RequestFolds
public import Proofs.Room.RequestEntryBase

/-! The isolated admission's heap allowance for evaluation, replay, the
copied must keys, and a fresh query traversal. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Room Lemma.Machine Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.RoomQ

/-- The two vectors are charged to the same walk, including both its capped
read table and its measured base. Neither charge reaches the saturation sentinel. -/
theorem admittedIsolatedPlaces {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    ∃ sh sup rho folds reg bound kept base,
      plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh ∧
      List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val c.prog.definitions.zipIdx ∧
      (∀ d l, (mgetU sup.val d l).val = cl (min (supRd c.prog A L.rows d l) (cost.val / 8))) ∧
      RequestWalk rp ra sh rows sup folds reg rho ∧
      VRep rho.val c.prog.definitions.length (Room.rho c.prog A L.rows) ∧
      reg.hren.val * bKeyEntry ≤ AddressWidth.w32.roomLimit ∧
      reg.sw.val * bClassEdge ≤ AddressWidth.w32.roomLimit ∧
      bound.val = cl (c.prog.bound A L.rows) ∧
      kept.val = cl (min (walkHeap c.prog A L.rows folds reg)
        (Dc c.prog A L.rows * (Kb c.prog folds.binmax.val (rhoMax c.prog A L.rows) + 1))) ∧
      plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost kept = ok base ∧
      folds.partsmax.val * bPlace ≤ AddressWidth.w32.roomLimit ∧
      folds.lmax.val * bOutcome ≤ AddressWidth.w32.roomLimit ∧
      c.prog.measures.length * bInteger ≤ AddressWidth.w32.roomLimit ∧
      isolatedPid c.prog A L.rows cost.val folds * bRecord ≤ AddressWidth.w32.roomLimit ∧
      (base.val + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows) +
        (walkHeap c.prog A L.rows folds reg + Hsup c.prog cost.val +
          Hureq c.prog A L.rows (cost.val / 24))) * bCell ≤ AddressWidth.w32.roomLimit := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,occ,hsup,walk,hrho,hb,hk,eq,memo,classes,parts,items,ints,hpid,hroom⟩ :=
    query_room_for_isolated inputs rows rowsEq rowsFit initial cost call
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  have precise {n : Nat} (h : cl n ≤ room.val) : n ≤ AddressWidth.w32.roomLimit :=
    (min_le_iff.mp (h.trans admit)).resolve_right (Nat.not_le_of_lt cap)
  have listBound := Nat.mul_le_mul_right bOutcome
    (Nat.le_mul_of_pos_right folds.lmax.val (show 0 < 1 + κ c.prog by omega))
  exact ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,occ,hsup,walk,hrho,precise memo,precise classes,
    hb,hk,eq,precise parts,listBound.trans (precise items),precise ints,precise hpid,precise hroom⟩

/-- At the measured shape and list maxima, each successful isolated admission
bounds an evaluation, a replay, the copied paths and a query in a fresh heap. -/
theorem admittedIsolatedHeap {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    (setup : Setup c A L) {rows : Usize} (rowsEq : rows.val = L.rows)
    (rowsFit : rows.val < nameLimit) {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    ∃ (D : Definition) (shape lists : Nat), ∃ sh sup rho folds reg,
      c.prog.definitions[c.prog.root]? = some D ∧ shape ≤ largest ∧ lists ≤ longest ∧
      ShapesWithin c.prog A shape ∧ RootListsWithin c.prog A lists ∧
      plan.Shared.new rp ra { steps := 0#usize, rows } = ok sh ∧
      (∀ d l, (mgetU sup.val d l).val = cl (min (supRd c.prog A L.rows d l) (cost.val / 8))) ∧
      RequestWalk rp ra sh rows sup folds reg rho ∧
      VRep rho.val c.prog.definitions.length (Room.rho c.prog A L.rows) ∧
      reg.hren.val * bKeyEntry ≤ AddressWidth.w32.roomLimit ∧
      reg.sw.val * bClassEdge ≤ AddressWidth.w32.roomLimit ∧
      RequestCharges c.prog A L.rows cost.val folds reg ∧
      isolatedPid c.prog A L.rows cost.val folds * bRecord ≤ AddressWidth.w32.roomLimit ∧
      ∀ total replay retained traversal : Nat,
        total ≤ initial.val + D.members.length + 1 + cost.val +
          ((RunRates.ofBounds (c.prog.bound A L.rows) lists shape cost.val).entry + 3) *
            c.prog.bound A L.rows + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows) →
        replay ≤ (16 + 4 * max (c.prog.bound A L.rows) lists + 2 * shape) *
          c.prog.bound A L.rows + cost.val →
        retained ≤ D.members.length * min (walkHeap c.prog A L.rows folds reg)
          (Dc c.prog A L.rows * (Kb c.prog folds.binmax.val (rhoMax c.prog A L.rows) + 1)) →
        traversal ≤ walkHeap c.prog A L.rows folds reg + Hsup c.prog cost.val +
          Hureq c.prog A L.rows (cost.val / 24) →
        AddressWidth.w32.fits (total + replay + retained + traversal) bCell := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,occ,hsup,walk,hrho,memo,classes,hb,hk,eq,_,_,_,pid,precise⟩ :=
    admittedIsolatedPlaces inputs rowsEq rowsFit call admit
  have charges : RequestCharges c.prog A L.rows cost.val folds reg := by
    apply RequestFields.exactCharges _ pid precise
    rw [← rowsEq] at hsup ⊢
    exact walk.fields inputs hsh rowsFit hsup
  obtain ⟨D,shape,lists,root,hs,hl,shapes,lengths,value⟩ :=
    isolatedBaseExact inputs setup occ hb hk eq precise
  rw [value] at precise
  refine ⟨D,shape,lists,sh,sup,rho,folds,reg,root,hs,hl,shapes,lengths,hsh,hsup,walk,
    hrho,memo,classes,charges,pid,?_⟩
  intro total replay retained traversal run explain paths walked
  apply AddressWidth.fits_of_room _ (by decide)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add ?_ walked)) precise
  simp only [requestBase,RunRates.ofBounds,Nat.zero_mul,Nat.add_zero,Nat.add_assoc] at run explain ⊢
  omega

end Lemma.Bytes


namespace Lemma.Link.QuerySearch

open Lemma.Bytes Lemma.Link.RoomQ

/-- Each keyed operator can store all the elements and every declared key
for each element, under the same byte gate as the isolated query. -/
theorem keyedRawIsolated {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    Lmax c.prog A L.rows * (1 + κ c.prog) * bOutcome ≤ AddressWidth.w32.roomLimit := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,_,hsup,walk,_,_,_,_,_,_,_,items,_⟩ :=
    query_room_for_isolated inputs rows rowsEq rowsFit initial cost call
  rw [← rowsEq] at hsup ⊢
  let policy : ReadPolicy c.prog := .request c.prog cost.val
  have fields := walk.fields inputs hsh rowsFit hsup
  have hl : folds.lmax.val = cl (Lmax c.prog A rows.val) := fields.lmax
  have below : AddressWidth.w32.roomLimit < planCap := by decide
  rw [hl,Nat.mul_assoc,Nat.mul_comm (cl _),cl_mul_cl,Nat.mul_comm _ (Lmax ..),← Nat.mul_assoc] at items
  exact (min_le_iff.mp (items.trans admit)).resolve_right (Nat.not_le_of_lt below)

end Lemma.Link.QuerySearch
