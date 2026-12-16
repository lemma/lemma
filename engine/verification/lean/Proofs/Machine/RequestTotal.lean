module
public import Proofs.Machine.PlacedRanges
public import Proofs.Room.RequestEntryBase

/-! The request-local heap admitted for an isolated total run. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Room Lemma.Proofs
open Lemma.Link Lemma.Link.QuerySearch Lemma.Link.RoomQ Lemma.Bytes

namespace Lemma.Machine

/-- The extra push term accounts for the live stack in the loop invariant.
At most two copies of the admitted entry charge are needed at any transition. -/
theorem isolatedRunRoom (c : Ctx) {P : Program} {A : Annotations} {N initial members shape lists cells perMember
    roots count : Nat}
    (cap : (requestBase P A N (initial + members) cells shape lists 0 +
      members * perMember + 2 * (P.bound A N * P.bound A N)) * bCell ≤ AddressWidth.w32.roomLimit)
    (start : roots ≤ initial + members + 1) (len : count ≤ P.bound A N) :
    let rates := RunRates.ofBounds (P.bound A N) lists shape cells
    roots + rates.entry * count + 3 * count + 2 * (count * count) + rates.supplied +
      rates.push * count + 5 * count +
      @RunLayout.reserve c (RunLayout.request c) ≤ Usize.max := by
  rw [RunLayout.reserve,ite_eq_left (show (RunLayout.request c).isolated = true from rfl)]
  let rates := RunRates.ofBounds (P.bound A N) lists shape cells
  have entry := Nat.mul_le_mul_left rates.entry len
  have pushes := Nat.mul_le_mul_right count (show rates.push + 5 ≤ rates.entry by
    simp only [rates,RunRates.ofBounds]; omega)
  rw [Nat.add_mul] at pushes
  have square := Nat.mul_le_mul len len
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  simp only [rates,RunRates.ofBounds,requestBase,Nat.zero_mul,Nat.add_zero,AddressWidth.roomLimit,
    AddressWidth.bits,bCell,Nat.add_mul] at entry cap pushes ⊢
  omega

theorem isolatedTotal {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {L : Limits} (inputs : BudgetInputs rp ra c.prog c.ann)
    (setup : Setup c c.ann L) {sh : plan.Shared}
    (occ : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs c.ann p.2 0)) sh.occs.val c.prog.definitions.zipIdx)
    {initial cost : U64} {bound kept base : U128} {perMember traversal : Nat}
    (hb : bound.val = cl (c.prog.bound c.ann L.rows)) (hk : kept.val = cl perMember)
    (eq : plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost kept = ok base)
    (precise : (base.val + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) +
      traversal) * bCell ≤ AddressWidth.w32.roomLimit) (budget : c.RequestCostWithin cost.val)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (small : CellsSmall heap) (paths : heap.cells.val.length ≤ initial.val) (ranges : HeapRanges heap)
    (input : StepInput c) (delta : c.δ = δRust)
    (keyed : Lmax c.prog c.ann L.rows * (1 + κ c.prog) < Usize.max)
    (steps : PlacedStepWrites ctx c L) (hS : StepRefines) (hC : StepCursor) (det : Determinism c) :
    ∃ memo total, eval.total ctx heap = ok (memo,total) ∧ HeapExtends heap total ∧
      WfHeap ctx.program.exprs.nodes.val total ∧ CellsSmall total ∧ HeapRanges total ∧
      total.cells.val.length ≤ base.val + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) ∧
      (total.cells.val.length + traversal) * bCell ≤ AddressWidth.w32.roomLimit ∧
      ∃ es, MemoRep c ctx.program.exprs.nodes.val total memo es ∧ TotalLaw c (c.prog.bound c.ann L.rows) es := by
  let layout : RunLayout c := .request c
  have writes := placedWritesOfStep steps
  obtain ⟨D,shape,lists,root,_,_,shapes,lengths,value⟩ :=
    isolatedBaseExact inputs setup occ hb hk eq precise
  have cap := (Nat.mul_le_mul_right bCell (Nat.le_add_right _ traversal)).trans precise
  have rootFit : initial.val + D.members.length + 2 < Usize.max ∧
      (initial.val + D.members.length + 1) * (bCell / 2) ≤ AddressWidth.w32.roomLimit := by
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    rw [value] at cap
    simp only [requestBase,AddressWidth.roomLimit,AddressWidth.bits,bCell] at cap ⊢
    omega
  obtain ⟨⟨roots,h1⟩,call,ext,wf1,small1,⟨D',hd,start,rl⟩,ps,hps,all⟩ :=
    spec_imp_exists (root_places_spec rep wf small setup.planned.haccepted.htyped.1
      (fun D' hd => by rw [root] at hd; cases hd; have := rootFit.1; omega))
  rw [root] at hd
  cases hd
  have rootsFit : h1.cells.val.length ≤ initial.val + D.members.length + 1 :=
    start.trans (Nat.add_le_add_right (Nat.add_le_add_right paths _) _)
  have ranges1 := (RangeWrites.rootPlaces call).preserve wf.2.2.1 (by have := rootFit.1; omega) ranges
  have room1 := writes.room wf1 ranges1 ((Nat.mul_le_mul_right _ rootsFit).trans rootFit.2)
  obtain ⟨m0,new,empty,index,slots⟩ := spec_imp_exists memo_new_slots_spec
  have input1 : RunLayout.input ctx c L := ⟨input,keyed,writes⟩
  have room : RunLayout.room c h1 := ⟨room1,ranges1⟩
  have env := start_env_for rep wf input1 delta setup ext wf1 small1 room empty index slots
  obtain ⟨E,law,len,dims,nums,_,has,pc⟩ := reference_total_input det input setup
  have valid := RunRates.ofBounds_valid setup det law.1 law.placedIn pc lengths shapes budget
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have runs := isolatedRunRoom c (by rw [← value]; exact cap) rootsFit law.2.2.1
    (P := c.prog) (A := c.ann) (N := L.rows) (shape := shape) (lists := lists)
    (cells := cost.val) (perMember := perMember)
  have pslen : ps.length ≤ RunLayout.reserve c := by
    have := hps.length_eq
    have := RunLayout.minimum c
    have := rootFit.2
    simp only [bCell, AddressWidth.roomLimit, AddressWidth.bits] at this
    omega
  obtain ⟨⟨total,memo⟩,run,es,ext2,growth,env2,sub,claimed,cover⟩ := spec_imp_exists
    (run_total_for hS hC det law.1 law.placedIn law.cover dims nums has valid (len.trans_lt ((show 2 ^ 30 < 2 ^ 32 - 1 by decide).trans_le word))
      (instDefined_placed setup) env (roots := alloc.vec.Vec.deref roots) pslen
      (by simpa [alloc.vec.Vec.deref] using hps) (fun π h => (all π).mpr h) (fun π h => (all π).mp h) runs)
  have answer := env2.2.2.2.2.2.2.1
  have before := entryHeapWithin setup budget law answer sub (initial := initial.val)
    (members := D.members.length) (total := total.cells.val.length) (shape := shape) (lists := lists)
    (by dsimp only at growth; omega)
  have lim : total.cells.val.length ≤ base.val + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) := by
    rw [value]
    simp only [RunRates.ofBounds,requestBase,Nat.zero_mul,Nat.add_zero,Nat.add_assoc] at before ⊢
    omega
  have ranges2 : HeapStepRoom total ∧ HeapRanges total := env2.2.2.2.2.2.2.2.1
  refine ⟨memo,total,?_,HeapSpec.heapExtends_trans ext ext2,env2.2.1.2.2.1,
    env2.2.2.2.2.2.2.2.2.1,ranges2.2,lim,(Nat.mul_le_mul_right _ (Nat.add_le_add_right lim _)).trans precise,
    es,env2.2.2.2.2.2.1,totalLaw_of_cover answer claimed cover ((entries_le law.1 answer sub).trans law.2.2.1)⟩
  unfold eval.total
  rw [call]
  simp [MemoSpec.memo_capacity_eq,new,run]

end Lemma.Machine
