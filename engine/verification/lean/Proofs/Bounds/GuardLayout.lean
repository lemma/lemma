module
public import Proofs.Bounds.ConditionGuardRoom
public import Proofs.Query.ConditionBindScan
public import Proofs.Query.RequiredHost

/-! The solver already pays for key sets, word indices, and bitmaps.
The conditional pass also needs fresh bitmaps and fresh reverse rows,
one vector header for each memo entry. -/

@[expose] public section

open Aeneas.Std Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval Lemma.Size QueryDepthW QueryDepthW.Rank PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride header : Usize} {bound initial : Nat}
    {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {root : outcome.Place}
    {c : Ctx} {d : Region c} {es : List Entry} {π : Place} {ms : query.machine.Requireds}

structure GuardLayout (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (flag header : Usize) (es : List Entry) (bound : Nat) : Prop where
  rows : FreshHost Indices host m live header
  bits : FreshHost Bool host m live flag
  count : es.length ≤ bound
  bytes : es.length * header.val < 2 ^ (m.bits - 1)

namespace GuardLayout

private theorem cells (b : RequiredHost host m live word entry place flag record row stride bound)
    {n size : Nat} (count : n ≤ bound) (small : size ≤ 96) :
    n * size < 2 ^ (m.bits - 1) :=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ_of_le count) small) b.layout.cells

theorem of_header (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live)
    (rows : FreshHost Indices host m live runtime.header)
    (bits : FreshHost Bool host m live flag)
    (count : es.length ≤ bound) :
    GuardLayout host m live flag runtime.header es bound :=
  ⟨rows,bits,count,cells b count (runtime.collect.headerSize.trans (by decide))⟩

theorem indices (layout : GuardLayout host m live flag header es bound)
    (b : RequiredHost host m live word entry place flag record row stride bound) :
    es.length * word.val < 2 ^ (m.bits - 1) :=
  cells b layout.count (b.records.merge.wordSize.trans (by decide))

theorem marks (layout : GuardLayout host m live flag header es bound)
    (b : RequiredHost host m live word entry place flag record row stride bound) :
    es.length * flag.val < 2 ^ (m.bits - 1) :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ layout.count) b.layout.flags

theorem scratch (layout : GuardLayout host m live flag header es bound)
    (b : RequiredHost host m live word entry place flag record row stride bound)
    (space : 18 * (initial + requiredCost c π + 1) + 1 ≤ bound) :
    scratchBytes word header flag es.length (max es.length (guardLimit initial c π)) <
      2 ^ (m.bits - 1) := by
  have cap : max es.length (guardLimit initial c π) ≤ bound :=
    max_le layout.count (by unfold guardLimit; omega)
  simp only [scratchBytes,max_lt_iff]
  refine ⟨⟨cells b cap (b.records.merge.wordSize.trans (by decide)),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap 1)) b.layout.cells⟩,
    b.layout.start,?_⟩
  rcases max_choice word.val (max header.val flag.val) with eq | eq
  · rw [eq]; exact layout.indices b
  rw [eq]
  rcases max_choice header.val flag.val with eq | eq
  · rw [eq]; exact layout.bytes
  · rw [eq]; exact layout.marks b

def bindBudget (layout : GuardLayout host m live flag header es bound)
    (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (input : QueryInputs ctx h c memo es root π)
    (space : 18 * (initial + requiredCost c π + 1) + 1 ≤ bound)
    (limit : GuardRoom initial d es π h ms) :
    BindBudget host m live word entry stride flag (guardLimit initial c π) es ms := by
  have cap : guardLimit initial c π ≤ bound := by unfold guardLimit; omega
  have sets := limit.outside
  refine ⟨b.records.merge,runtime,b.keys,b.records.merge.slots,layout.bits,b.records.width,
    (Nat.le_succ _).trans limit.index,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap 1)) b.layout.cells,
    items,?_,lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) b.bytes,
    layout.indices b,layout.marks b⟩
  intro e mem
  obtain ⟨_,_,_,occ⟩ := Works.good_occR
    (RKA.answer_good_w0 input.setup input.total (stepHyp input.setup) e mem)
  exact (QueryTop.strictParts_le_parts _).trans
    ((Program.parts_le (Works.occR_hasExpr occ)).trans limit.parts)

end GuardLayout

end Lemma.Ir.Execution.Conditions
