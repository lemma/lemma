module
public import Proofs.Room.RequestBase
public import Proofs.Bytes.Address
public import Proofs.Machine.ExplainBudget

/-! The starting heap for a query, measured at the supplied request's execution rates. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Room Lemma.Machine Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.RoomQ

/-- Only the answer, its covered places, and the growth inequality of the
placed run are needed to bound the number of cells at return. -/
theorem entryHeapWithin {c : Ctx} {L : Limits} (setup : Setup c c.ann L)
    {cells lists shape : Nat} (budget : c.RequestCostWithin cells)
    {E es : List Entry} (law : TotalLaw c (c.prog.bound c.ann L.rows) E)
    (answer : IsAnswer c es) (sub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place)
    {initial members total : Nat}
    (growth : total ≤ initial + members + 1 +
      (RunRates.ofBounds (c.prog.bound c.ann L.rows) lists shape cells).entry * es.length +
      supSum c es + 3 * E.length + 2 * (E.length * E.length)) :
    total ≤ initial + members + 1 + cells +
      ((RunRates.ofBounds (c.prog.bound c.ann L.rows) lists shape cells).entry + 3) *
        c.prog.bound c.ann L.rows + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) := by
  have count := entries_le law.1 answer sub
  have len := law.2.2.1
  have cost := supSum_le_of_ref answer sub (supSum_le_budget setup budget law.1 law.placedIn)
  have rate := Nat.mul_le_mul_left (RunRates.ofBounds (c.prog.bound c.ann L.rows) lists shape cells).entry
    (count.trans len)
  rw [Nat.add_mul]
  have square := Nat.mul_le_mul len len
  omega

/-- A successful isolated scan returns actual maxima. The bound on base
rules out saturation of the initial, run, replay and per-member charges. -/
theorem isolatedBaseExact {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    (setup : Setup c A L) {sh : plan.Shared}
    (occ : List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val c.prog.definitions.zipIdx)
    {initial cost : U64} {bound kept base : U128} {perMember : Nat}
    (hb : bound.val = cl (c.prog.bound A L.rows)) (hk : kept.val = cl perMember)
    (eq : plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost kept = ok base)
    {traversal : Nat}
    (precise : (base.val + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows) +
      traversal) * bCell ≤ AddressWidth.w32.roomLimit) :
    ∃ (D : Definition) (shape lists : Nat), c.prog.definitions[c.prog.root]? = some D ∧
      shape ≤ largest ∧ lists ≤ longest ∧ ShapesWithin c.prog A shape ∧ RootListsWithin c.prog A lists ∧
      base.val = requestBase c.prog A L.rows (initial.val + D.members.length) cost.val shape lists 0 +
        D.members.length * perMember := by
  obtain ⟨⟨shape,lists⟩,scan,hs,hl,shapes,lengths⟩ := spec_imp_exists
    (run_bounds_spec rp ra c.prog A inputs (alloc.vec.Vec.deref sh.occs)
      (by simpa using occ) (shapesWithin_plan setup) (rootListsWithin_plan setup)
      setup.planned.haccepted.hshaped)
  have hd := setup.planned.haccepted.htyped.1
  obtain ⟨D,root⟩ : ∃ D, c.prog.definitions[c.prog.root]? = some D :=
    ⟨c.prog.definitions[c.prog.root], List.getElem?_eq_getElem hd⟩
  obtain ⟨v,hv,charge⟩ := spec_imp_exists
    (isolated_base_spec inputs.1 root initial cost hs hl scan hb hk)
  rw [eq] at hv
  obtain rfl := Result.ok_injective hv
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  have fit : base.val ≤ AddressWidth.w32.roomLimit := by
    refine le_trans ?_ precise
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (by decide : 0 < bCell))
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  rw [cl] at charge
  have baseValue := (min_eq_iff.mp charge.symm).resolve_right (by omega)
  exact ⟨D,shape.val,lists.val,root,hs,hl,shapes,lengths,baseValue.1.symm⟩

/-- The measured bound at the query entry. The heap after root construction
and the cell growth of the placed run are separate from the input path count. -/
theorem measuredEntryBase {rp : ir.program.Program} {ra : ir.annotations.Annotations}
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
    (small : CellsSmall heap) (paths : heap.cells.val.length ≤ initial.val) :
    ∃ (D : Definition) (shape lists : Nat), c.prog.definitions[c.prog.root]? = some D ∧
      shape ≤ largest ∧ lists ≤ longest ∧ ShapesWithin c.prog c.ann shape ∧ RootListsWithin c.prog c.ann lists ∧
      ∃ (places : alloc.vec.Vec eval.outcome.Place) (roots : eval.heap.Heap),
        eval.context.Ctx.root_places ctx heap = ok (places,roots) ∧
        roots.cells.val.length ≤ initial.val + D.members.length + 1 ∧
        ∀ (total : eval.heap.Heap) (E es : List Entry),
        TotalLaw c (c.prog.bound c.ann L.rows) E → IsAnswer c es →
        (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) →
        total.cells.val.length ≤ roots.cells.val.length +
          (RunRates.ofBounds (c.prog.bound c.ann L.rows) lists shape cost.val).entry * es.length +
          supSum c es + 3 * E.length + 2 * (E.length * E.length) →
        total.cells.val.length ≤ base.val + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) ∧
          (total.cells.val.length + traversal) * bCell ≤ AddressWidth.w32.roomLimit := by
  obtain ⟨D,shape,lists,root,hs,hl,shapes,lengths,value⟩ :=
    isolatedBaseExact inputs setup occ hb hk eq precise
  have room : heap.cells.val.length + D.members.length + 2 < Usize.max := by
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have fit : base.val ≤ AddressWidth.w32.roomLimit :=
      le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        ((Nat.le_mul_of_pos_right _ (by decide : 0 < bCell)).trans precise)
    have cap : AddressWidth.w32.roomLimit = 2 ^ 29 := by decide
    unfold requestBase at value
    dsimp only at value
    omega
  obtain ⟨⟨places,roots⟩,call,-,-,-,⟨D',hd,start,-⟩,-⟩ := spec_imp_exists
    (root_places_spec rep wf small setup.planned.haccepted.htyped.1
      (fun D' hd => by rw [root] at hd; cases hd; exact room))
  rw [root] at hd
  cases hd
  have start' : roots.cells.val.length ≤ initial.val + D.members.length + 1 :=
    start.trans (Nat.add_le_add_right (Nat.add_le_add_right paths _) _)
  refine ⟨D,shape,lists,root,hs,hl,shapes,lengths,places,roots,call,start',?_⟩
  intro total E es law answer sub growth
  have run := entryHeapWithin setup budget law answer sub (lists := lists) (shape := shape)
    (initial := initial.val) (members := D.members.length) (total := total.cells.val.length) (by omega)
  suffices limit : total.cells.val.length ≤
      base.val + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) from
    ⟨limit,(Nat.mul_le_mul_right _ (Nat.add_le_add_right limit _)).trans precise⟩
  rw [value]
  simp only [requestBase,RunRates.ofBounds,Nat.zero_mul,Nat.add_zero,Nat.add_assoc] at run ⊢
  omega

end Lemma.Bytes
