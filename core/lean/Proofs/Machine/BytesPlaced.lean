module
public import Proofs.Machine.PlacedFrom

/-! Package M (the machine): the sets of places of `placed_from` fit in bytes in every state of
their loops. Every loop over the places that a rule may read (`rule_places_loop0`,
`rule_places_loop1`, `add_value_places_loop0`, `add_element_places_loop`,
`add_size_places_loop0_loop0`, `add_size_places_loop0`, `add_value_places_loop1`) keeps a
`PlaceSet` of distinct places, the places it started with and those of a prefix of what it adds; all
of them are places of the answer of reference (`hcard` of the loops, `hin` of the callers), so the
set has at most `longest` places and fits in bytes (`PlaceSetRep.bytes`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The bytes of a set of places, for a set of distinct places all of which are places of an answer
of reference within `longest`. -/
abbrev PlaceSetFits (s : eval.machine.PlaceSet) : Prop :=
  VecFits s.places.val.length placeBytes ∧ VecFits s.index.entries.val.length keyEntryBytes ∧
    VecFits s.index.slots.val.length slotBytes

/-- A set of places whose places are those it started with and those that `Q` holds of, all of
them places of the answer of reference `E` within `longest`, fits in bytes. -/
theorem placeSet_state_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {s : eval.machine.PlaceSet} {ps0 : List Place} {Q : Place → Prop} {E : List Entry}
    (h : ∃ psk, PlaceSetRep nodes heap s psk ∧ psk.Nodup ∧ ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ Q π)
    (hE : ∀ π, π ∈ ps0 ∨ Q π → ∃ e ∈ E, e.place = π) (hEl : E.length ≤ longest) :
    PlaceSetFits s := by
  obtain ⟨psk, hps, hnd, hmem⟩ := h
  have hl := nodup_places_length_le hnd (fun π hπ => hE π ((hmem π).mp hπ))
  exact hps.bytes (by unfold longest at hEl; omega)

/-- Every state of the loop over the reads of an entry (`rule_places_loop0`). -/
theorem readsLoop_state_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps0 qs : List Place} {E : List Entry} {q : eval.machine.PlaceSet × Usize}
    (hq : q.2.val ≤ qs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
      ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ qs.take q.2.val)
    (hE : ∀ π, π ∈ ps0 ∨ π ∈ qs → ∃ e ∈ E, e.place = π) (hEl : E.length ≤ longest) :
    PlaceSetFits q.1 :=
  placeSet_state_bytes hq.2 (fun π h => hE π (h.imp id List.mem_of_mem_take)) hEl

/-- Every state of the loop over the parts of the expression of a place (`rule_places_loop1`). -/
theorem partsLoop_state_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap} {Φ : Frame}
    {ps0 : List Place} {xs : List Expr} {E : List Entry} {q : eval.machine.PlaceSet × Usize}
    (hq : q.2.val ≤ xs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
      ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ x ∈ xs.take q.2.val, π = ⟨Φ, x⟩)
    (hE : ∀ π, (π ∈ ps0 ∨ ∃ x ∈ xs, π = ⟨Φ, x⟩) → ∃ e ∈ E, e.place = π)
    (hEl : E.length ≤ longest) : PlaceSetFits q.1 :=
  placeSet_state_bytes hq.2 (fun π h => hE π (h.imp id fun ⟨x, hx, hπ⟩ =>
    ⟨x, List.mem_of_mem_take hx, hπ⟩)) hEl

/-- Every state of the loop over the places that a value reaches (`add_value_places_loop0`). -/
theorem sweptLoop_state_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps0 qs : List Place} {E : List Entry} {q : eval.machine.PlaceSet × Usize}
    (hq : q.2.val ≤ qs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
      ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ qs.take q.2.val)
    (hE : ∀ π, π ∈ ps0 ∨ π ∈ qs → ∃ e ∈ E, e.place = π) (hEl : E.length ≤ longest) :
    PlaceSetFits q.1 :=
  readsLoop_state_bytes hq hE hEl

/-- Every state of the loop over the elements of a list operator (`add_element_places_loop`). -/
theorem elementLoop_state_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {Φ : Frame} {e B : Expr} {ts : List Thunk} {ps0 : List Place} {E : List Entry}
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : q.2.2.val ≤ ts.length ∧ Grew nodes heap q.1 (3 * q.2.2.val) ∧
      ∃ psk, PlaceSetRep nodes q.1 q.2.1 psk ∧ psk.Nodup ∧
        ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ElemPlaces Φ e B ts q.2.2.val π)
    (hE : ∀ π, (π ∈ ps0 ∨ ElemPlaces Φ e B ts ts.length π) → ∃ x ∈ E, x.place = π)
    (hEl : E.length ≤ longest) : PlaceSetFits q.2.1 :=
  placeSet_state_bytes hq.2.2 (fun π h => hE π (h.imp id fun ⟨k, t, hk, ht, hπ⟩ =>
    ⟨k, t, by omega, ht, hπ⟩)) hEl

/-- Every state of the loop over the rows of a table of units (`add_size_places_loop0_loop0`). -/
theorem rowsLoop_state_bytes {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {J : Instance} {T : Table} {ps0 : List Place} {E : List Entry}
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : q.2.2.val ≤ T.rows.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure (T.rows.take q.2.2.val)) ∧
        q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length)
    (hE : ∀ π, (π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure T.rows) → ∃ x ∈ E, x.place = π)
    (hEl : E.length ≤ longest) : PlaceSetFits q.2.1 := by
  obtain ⟨-, -, -, -, -, psk, hps, hnd, hmem, -⟩ := hq
  refine placeSet_state_bytes ⟨psk, hps, hnd, hmem⟩ (fun π h => hE π (h.imp id fun hr => ?_)) hEl
  unfold rowPlacesS at hr ⊢
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  exact List.mem_map.mpr ⟨r, List.mem_of_mem_take hr', rfl⟩

/-- Every state of the loop over the tables of units of a definition (`add_size_places_loop0`). -/
theorem tablesLoop_state_bytes {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {J : Instance} {D : Definition} {ps0 : List Place} {E : List Entry}
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : q.2.2.val ≤ D.tables.length ∧ HeapExtends heap q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J ⟨D.members, D.key, D.tables.take q.2.2.val⟩) ∧
        q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length)
    (hE : ∀ π, (π ∈ ps0 ∨ π ∈ sizePlacesS J D) → ∃ x ∈ E, x.place = π)
    (hEl : E.length ≤ longest) : PlaceSetFits q.2.1 := by
  obtain ⟨-, -, -, -, -, psk, hps, hnd, hmem, -⟩ := hq
  refine placeSet_state_bytes ⟨psk, hps, hnd, hmem⟩ (fun π h => hE π (h.imp id fun hr => ?_)) hEl
  simp only [sizePlacesS, List.mem_flatMap] at hr ⊢
  obtain ⟨T, hT, hr⟩ := hr
  exact ⟨T, List.mem_of_mem_take hT, hr⟩

/-- Every state of the loop over the instances that a value reaches (`add_value_places_loop1`). -/
theorem instancesLoop_state_bytes {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap}
    {P : Program} {scan : eval.machine.Scan} {ps0 : List Place} {E : List Entry}
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : q.2.2.val ≤ scan.instances.val.length ∧ HeapExtends heap0 q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
      ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ scan.instances.val.take q.2.2.val,
          InstSizes ctx.program.exprs.nodes.val heap0 P y π) ∧
        q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length)
    (hE : ∀ π, (π ∈ ps0 ∨ ∃ y ∈ scan.instances.val,
      InstSizes ctx.program.exprs.nodes.val heap0 P y π) → ∃ x ∈ E, x.place = π)
    (hEl : E.length ≤ longest) : PlaceSetFits q.2.1 := by
  obtain ⟨-, -, -, -, psk, hps, hnd, hmem, -⟩ := hq
  exact placeSet_state_bytes ⟨psk, hps, hnd, hmem⟩ (fun π h => hE π (h.imp id
    fun ⟨y, hy, hs⟩ => ⟨y, List.mem_of_mem_take hy, hs⟩)) hEl

/-! ## The states of the loops in a run of `total`

In a run of `total` (`run_total`), `placed_from` is called from a place `π0` of the request: after
the run from `π0` the memo is an answer `es` of places of the answer of reference `E` in which `π0`
is placed and has an entry (`PlacedAt`; `placed_from_spec` has it after `run_place_keeping`, and
after the run from the list of a list operator in `add_element_places`). Every set of places that a
loop of `placed_from` keeps holds the places it started with and those it adds, all of them places
that `placed_from` gives from `π0` (`PlacedStep`), so places of `E`. The theorems below take the
invariant of each loop as its spec writes it, the places it starts with as places that `π0` gives,
and what it adds as the caller gives it; no premise on `E` is left. -/

/-- The context of a call of `placed_from` from `π0` in a run of `total`: the memo is an answer of
places of the answer of reference, in which `π0` is placed and has an entry. -/
def PlacedAt (c : Ctx) (E es : List Entry) (π0 : Place) : Prop :=
  IsAnswer c es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ PlacedIn c es π0 ∧ HasEntry es π0

/-- A place that `placed_from` gives from a place of its context is a place of the answer of
reference. -/
theorem PlacedAt.place {c : Ctx} {E es : List Entry} {π0 π : Place} (hdet : Determinism c)
    (hE : IsAnswer c E) (hEP : ∀ π, PlacedIn c E π → HasEntry E π) (hat : PlacedAt c E es π0)
    (h : PlacedStep c es π0 π) : ∃ e ∈ E, e.place = π :=
  hEP _ ((placedIn_of_step hat.2.2.1 hat.2.2.2 h).mono
    (fun π o h => ofEntries_le_ref hdet hat.1 hE hat.2.1 π o h))

/-- The places that the rule of `π0` may read are places that `placed_from` gives from it. -/
theorem PlacedAt.rule {c : Ctx} {E es : List Entry} {π0 π : Place} (hat : PlacedAt c E es π0)
    (h : RulePlaces es π0 π) : PlacedStep c es π0 π :=
  Or.inl ((mayRead_iff hat.1 ⟨[], (List.append_nil es).symm⟩ hat.2.2.2).mpr (Or.inl h))

/-- The places of the body of a list operator in the frames of the elements of its list are places
that `placed_from` gives from it. -/
theorem PlacedAt.elem {c : Ctx} {E es : List Entry} {π0 π : Place} (hat : PlacedAt c E es π0)
    (h : ElemStep es π0 π) : PlacedStep c es π0 π :=
  Or.inl ((mayRead_iff hat.1 ⟨[], (List.append_nil es).symm⟩ hat.2.2.2).mpr (Or.inr h))

/-- The invariant of `rule_places_loop0` and `add_value_places_loop0`. -/
abbrev ReadsInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps0 qs : List Place)
    (q : eval.machine.PlaceSet × Usize) : Prop :=
  q.2.val ≤ qs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
    ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ qs.take q.2.val

/-- The invariant of `rule_places_loop1`. -/
abbrev PartsInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (Φ : Frame)
    (ps0 : List Place) (xs : List Expr) (q : eval.machine.PlaceSet × Usize) : Prop :=
  q.2.val ≤ xs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
    ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ x ∈ xs.take q.2.val, π = ⟨Φ, x⟩

/-- The invariant of `add_element_places_loop`. -/
abbrev ElemInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (Φ : Frame) (e B : Expr)
    (ts : List Thunk) (ps0 : List Place) (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) :
    Prop :=
  q.2.2.val ≤ ts.length ∧ Grew nodes heap q.1 (3 * q.2.2.val) ∧
    ∃ psk, PlaceSetRep nodes q.1 q.2.1 psk ∧ psk.Nodup ∧
      ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ElemPlaces Φ e B ts q.2.2.val π

/-- The invariant of `add_size_places_loop0_loop0`. -/
abbrev RowsInv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (inst : Usize) (J : Instance)
    (T : Table) (ps0 : List Place) (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) : Prop :=
  q.2.2.val ≤ T.rows.length ∧ HeapExtends heap q.1 ∧
    WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
    ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure (T.rows.take q.2.2.val)) ∧
      q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length

/-- The invariant of `add_size_places_loop0`. -/
abbrev TablesInv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (inst : Usize) (J : Instance)
    (D : Definition) (ps0 : List Place) (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) :
    Prop :=
  q.2.2.val ≤ D.tables.length ∧ HeapExtends heap q.1 ∧
    WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    InstanceRep ctx.program.exprs.nodes.val q.1 inst.val J ∧
    ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J ⟨D.members, D.key, D.tables.take q.2.2.val⟩) ∧
      q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length

/-- The invariant of `add_value_places_loop1`. -/
abbrev InstancesInv (ctx : eval.context.Ctx) (heap0 : eval.heap.Heap) (P : Program)
    (scan : eval.machine.Scan) (ps0 : List Place)
    (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) : Prop :=
  q.2.2.val ≤ scan.instances.val.length ∧ HeapExtends heap0 q.1 ∧
    WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧ psk.Nodup ∧
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ scan.instances.val.take q.2.2.val,
        InstSizes ctx.program.exprs.nodes.val heap0 P y π) ∧
      q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length

section InTotal

variable {c : Ctx} {E es : List Entry} {π0 : Place} {ps0 : List Place}
  (hdet : Determinism c) (hE : IsAnswer c E) (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
  (hEl : E.length ≤ longest) (hat : PlacedAt c E es π0)
  (hps0 : ∀ π ∈ ps0, PlacedStep c es π0 π)

include hdet hE hEP hEl hat hps0

/-- In a run of `total`, every state of the loop over the reads of the entry of `π0`
(`rule_places_loop0`) has a set of places that fits in bytes. -/
theorem readsLoop_total_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {qs : List Place} (hqs : ∃ e ∈ es, e.place = π0 ∧ qs = e.reads)
    {q : eval.machine.PlaceSet × Usize} (hq : ReadsInv nodes heap ps0 qs q) : PlaceSetFits q.1 := by
  obtain ⟨e, he, hep, rfl⟩ := hqs
  refine readsLoop_state_bytes hq (fun π h => hat.place hdet hE hEP ?_) hEl
  rcases h with h | h
  · exact hps0 π h
  · exact hat.rule (Or.inl ⟨e, he, hep, h⟩)

/-- In a run of `total`, every state of the loop over the parts of the expression of `π0`
(`rule_places_loop1`) has a set of places that fits in bytes. -/
theorem partsLoop_total_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {q : eval.machine.PlaceSet × Usize}
    (hq : PartsInv nodes heap π0.frame ps0 π0.expr.framedParts q) : PlaceSetFits q.1 := by
  refine partsLoop_state_bytes hq (fun π h => hat.place hdet hE hEP ?_) hEl
  rcases h with h | h
  · exact hps0 π h
  · exact hat.rule (Or.inr h)

omit hEl in
/-- In a run of `total`, the places of the loop over the elements of the list of the list operator
of `π0` are places of the answer of reference. -/
theorem elementLoop_total_places {l B : Expr} {v : Value} {ts : List Thunk}
    (hb : π0.expr.bodyOp? = some (l, B))
    (hv : Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v)) (hts : v.asList? = some ts) :
    ∀ π, (π ∈ ps0 ∨ ElemPlaces π0.frame π0.expr B ts ts.length π) → ∃ x ∈ E, x.place = π := by
  intro π h
  refine hat.place hdet hE hEP ?_
  rcases h with h | h
  · exact hps0 π h
  · exact hat.elem ⟨l, B, v, ts, hb, hv, hts, h⟩

/-- In a run of `total`, every state of the loop over the elements of the list of the list operator
of `π0` (`add_element_places_loop`) has a set of places that fits in bytes. -/
theorem elementLoop_total_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {l B : Expr} {v : Value} {ts : List Thunk} (hb : π0.expr.bodyOp? = some (l, B))
    (hv : Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v)) (hts : v.asList? = some ts)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : ElemInv nodes heap π0.frame π0.expr B ts ps0 q) : PlaceSetFits q.2.1 :=
  elementLoop_state_bytes hq (elementLoop_total_places hdet hE hEP hat hps0 hb hv hts) hEl

omit hEl in
/-- In a run of `total`, the list of the list operator of `π0` has at most as many elements as the
answer of reference has entries: the places of the body in the frames of its elements are distinct
places of it. -/
theorem elementLoop_total_len {l B : Expr} {v : Value} {ts : List Thunk}
    (hb : π0.expr.bodyOp? = some (l, B))
    (hv : Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v)) (hts : v.asList? = some ts) :
    ts.length ≤ E.length := by
  obtain ⟨el, hell, helnd, helm⟩ := elem_list π0.frame π0.expr B ts
  rw [← hell]
  exact nodup_places_length_le helnd (fun x hx =>
    elementLoop_total_places hdet hE hEP hat hps0 hb hv hts x (Or.inr (helm x hx)))

/-- In a run of `total`, every state of the loop over the places that the value of `π0` gives as a
swept value (`add_value_places_loop0`) has a set of places that fits in bytes. -/
theorem sweptLoop_total_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {w : Value} {qs : List Place} (hw : Memo.ofEntries es π0 = some (.val w))
    (hqs : ∀ π ∈ qs, FoundBy c w π)
    {q : eval.machine.PlaceSet × Usize} (hq : ReadsInv nodes heap ps0 qs q) : PlaceSetFits q.1 := by
  refine sweptLoop_state_bytes hq (fun π h => hat.place hdet hE hEP ?_) hEl
  rcases h with h | h
  · exact hps0 π h
  · exact Or.inr ⟨w, hw, Or.inl (hqs π h)⟩

omit hEl in
/-- In a run of `total`, the places of the loop over the instances inside the value of `π0` are
places of the answer of reference. -/
theorem instancesLoop_total_places {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap}
    {x : Usize} {w : Value} {scan : eval.machine.Scan} (hw : Memo.ofEntries es π0 = some (.val w))
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 x.val w)
    (himemI : ∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap0 x y ∧ j ∈ heldInstsOf heap0 y) :
    ∀ π, (π ∈ ps0 ∨ ∃ y ∈ scan.instances.val,
      InstSizes ctx.program.exprs.nodes.val heap0 c.prog y π) → ∃ e ∈ E, e.place = π := by
  intro π h
  refine hat.place hdet hE hEP ?_
  rcases h with h | h
  · exact hps0 π h
  · exact Or.inr ⟨w, hw, Or.inr ((sizedBy_iff (c := c) hx himemI π).mpr h)⟩

/-- In a run of `total`, every state of the loop over the instances inside the value of `π0`
(`add_value_places_loop1`) has a set of places that fits in bytes. -/
theorem instancesLoop_total_bytes {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap}
    {x : Usize} {w : Value} {scan : eval.machine.Scan} (hw : Memo.ofEntries es π0 = some (.val w))
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 x.val w)
    (himemI : ∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap0 x y ∧ j ∈ heldInstsOf heap0 y)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : InstancesInv ctx heap0 c.prog scan ps0 q) : PlaceSetFits q.2.1 :=
  instancesLoop_state_bytes hq (instancesLoop_total_places hdet hE hEP hat hps0 hw hx himemI)
    hEl

omit hEl in
/-- In a run of `total`, the places of the loop over the tables of units of the definition of an
instance inside the value of `π0` are places of the answer of reference. -/
theorem tablesLoop_total_places {w : Value} {J : Instance} {D : Definition}
    (hw : Memo.ofEntries es π0 = some (.val w))
    (hJ : Inside w (.inst J)) (hD : c.prog.definitions[J.definition]? = some D) :
    ∀ π, (π ∈ ps0 ∨ π ∈ sizePlacesS J D) → ∃ e ∈ E, e.place = π := by
  intro π h
  refine hat.place hdet hE hEP ?_
  rcases h with h | h
  · exact hps0 π h
  · refine Or.inr ⟨w, hw, Or.inr ?_⟩
    unfold sizePlacesS rowPlacesS at h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨J, D, t, r, hJ, hD, ht, hr, rfl⟩

/-- In a run of `total`, every state of the loop over the tables of units of the definition of an
instance inside the value of `π0` (`add_size_places_loop0`) has a set of places that fits in
bytes. -/
theorem tablesLoop_total_bytes {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {w : Value} {J : Instance} {D : Definition} (hw : Memo.ofEntries es π0 = some (.val w))
    (hJ : Inside w (.inst J)) (hD : c.prog.definitions[J.definition]? = some D)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : TablesInv ctx heap inst J D ps0 q) : PlaceSetFits q.2.1 :=
  tablesLoop_state_bytes hq (tablesLoop_total_places hdet hE hEP hat hps0 hw hJ hD) hEl

omit hEl in
/-- In a run of `total`, the places of the loop over the rows of a table of units of the definition
of an instance inside the value of `π0` are places of the answer of reference. -/
theorem rowsLoop_total_places {w : Value} {J : Instance} {D : Definition} {T : Table}
    (hw : Memo.ofEntries es π0 = some (.val w)) (hJ : Inside w (.inst J))
    (hD : c.prog.definitions[J.definition]? = some D) (hT : T ∈ D.tables) :
    ∀ π, (π ∈ ps0 ∨ π ∈ rowPlacesS J T.measure T.rows) → ∃ e ∈ E, e.place = π := by
  intro π h
  refine hat.place hdet hE hEP ?_
  rcases h with h | h
  · exact hps0 π h
  · refine Or.inr ⟨w, hw, Or.inr ?_⟩
    unfold rowPlacesS at h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨J, D, T, r, hJ, hD, hT, hr, rfl⟩

/-- In a run of `total`, every state of the loop over the rows of a table of units of the definition
of an instance inside the value of `π0` (`add_size_places_loop0_loop0`) has a set of places that
fits in bytes. -/
theorem rowsLoop_total_bytes {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {w : Value} {J : Instance} {D : Definition} {T : Table}
    (hw : Memo.ofEntries es π0 = some (.val w)) (hJ : Inside w (.inst J))
    (hD : c.prog.definitions[J.definition]? = some D) (hT : T ∈ D.tables)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : RowsInv ctx heap inst J T ps0 q) : PlaceSetFits q.2.1 :=
  rowsLoop_state_bytes hq (rowsLoop_total_places hdet hE hEP hat hps0 hw hJ hD hT) hEl

end InTotal

end Lemma.Machine
