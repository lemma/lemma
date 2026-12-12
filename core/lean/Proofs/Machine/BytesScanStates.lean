module
public import Proofs.Machine.BytesTotal
public import Proofs.Machine.ScanCore

/-! Package M (the machine): every state of the loops of the scan of a value and of the places that
it gives as a swept value fits in bytes.

`scan_value` walks the ready values inside a value in a heap it does not change: its loops
(`absorb_loop0`, `absorb_loop1`, `scan_value_loop`) keep a scan whose tables and stack hold
distinct cells of the heap (`SeenOk`, `InstsOk`), and whose set of places holds the places of the
pending elements of the value, at most one for each cell (`pendIn_places_length_le`). So a scan fits
when the heap has at most `2^55` cells (`ScanFits`). `swept_by_value` then adds the places of the
members of each instance it found (`swept_by_value_loop`, `add_member_places_loop`): places that the
value gives as a swept value (`FoundBy`), which the callers (`add_value_places` in `total`,
`sweep_place` in `sweep`) have as places of the answer of reference; each such place adds at most
one cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-! ## The scan of a value -/

/-- Every vector of a scan fits in bytes: its set of places, its instances and their table, the
table of the values reached and the stack. -/
def ScanFits (s : eval.machine.Scan) : Prop :=
  PlaceSetFits s.places ∧ VecFits s.instances.val.length slotBytes ∧
    (VecFits s.instance_index.entries.val.length keyEntryBytes ∧
      VecFits s.instance_index.slots.val.length slotBytes) ∧
    (VecFits s.seen.entries.val.length keyEntryBytes ∧ VecFits s.seen.slots.val.length slotBytes) ∧
    VecFits s.work.items.val.length slotBytes

/-- A scan whose tables hold distinct cells of a heap of at most `2^55` cells, and whose set of
places holds at most twice as many places, fits in bytes. -/
theorem scanFits_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {s : eval.machine.Scan} {N : Nat} {S : List Usize} {ps : List Place}
    (hS : SeenOk s N S) (hI : InstsOk s N) (hP : PlaceSetRep nodes heap s.places ps)
    (hps : ps.length ≤ 2 * N) (hN : N ≤ 2 ^ 55) : ScanFits s := by
  have hil : s.instances.val.length ≤ N := scan_nodup_length_le _ N hI.2.1 hI.2.2.1
  refine ⟨hP.bytes (by omega), ?_, instsOk_index_bytes hI (by omega),
    seenOk_seen_bytes hS (by omega), seenOk_work_bytes hS (by omega)⟩
  unfold VecFits slotBytes isizeMax
  omega

/-- Distinct places of pending elements of a list of the heap are at most its cells. -/
theorem pendIn_places_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {of_place : Bool} {ts : List Usize} {j : Nat} (l : List Place) (hnd : l.Nodup)
    (hsub : ∀ π ∈ l, ∃ p ∈ pendIn heap of_place ts j, PlaceRep nodes heap p π) :
    l.length ≤ heap.cells.val.length := by
  refine scan_nodup_length_le_of_inj l heap.cells.val.length
    (fun π n => ∃ q : eval.outcome.Place, heap.cells.val[n]? = some (.Pending q.expr q.frame) ∧
      PlaceRep nodes heap q π) hnd ?_ ?_
  · intro π hπ
    obtain ⟨q, hq, hqπ⟩ := hsub π hπ
    unfold pendIn at hq
    split at hq
    · obtain ⟨t, -, htq⟩ := List.mem_filterMap.mp hq
      cases hc : heap.cells.val[t.val]? with
      | none => simp [pendingOf, hc] at htq
      | some c =>
        cases c with
        | Pending e f =>
          simp only [pendingOf, hc, Option.some.injEq] at htq
          subst htq
          exact ⟨t.val, (List.getElem?_eq_some_iff.mp hc).1, ⟨f, e⟩, hc, hqπ⟩
        | _ => simp [pendingOf, hc] at htq
    · simp at hq
  · rintro a - b - n ⟨q, hq, hqa⟩ ⟨q', hq', hqb⟩
    rw [hq] at hq'
    have hqq : q = q' := by
      obtain ⟨qf, qe⟩ := q
      obtain ⟨qf', qe'⟩ := q'
      simp only [Option.some.injEq, eval.heap.Cell.Pending.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rfl
    subst hqq
    exact placeFun hqa hqb

/-- A list of distinct items each of which is in `ps` or holds `Q` has at most the items of `ps`
and `N` more, when at most `N` distinct items hold `Q`. -/
theorem nodup_split_length_le {α : Type} {l ps : List α} {Q : α → Prop} {N : Nat}
    (hnd : l.Nodup) (h : ∀ a ∈ l, a ∈ ps ∨ Q a)
    (hQ : ∀ l' : List α, l'.Nodup → (∀ a ∈ l', Q a) → l'.length ≤ N) :
    l.length ≤ ps.length + N := by
  classical
  have h1 : (l.filter (fun a => decide (a ∈ ps))).length ≤ ps.length :=
    ((hnd.filter _).subperm (fun a ha => by simpa using (List.mem_filter.mp ha).2)).length_le
  have h2 : (l.filter (fun a => !decide (a ∈ ps))).length ≤ N := by
    refine hQ _ (hnd.filter _) (fun a ha => ?_)
    obtain ⟨hal, hn⟩ := List.mem_filter.mp ha
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hn
    exact (h a hal).resolve_left hn
  have := List.length_eq_length_filter_add (l := l) (fun a => decide (a ∈ ps))
  omega

/-- The invariant of `absorb_loop0` (the elements of a list), as its spec writes it, in a scan of
the heap with `N` its cells. -/
abbrev Absorb0Inv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (scan : eval.machine.Scan) (of_place : Bool) (ts : Slice Usize) (ps : List Place)
    (S : List Usize) (q : eval.machine.Scan × Usize) : Prop :=
  q.2.val ≤ ts.val.length ∧ q.1.instances = scan.instances ∧
    q.1.instance_index = scan.instance_index ∧ (of_place = false → q.1.places = scan.places) ∧
    (∃ psk, PlaceSetRep nodes heap q.1.places psk ∧ psk.Nodup ∧
      ∀ π, π ∈ psk ↔ π ∈ ps ∨ ∃ p ∈ pendIn heap of_place ts.val q.2.val, PlaceRep nodes heap p π) ∧
    ∃ new, SeenOk q.1 heap.cells.val.length (S ++ new) ∧
      (∀ y ∈ new, y ∈ (ts.val.take q.2.val).filterMap (readyOf heap) ∧ y ∉ S) ∧
      (∀ y ∈ (ts.val.take q.2.val).filterMap (readyOf heap), y ∈ S ++ new) ∧
      idsOf q.1.work = idsOf scan.work ++ new

/-- The invariant of `absorb_loop1` (the rows of a table), as its spec writes it. -/
abbrev Absorb1Inv (N : Nat) (scan : eval.machine.Scan) (rows : Slice eval.heap.Row)
    (q : eval.machine.Scan × Usize) : Prop :=
  q.2.val ≤ rows.val.length ∧ q.1.places = scan.places ∧
    q.1.seen = scan.seen ∧ q.1.work = scan.work ∧ InstsOk q.1 N ∧
    ∀ y, y ∈ q.1.instances.val ↔ y ∈ scan.instances.val ∨
      y ∈ (rows.val.take q.2.val).map (·.instance)

/-- The invariant of `scan_value_loop`, as its spec writes it. -/
abbrev ScanValueInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (x : Usize)
    (scan : eval.machine.Scan) (s : eval.machine.Scan) : Prop :=
  s.places = scan.places ∧ SeenOk s heap.cells.val.length (seenOf s) ∧
    (∀ y ∈ seenOf s, ReadyReach heap x y ∧ ∃ w', ValueRep nodes heap y.val w') ∧
    x ∈ seenOf s ∧ (∀ y ∈ idsOf s.work, y ∈ seenOf s) ∧
    InstsOk s heap.cells.val.length ∧
    (∀ j ∈ s.instances.val, ∃ y ∈ seenOf s, j ∈ heldInstsOf heap y) ∧
    (∀ y ∈ seenOf s, y ∉ idsOf s.work →
      (∀ k ∈ readyKidsOf heap y, k ∈ seenOf s) ∧
      ∀ j ∈ heldInstsOf heap y, j ∈ s.instances.val)

/-- Every state of the loop over the elements of a list in a scan (`absorb_loop0`) fits in bytes,
for a heap of at most `2^55` cells, from a scan whose places are at most the cells (none for the
scan of a value, which starts with an empty set, and those of that scan after). -/
theorem absorb0_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {scan : eval.machine.Scan} {of_place : Bool} {ts : Slice Usize} {ps : List Place}
    {S : List Usize} {q : eval.machine.Scan × Usize} (hN : heap.cells.val.length ≤ 2 ^ 55)
    (hI : InstsOk scan heap.cells.val.length) (hps : ps.length ≤ heap.cells.val.length)
    (hq : Absorb0Inv nodes heap scan of_place ts ps S q) : ScanFits q.1 := by
  obtain ⟨-, hi, hx, -, ⟨psk, hP, hnd, hmem⟩, new, hS, -⟩ := hq
  have hI' : InstsOk q.1 heap.cells.val.length := by
    unfold InstsOk
    rw [hi, hx]
    exact hI
  have hl : psk.length ≤ ps.length + heap.cells.val.length :=
    nodup_split_length_le hnd (fun π hπ => (hmem π).mp hπ)
      (fun l hl hQ => pendIn_places_length_le l hl hQ)
  exact scanFits_of hS hI' hP (by omega) hN

/-- Every state of the loop over the rows of a table in a scan (`absorb_loop1`) fits in bytes, for
a heap of at most `2^55` cells, from a scan whose places are at most the cells. -/
theorem absorb1_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {scan : eval.machine.Scan} {rows : Slice eval.heap.Row} {S : List Usize} {ps : List Place}
    {q : eval.machine.Scan × Usize} (hN : heap.cells.val.length ≤ 2 ^ 55)
    (hS : SeenOk scan heap.cells.val.length S) (hP : PlaceSetRep nodes heap scan.places ps)
    (hps : ps.length ≤ heap.cells.val.length)
    (hq : Absorb1Inv heap.cells.val.length scan rows q) : ScanFits q.1 := by
  obtain ⟨-, hpl, hse, hwo, hI, -⟩ := hq
  have hS' : SeenOk q.1 heap.cells.val.length S := by
    unfold SeenOk
    rw [hse, hwo]
    exact hS
  rw [← hpl] at hP
  exact scanFits_of hS' hI hP (by omega) hN

/-- Every state of the walk of a scan (`scan_value_loop`) fits in bytes, for a heap of at most
`2^55` cells, from a scan whose places are at most the cells. -/
theorem scanValue_bytes {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {scan s : eval.machine.Scan} {ps : List Place} (hN : heap.cells.val.length ≤ 2 ^ 55)
    (hP : PlaceSetRep nodes heap scan.places ps) (hps : ps.length ≤ heap.cells.val.length)
    (hq : ScanValueInv nodes heap x scan s) : ScanFits s := by
  obtain ⟨hpl, hS, -, -, -, hI, -⟩ := hq
  rw [← hpl] at hP
  exact scanFits_of hS hI hP (by omega) hN

/-! ## The places that a value gives as a swept value -/

/-- The invariant of `swept_by_value_loop`, as its spec writes it. -/
abbrev SweptByInv (ctx : eval.context.Ctx) (heap0 : eval.heap.Heap) (P : Program)
    (v : alloc.vec.Vec Usize) (ps0 : List Place)
    (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) : Prop :=
  q.2.2.val ≤ v.val.length ∧ HeapExtends heap0 q.1 ∧
    WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 ∧
    ∃ psk, PlaceSetRep ctx.program.exprs.nodes.val q.1 q.2.1 psk ∧
      psk.Nodup ∧
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ v.val.take q.2.2.val,
        InstPlaces ctx.program.exprs.nodes.val heap0 P y π) ∧
      q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length

/-- The invariant of `add_member_places_loop`, as its spec writes it. -/
abbrev MembersInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (inst : Usize)
    (J : Instance) (D : Definition) (ps0 : List Place)
    (q : eval.heap.Heap × eval.machine.PlaceSet × Usize) : Prop :=
  q.2.2.val ≤ D.members.length ∧ HeapExtends heap q.1 ∧
    WfHeap nodes q.1 ∧ CellsSmall q.1 ∧
    InstanceRep nodes q.1 inst.val J ∧
    ∃ psk, PlaceSetRep nodes q.1 q.2.1 psk ∧ psk.Nodup ∧
      (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J (D.members.take q.2.2.val)) ∧
      q.1.cells.val.length + ps0.length ≤ heap.cells.val.length + psk.length

/-- A heap within `CallCells` with one more cell than one within `CallCells` with `a` for each place
of the answer of reference it adds fits in bytes. -/
theorem callCells_step {c : Ctx} {E es : List Entry} {a n0 n : Nat}
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hE : IsAnswer c E)
    (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40) (hA : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) (ha : a ≤ 64) (h0 : CallCells c E es a n0)
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (hn : heap.cells.val.length ≤ n0 + E.length)
    (hn' : n = heap.cells.val.length) :
    HeapBytes heap ∧ CallCells c E es (a + 1) n := by
  subst hn'
  have hc : CallCells c E es (a + 1) heap.cells.val.length := by
    unfold CallCells at h0 ⊢
    have hm := Nat.add_mul a 1 E.length
    omega
  exact ⟨heapBytes_of_callCells hw hcs hE hEl hSupE hA hsub (by omega) hc, hc⟩

section Swept

variable {ctx : eval.context.Ctx} {c : Ctx} {E : List Entry} {w : Value}
  (hEl : E.length ≤ longest) (hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π)

include hEl hfound in
/-- Every state of the loop over the instances that the scan of a swept value found
(`swept_by_value_loop`) has a set of places that fits in bytes, and adds at most one cell for each
place of the answer of reference: its places are places that the value gives (`FoundBy`). -/
theorem sweptBy_bytes {heap0 : eval.heap.Heap} {x : Usize} {scan : eval.machine.Scan}
    {ps0 : List Place} (hx : ValueRep ctx.program.exprs.nodes.val heap0 x.val w)
    (himemI : ∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap0 x y ∧ j ∈ heldInstsOf heap0 y)
    (hps0 : ∀ π ∈ ps0, FoundBy c w π)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : SweptByInv ctx heap0 c.prog scan.instances ps0 q) :
    PlaceSetFits q.2.1 ∧ q.1.cells.val.length ≤ heap0.cells.val.length + E.length ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 := by
  obtain ⟨-, -, hw, hcs, psk, hP, hnd, hmem, hlen⟩ := hq
  have hF : ∀ π ∈ psk, ∃ e ∈ E, e.place = π := by
    intro π hπ
    refine hfound π ?_
    rcases (hmem π).mp hπ with h | ⟨y, hy, J, D, hJ, hD, hm⟩
    · exact hps0 π h
    · obtain ⟨y', hr, hj⟩ := (himemI y).mp (List.mem_of_mem_take hy)
      obtain ⟨w', hv, -⟩ := reach_inside hx hr
      obtain ⟨J', hJ', -⟩ := insts_rep hv hj
      have hJJ : J' = J := instanceFun hJ' J hJ
      subst hJJ
      have hins : Inside w (.inst J') := reach_inst_inside hx hr hj hJ'
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨J', D, m, hins, hD, hmm, rfl⟩
  have hl := nodup_places_length_le hnd hF
  refine ⟨hP.bytes (by unfold longest at hEl; omega), by omega, hw, hcs⟩

include hEl hfound in
/-- Every state of the loop over the members of an instance inside a swept value
(`add_member_places_loop`) has a set of places that fits in bytes, and adds at most one cell for
each place of the answer of reference: its places are places that the value gives (`FoundBy`). -/
theorem members_bytes {heap : eval.heap.Heap} {inst : Usize} {J : Instance} {D : Definition}
    {ps0 : List Place} (hJ : Inside w (.inst J)) (hD : c.prog.definitions[J.definition]? = some D)
    (hps0 : ∀ π ∈ ps0, FoundBy c w π) {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : MembersInv ctx.program.exprs.nodes.val heap inst J D ps0 q) :
    PlaceSetFits q.2.1 ∧ q.1.cells.val.length ≤ heap.cells.val.length + E.length ∧
      WfHeap ctx.program.exprs.nodes.val q.1 ∧ CellsSmall q.1 := by
  obtain ⟨-, -, hw, hcs, -, psk, hP, hnd, hmem, hlen⟩ := hq
  have hF : ∀ π ∈ psk, ∃ e ∈ E, e.place = π := by
    intro π hπ
    refine hfound π ?_
    rcases (hmem π).mp hπ with h | h
    · exact hps0 π h
    · obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨J, D, m, hJ, hD, List.mem_of_mem_take hmm, rfl⟩
  have hl := nodup_places_length_le hnd hF
  refine ⟨hP.bytes (by unfold longest at hEl; omega), by omega, hw, hcs⟩

end Swept

/-- A heap within `CallCells` (`a` up to `128`) of an answer of places of an answer of reference
within `longest` has at most `2^55` cells. -/
theorem callCells_le {c : Ctx} {E es : List Entry} {a n : Nat} (hE : IsAnswer c E)
    (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40) (hA : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) (ha : a ≤ 128) (h : CallCells c E es a n) :
    n ≤ 2 ^ 55 := by
  have hf := callCells_fits hEl (entries_le hE hA hsub) (supSum_le_of_ref hA hsub hSupE) ha h
  unfold VecFits keyedIndexBytes isizeMax at hf
  omega

end Lemma.Machine
