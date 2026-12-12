module
public import Proofs.Query.RustWorldRulesBodyRule
public import Proofs.Query.RustLists1End
public import Proofs.Query.RustWorldGlobalRead
public import Proofs.Steps.ListsElement
public import Proofs.Encode.IntakeCtx

/-! Part C9c of goal 5, run 1: the element functions of `world.rs` that read no record:
`add_elements` (the elements of a value that is a list or a table, none of another value),
`add_list_elements` (the elements of every list of a set of outcomes, `elemsOfVals (listsOf A)`) and
`given_rows` (`givenRowsEls`: at a `given` of a list of rows that the request supplies with rows, the
elements of the lists of the abstract step).

The elements are a set of thunk ids (`ThunksOf`, RustWorldRulesBodyRule.lean). The element of a
table is the ready thunk of the instance of its row, at most two cells (`element_spec`), each holding
one cell: the heap grows by at most two cells (`Grew`) and four cells and cells held (`HeapGrow`)
an element. The rooms are the cells after the growth (`*_room` gives them from the state of the heap
for one list: `CellsSmall`, `HeapBytes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Record Lemma.Link.Lists

variable {nodes : List ir.program.Node}

/-! ## The heap growth of `element` -/

/-- Interning a draft of at most one part, with no expression, as a spec. -/
theorem intern_step_spec {heap : eval.heap.Heap} {d : eval.heap.Draft}
    (hw : WfHeap nodes heap) (hwe : ¬ NeedsExprs d) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : DraftValid heap d) (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length)
    (hr : DraftInRange nodes.length d) (hk : KeysFit d) (hlen : (draftParts d).length ≤ 1) :
    eval.heap.Heap.intern heap d ⦃ r => HeapStep nodes heap r.2 ⦄ := by
  obtain ⟨id, heap', e, hs⟩ := intern_step hw hwe hroom hd hp hr hk hlen
  rw [e, spec_ok]
  exact hs

/-- **`element`** grows the heap by at most four cells and cells held: none for a list, the value
and the ready thunk of the instance of the row for a table. -/
theorem element_grow {heap : eval.heap.Heap} {value k : Usize} {x : Value} {ts : List Thunk}
    (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 < Usize.max)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length) :
    eval.cells.element heap value k ⦃ r => HeapGrow nodes 4 heap r.2 ⦄ := by
  cases hx
  case bool h => simp [Value.asList?] at hts
  case num hq hv h => simp [Value.asList?] at hts
  case amt hv hq hm h => simp [Value.asList?] at hts
  case text hp h => simp [Value.asList?] at hts
  case range hx hy h => simp [Value.asList?] at hts
  case inst hj h => simp [Value.asList?] at hts
  case list s ts' hs ht h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := ht.length_eq
    rw [HeapSpec.spanIds_length hs] at hl
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    step with ids_of_spec heap s hs as ⟨sl, hsl⟩
    have hlt : k.val < sl.val.length := by rw [hsl, HeapSpec.spanOf_length hs]; omega
    step as ⟨i, hi⟩
    exact HeapGrow.refl hwf 4
  case keyed s v rl hs hv hr h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hs] at hl
    have hk' : k.val < rl.length := by simpa using hk
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    step with rows_of_spec heap s hs as ⟨rows, hrows⟩
    have hlt : k.val < rows.val.length := by rw [hrows, HeapSpec.spanOf_length hs]; omega
    step as ⟨row, hrow⟩
    obtain ⟨I, ks, -, hI⟩ := rowsRep_get _ rl hr k.val row
      (by rw [← hrows, List.getElem?_eq_getElem hlt, hrow])
    have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    have hvi : eval.cells.value_inst heap row.instance ⦃ r => HeapStep nodes heap r.2 ⦄ :=
      intern_step_spec (d := .Inst row.instance) hwf (fun h => h) hl1 trivial
        (by simpa [draftParts] using instance_lt hI) trivial trivial (by simp [draftParts])
    step with spec_and (value_inst_spec heap row.instance I hwf hl1 hI) hvi
      as ⟨v1, h1, hg1, hv1, hs1⟩
    have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
    have htr : eval.cells.thunk_ready h1 v1 ⦃ r => HeapStep nodes h1 r.2 ⦄ :=
      intern_step_spec (d := .Ready v1) hg1.2.1 (fun h => h) hl2 trivial
        (by simpa [draftParts] using value_lt hv1) trivial trivial (by simp [draftParts])
    exact spec_mono htr fun r hr2 => hs1.trans hr2

/-! ## `add_elements` -/

/-- The elements of a value: those of its list, none of a value that is no list. -/
def valEls (x : Value) : List Thunk := (x.asList?).getD []

/-- **The cells `element` makes at an element of the value `x`** (rd-run-12): the value and the
ready thunk of the instance of the row for a table, none for a list (its thunk is a part of it). -/
def elemCost : Value → Nat
  | .keyed _ => 2
  | _ => 0

/-- The rows of a table, none of another value. -/
def keyedLen : Value → Nat
  | .keyed rows => rows.length
  | _ => 0

theorem elemCost_le (x : Value) : elemCost x ≤ 2 := by
  cases x <;> simp [elemCost]

theorem elemCost_mul (x : Value) : elemCost x * (valEls x).length = 2 * keyedLen x := by
  cases x <;> simp [elemCost, keyedLen, valEls, Value.asList?]

theorem keyedLen_le (x : Value) : keyedLen x ≤ (valEls x).length := by
  cases x <;> simp [keyedLen, valEls, Value.asList?]

/-- **`element` with its exact count of cells** (`elemCost`): the heap is kept for a list. -/
theorem element_cells {heap : eval.heap.Heap} {value k : Usize} {x : Value} {ts : List Thunk}
    (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 < Usize.max)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts) (hk : k.val < ts.length) :
    eval.cells.element heap value k ⦃ r =>
      r.2.cells.val.length ≤ heap.cells.val.length + elemCost x ⦄ := by
  have hs := element_spec heap value k x ts hwf hlen hx hts hk
  cases hx
  case bool h => simp [Value.asList?] at hts
  case num hq hv h => simp [Value.asList?] at hts
  case amt hv hq hm h => simp [Value.asList?] at hts
  case text hp h => simp [Value.asList?] at hts
  case range hx hy h => simp [Value.asList?] at hts
  case inst hj h => simp [Value.asList?] at hts
  case list s ts' hs' ht h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    unfold eval.cells.element; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok]
    have hl := ht.length_eq
    rw [HeapSpec.spanIds_length hs'] at hl
    have hlk : k < s.len := by
      show k.val < s.len.val
      omega
    simp only [massert, hlk, ↓reduceIte, Std.bind_ok]
    step with ids_of_spec heap s hs' as ⟨sl, hsl⟩
    have hlt : k.val < sl.val.length := by rw [hsl, HeapSpec.spanOf_length hs']; omega
    step as ⟨i, hi⟩
    simp [elemCost]
  case keyed s v rl hs' hv hr h =>
    exact spec_mono hs fun r hr2 => by have := hr2.1.2.2.1; simp only [elemCost]; omega

theorem elemsOfVals_eq (vs : List Value) : elemsOfVals vs = vs.flatMap valEls := rfl

theorem elemsOfVals_take_succ {vs : List Value} {k : Nat} (hk : k < vs.length) :
    elemsOfVals (vs.take (k + 1)) = elemsOfVals (vs.take k) ++ valEls vs[k] := by
  rw [elemsOfVals_eq, elemsOfVals_eq, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.flatMap_append, List.flatMap_singleton]

theorem take_succ_mem {ts : List Thunk} {j : Nat} (hj : j < ts.length) (t : Thunk) :
    t ∈ ts.take (j + 1) ↔ t ∈ ts.take j ∨ t = ts[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mem_append,
    List.mem_singleton]

/-- The loop of `add_elements`: each element `k` of the list `ts`, its thunk added. -/
theorem add_elements_loop_spec (heap0 : eval.heap.Heap) {v n : Usize} {x : Value} {ts : List Thunk}
    (hx : ValueRep nodes heap0 v.val x) (hts : ts ≠ [] → x.asList? = some ts)
    (hn : n.val = ts.length) {E0 : Thunk → Prop} {fam : eval.query.table.IdSet}
    (hroom : heap0.cells.val.length + elemCost x * ts.length + 3 ≤ Usize.max)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (j : Usize) (hj : j.val ≤ ts.length)
    (hg : Grew nodes heap0 heap (elemCost x * j.val)) (hG : HeapGrow nodes (4 * j.val) heap0 heap)
    (hf : el.families = fam)
    (hE : ThunksOf nodes heap el.elems (fun t => E0 t ∨ t ∈ ts.take j.val)) :
    eval.query.world.add_elements_loop heap v el n j ⦃ r =>
      Grew nodes heap0 r.1 (elemCost x * ts.length) ∧ HeapGrow nodes (4 * ts.length) heap0 r.1 ∧
      r.2.families = fam ∧ ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨ t ∈ ts) ⦄ := by
  have hc2 := elemCost_le x
  unfold eval.query.world.add_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.query.world.Elems × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.length ∧ Grew nodes heap0 q.1 (elemCost x * q.2.2.val) ∧
      HeapGrow nodes (4 * q.2.2.val) heap0 q.1 ∧ q.2.1.families = fam ∧
      ThunksOf nodes q.1 q.2.1.elems (fun t => E0 t ∨ t ∈ ts.take q.2.2.val))
  · rintro ⟨hp, e, i⟩ ⟨hi, hgp, hGp, hfp, hEp⟩
    simp only at hi hgp hGp hfp hEp ⊢
    unfold eval.query.world.add_elements_loop.body
    split_ifs with hlt
    · have hin : i.val < n.val := by scalar_tac
      have hits : i.val < ts.length := by omega
      have hts' : x.asList? = some ts := hts (List.ne_nil_of_length_pos (by omega))
      have hxp : ValueRep nodes hp v.val x := repMono hgp.1 hx
      have hji : elemCost x * i.val + elemCost x ≤ elemCost x * ts.length := by
        have := Nat.mul_le_mul_left (elemCost x) (show i.val + 1 ≤ ts.length by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have hl1 : hp.cells.val.length + 2 < Usize.max := by have := hgp.2.2.1; omega
      obtain ⟨⟨t1, h1⟩, he1, hpost1⟩ := spec_imp_exists
        (spec_and (spec_and (element_spec hp v i x ts hgp.2.1 hl1 hxp hts' hits)
          (element_grow hgp.2.1 hl1 hxp hts' hits)) (element_cells hgp.2.1 hl1 hxp hts' hits))
      rw [he1, bind_ok]
      obtain ⟨⟨hg1, ht1⟩, hG1⟩ := hpost1.1
      have hk1 : h1.cells.val.length ≤ hp.cells.val.length + elemCost x := hpost1.2
      have hc1 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hgp.2.2.1; omega
      step with thunksOf_insert (thunksOf_mono hg1.1 hEp) ht1 hc1 as ⟨u, is, his⟩
      step as ⟨i', hi'⟩
      have hg1' : Grew nodes hp h1 (elemCost x) := ⟨hg1.1, hg1.2.1, hk1, hg1.2.2.2⟩
      refine ⟨by omega, (hgp.trans hg1').mono (by rw [hi', Nat.mul_add, Nat.mul_one]),
        (hGp.trans hG1).mono (by omega), hfp,
        thunksOf_iff his fun t => ?_, by omega⟩
      rw [hi', take_succ_mem hits]
      tauto
    · simp only [spec_ok]
      have hin : ¬ i.val < n.val := by scalar_tac
      have hie : i.val = ts.length := by omega
      rw [hie] at hgp hGp hEp
      rw [List.take_length] at hEp
      exact ⟨hgp, hGp, hfp, hEp⟩
  · exact ⟨hj, hg, hG, hf, hE⟩

/-- **`add_elements`**: the elements of the value `x` (`valEls`: of its list, none of a value that
is no list) added to the set of elements; the families kept; exactly two cells a row of a table and
none for a list (`Grew` of `2 * keyedLen x`, rd-run-12), and four cells and cells held (`HeapGrow`)
an element. -/
theorem add_elements_spec {heap : eval.heap.Heap} (hwf : WfHeap nodes heap) {v : Usize} {x : Value}
    (hx : ValueRep nodes heap v.val x) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E0)
    (hroom : heap.cells.val.length + 2 * keyedLen x + 3 ≤ Usize.max) :
    eval.query.world.add_elements heap v el ⦃ r =>
      Grew nodes heap r.1 (2 * keyedLen x) ∧ HeapGrow nodes (4 * (valEls x).length) heap r.1 ∧
      r.2.families = el.families ∧ ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨ t ∈ valEls x) ⦄ := by
  rw [← elemCost_mul] at hroom ⊢
  unfold eval.query.world.add_elements
  obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap v x hx)
  rw [ho, Std.bind_ok]
  have hE0 : ThunksOf nodes heap el.elems (fun t => E0 t ∨ t ∈ (valEls x).take (0#usize).val) :=
    thunksOf_iff hE fun t => by simp
  cases o with
  | none =>
    have hxn : x.asList? = none := by
      cases h : x.asList? with
      | none => rfl
      | some _ => rw [h] at hlm; exact hlm.elim
    have hv0 : valEls x = [] := by simp [valEls, hxn]
    simp only [core.option.Option.unwrap_or, lift, Std.bind_ok]
    exact add_elements_loop_spec heap hx (fun h => absurd hv0 h) (by rw [hv0]; rfl) hroom heap el
      0#usize (by simp) ((Grew.refl hwf).mono (by simp)) (HeapGrow.refl hwf _) rfl hE0
  | some m =>
    cases h : x.asList? with
    | none => rw [h] at hlm; exact hlm.elim
    | some ts =>
      rw [h] at hlm
      have hv : valEls x = ts := by simp [valEls, h]
      simp only [core.option.Option.unwrap_or, lift, Std.bind_ok]
      rw [hv] at hroom hE0 ⊢
      exact add_elements_loop_spec heap hx (fun _ => h) hlm hroom heap el 0#usize (by simp)
        ((Grew.refl hwf).mono (by simp)) (HeapGrow.refl hwf _) rfl hE0

/-! ## `add_list_elements` -/

/-- `lists_of` of `world.rs` is that of `astep/lists.rs`. -/
theorem world_lists_of_eq (r : eval.query.table.Rep) :
    eval.query.world.lists_of r = eval.query.astep.lists.lists_of r := rfl

theorem listsOf_eq_repLists (A : ARep) : listsOf A = QueryLists.repLists A := by
  cases A <;> rfl

/-- The rows of the tables among a list of values. -/
def keyedSum (vs : List Value) : Nat := (vs.map keyedLen).sum

theorem keyedSum_le (vs : List Value) : keyedSum vs ≤ (elemsOfVals vs).length := by
  rw [keyedSum, elemsOfVals_eq, List.length_flatMap]
  exact List.sum_le_sum fun x _ => keyedLen_le x

theorem keyedSum_take_succ {vs : List Value} {k : Nat} (hk : k < vs.length) :
    keyedSum (vs.take (k + 1)) = keyedSum (vs.take k) + keyedLen vs[k] := by
  rw [keyedSum, keyedSum, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append]
  simp

theorem keyedSum_take_le {vs : List Value} (k : Nat) : keyedSum (vs.take k) ≤ keyedSum vs := by
  have : keyedSum vs = keyedSum (vs.take k) + keyedSum (vs.drop k) := by
    rw [keyedSum, keyedSum, keyedSum, ← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- The loop of `add_list_elements`: the elements of each list added in order. -/
theorem add_list_elements_loop_spec (heap0 : eval.heap.Heap) {ls : alloc.vec.Vec Usize}
    {vs : List Value}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap0 i.val x) ls.val vs)
    {E0 : Thunk → Prop} {fam : eval.query.table.IdSet}
    (hroom : heap0.cells.val.length + 2 * keyedSum vs + 3 ≤ Usize.max)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) (hk : k.val ≤ vs.length)
    (hg : Grew nodes heap0 heap (2 * keyedSum (vs.take k.val)))
    (hG : HeapGrow nodes (4 * (elemsOfVals (vs.take k.val)).length) heap0 heap)
    (hf : el.families = fam)
    (hE : ThunksOf nodes heap el.elems (fun t => E0 t ∨ t ∈ elemsOfVals (vs.take k.val))) :
    eval.query.world.add_list_elements_loop heap el ls k ⦃ r =>
      Grew nodes heap0 r.1 (2 * keyedSum vs) ∧
      HeapGrow nodes (4 * (elemsOfVals vs).length) heap0 r.1 ∧
      r.2.families = fam ∧ ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨ t ∈ elemsOfVals vs) ⦄ := by
  have hlen : ls.val.length = vs.length := hls.length_eq
  unfold eval.query.world.add_list_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.query.world.Elems × Usize) => vs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.length ∧
      Grew nodes heap0 q.1 (2 * keyedSum (vs.take q.2.2.val)) ∧
      HeapGrow nodes (4 * (elemsOfVals (vs.take q.2.2.val)).length) heap0 q.1 ∧
      q.2.1.families = fam ∧
      ThunksOf nodes q.1 q.2.1.elems (fun t => E0 t ∨ t ∈ elemsOfVals (vs.take q.2.2.val)))
  · rintro ⟨hp, e, i⟩ ⟨hi, hgp, hGp, hfp, hEp⟩
    simp only at hi hgp hGp hfp hEp ⊢
    unfold eval.query.world.add_list_elements_loop.body
    dsimp only
    split_ifs with hlt
    · have hiv : i.val < vs.length := by scalar_tac
      have hil : i.val < ls.val.length := by omega
      step as ⟨id, hid⟩
      have hx0 : ValueRep nodes heap0 id.val vs[i.val] := by
        have := (List.forall₂_iff_get.mp hls).2 i.val hil hiv
        simpa [← hid] using this
      have hxp : ValueRep nodes hp id.val vs[i.val] := repMono hgp.1 hx0
      have hsum := elemsOfVals_take_succ hiv
      have hle : (elemsOfVals (vs.take (i.val + 1))).length ≤ (elemsOfVals vs).length := by
        rw [elemsOfVals_eq, elemsOfVals_eq]
        exact (List.take_prefix _ _).flatMap _ |>.length_le
      rw [hsum, List.length_append] at hle
      have hks := keyedSum_take_succ hiv
      have hkle := keyedSum_take_le (vs := vs) (i.val + 1)
      rw [hks] at hkle
      have hroom1 : hp.cells.val.length + 2 * keyedLen vs[i.val] + 3 ≤ Usize.max := by
        have := hgp.2.2.1; omega
      step with add_elements_spec hgp.2.1 hxp hEp hroom1 as ⟨h1, e1, hg1, hG1, hf1, hE1⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, ?_, hf1.trans hfp, thunksOf_iff hE1 fun t => ?_, by omega⟩
      · rw [hi', hks]
        exact (hgp.trans hg1).mono (by omega)
      · rw [hi', hsum, List.length_append]
        exact (hGp.trans hG1).mono (by omega)
      · rw [hi', hsum, List.mem_append]
        tauto
    · simp only [spec_ok]
      have hie : i.val = vs.length := by scalar_tac
      rw [hie, List.take_length] at hgp hGp hEp
      exact ⟨hgp, hGp, hfp, hEp⟩
  · exact ⟨hk, hg, hG, hf, hE⟩

/-- **`add_list_elements`**: the elements of every list of the set of outcomes `A`
(`elemsOfVals (listsOf A)`: none of a set that is not `Plain`) added to the set of elements; the
families kept; two cells a row of a table and none for a list (`Grew` of `2 * keyedSum`,
rd-run-12), and four cells and cells held (`HeapGrow`) an element. -/
theorem add_list_elements_spec {heap : eval.heap.Heap} (hwf : WfHeap nodes heap)
    {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} (hE : ThunksOf nodes heap el.elems E0)
    (hroom : heap.cells.val.length + 2 * keyedSum (listsOf A) + 3 ≤ Usize.max) :
    eval.query.world.add_list_elements heap rep el ⦃ r =>
      Grew nodes heap r.1 (2 * keyedSum (listsOf A)) ∧
      HeapGrow nodes (4 * (elemsOfVals (listsOf A)).length) heap r.1 ∧
      r.2.families = el.families ∧
      ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨ t ∈ elemsOfVals (listsOf A)) ⦄ := by
  unfold eval.query.world.add_list_elements
  rw [world_lists_of_eq]
  step with QueryLists.lists_of_spec (nodes := nodes) hA as ⟨ls, hls⟩
  rw [← listsOf_eq_repLists] at hls
  exact add_list_elements_loop_spec heap hls hroom heap el 0#usize (by simp)
    ((Grew.refl hwf).mono (by simp)) (HeapGrow.refl hwf _) rfl (thunksOf_iff hE fun t => by simp [elemsOfVals])

/-! ## `given_rows` -/

open Classical in
/-- **`given_rows`**: at a `given` of the type `T` (`TyRep ty T`) whose request value is `y`
(`supplied` as `Request::lookup` gives it), when `y` is rows and `T` a list of rows (`rowDef?`), the
elements of the lists of the abstract step `A` (the rep `step`) added; else nothing. This is the
condition of `givenRowsEls` once the `given` is not bound by an argument. -/
theorem given_rows_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} (hwf : WfHeap nodes heap)
    {supplied : Option Usize} {y : Option ReqVal}
    (hsup : (supplied = none ∧ y = none) ∨ ∃ (v : Usize) (x : ReqVal), supplied = some v ∧
      ReqValRep ctx.request.values.val heap v.val x ∧ y = some x)
    {ty : ir.syntax.Ty} {T : Ty} (hty : TyRep ty T)
    {step : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap step A)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} (hE : ThunksOf nodes heap el.elems E0)
    (hroom : (∃ n, y = some (.rows n)) → rowDef? T ≠ none →
      heap.cells.val.length + 2 * keyedSum (listsOf A) + 3 ≤ Usize.max) :
    eval.query.world.given_rows ctx heap supplied ty step el ⦃ r =>
      Grew nodes heap r.1 (if (∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none then
        2 * keyedSum (listsOf A) else 0) ∧
      HeapGrow nodes (4 * (elemsOfVals (listsOf A)).length) heap r.1 ∧
      r.2.families = el.families ∧
      ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨
        ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) ⦄ := by
  have hkeep : ThunksOf nodes heap el.elems (fun t => E0 t ∨
      ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) →
      (ok (heap, el) : Result (eval.heap.Heap × eval.query.world.Elems)) ⦃ r =>
      Grew nodes heap r.1 (if (∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none then
        2 * keyedSum (listsOf A) else 0) ∧
      HeapGrow nodes (4 * (elemsOfVals (listsOf A)).length) heap r.1 ∧
      r.2.families = el.families ∧
      ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨
        ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) ⦄ :=
    fun h => by
      rw [spec_ok]
      exact ⟨(Grew.refl hwf).mono (Nat.zero_le _), HeapGrow.refl hwf _, rfl, h⟩
  have hrd : (rowDef? T ≠ none) ↔ ∃ f, T = .list (.inst {f}) ∨ T = .list (.row f) := by
    unfold rowDef?
    split <;> simp_all
  -- the type: a list of rows or not
  have htail : (∃ n, y = some (.rows n)) →
      (do
        let o ← eval.context.Ctx.row_definition ty
        let b := core.option.Option.is_some o
        if b then eval.query.world.add_list_elements heap step el else ok (heap, el)) ⦃ r =>
      Grew nodes heap r.1 (if (∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none then
        2 * keyedSum (listsOf A) else 0) ∧
      HeapGrow nodes (4 * (elemsOfVals (listsOf A)).length) heap r.1 ∧
      r.2.families = el.families ∧
      ThunksOf nodes r.1 r.2.elems (fun t => E0 t ∨
        ((∃ n, y = some (.rows n)) ∧ rowDef? T ≠ none ∧ t ∈ elemsOfVals (listsOf A))) ⦄ := by
    intro hy
    step with Encode.row_definition_agree ty T hty as ⟨o, hon, hos⟩
    cases o with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine hkeep (thunksOf_iff hE fun t => ?_)
      have : ¬ rowDef? T ≠ none := fun h => by
        obtain ⟨f, hf⟩ := hrd.mp h
        exact hon rfl f hf
      tauto
    | some f =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hT : rowDef? T ≠ none := hrd.mpr ⟨f.val, hos f rfl⟩
      refine spec_mono (add_list_elements_spec hwf hA hE (hroom hy hT)) fun r hr => ?_
      refine ⟨by rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hT⟩)]; exact hr.1, hr.2.1, hr.2.2.1, thunksOf_iff hr.2.2.2 fun t => ?_⟩
      tauto
  unfold eval.query.world.given_rows
  rcases hsup with ⟨rfl, rfl⟩ | ⟨v, x, rfl, hx, rfl⟩
  · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact hkeep (thunksOf_iff hE fun t => by simp)
  · obtain ⟨cv, hcv, hrows⟩ := reqVal_rows hx
    dsimp only
    rw [Lists.vec_index_ok _ _ _ hcv, bind_ok]
    cases cv
    case Rows n =>
      obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
      simp only [bind_ok, ↓reduceIte]
      exact htail ⟨n', rfl⟩
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine hkeep (thunksOf_iff hE fun t => ?_)
      have : ¬ ∃ n, some x = some (ReqVal.rows n) := by
        rintro ⟨n, e⟩
        obtain ⟨_, e'⟩ := hrows.mpr ⟨n, Option.some.inj e⟩
        cases e'
      simp only [this, false_and, or_false]

/-! ## The rooms from the state of the heap -/

/-- A value of a heap whose cells are small (`CellsSmall`) has at most `2 ^ 30` elements. -/
theorem valEls_length_le {heap : eval.heap.Heap} (hs : CellsSmall heap) {i : Nat} {x : Value}
    (hx : ValueRep nodes heap i x) : (valEls x).length ≤ 2 ^ 30 := by
  cases hx
  case list s ts hsp ht h =>
    have hc := hs _ (List.mem_of_getElem? h)
    have hl := ht.length_eq
    rw [HeapSpec.spanIds_length hsp] at hl
    simp only [CellSmall] at hc
    simp only [valEls, Value.asList?, Option.getD_some]
    omega
  case keyed s v rl hsp hv hr h =>
    have hc := hs _ (List.mem_of_getElem? h)
    have hl := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hsp] at hl
    simp only [CellSmall] at hc
    simp only [valEls, Value.asList?, Option.getD_some, List.length_map]
    omega
  all_goals simp [valEls, Value.asList?]

/-- A heap that fits in bytes (`HeapBytes`) has at most `2 ^ 56` cells. -/
theorem cells_le_of_bytes {heap : eval.heap.Heap} (hb : HeapBytes heap) :
    heap.cells.val.length ≤ 2 ^ 56 := by
  have h := hb.1
  simp only [VecFits, cellBytes, isizeMax] at h
  omega

/-- **The room of `add_elements` from the state of the heap**: small cells and a heap that fits in
bytes, on a 64-bit target. -/
theorem add_elements_room {heap : eval.heap.Heap} (hs : CellsSmall heap) (hb : HeapBytes heap)
    (h64 : Usize.max = 2 ^ 64 - 1) {i : Nat} {x : Value} (hx : ValueRep nodes heap i x) :
    heap.cells.val.length + 2 * (valEls x).length + 3 ≤ Usize.max := by
  have := valEls_length_le hs hx
  have := cells_le_of_bytes hb
  omega

/-- The elements of the lists of a rep of a heap with small cells: at most `2 ^ 30` a list. -/
theorem elemsOfVals_length_le {heap : eval.heap.Heap} (hs : CellsSmall heap) {vs : List Value}
    {ls : List Nat} (hls : List.Forall₂ (fun i x => ValueRep nodes heap i x) ls vs) :
    (elemsOfVals vs).length ≤ 2 ^ 30 * vs.length := by
  induction hls with
  | nil => simp [elemsOfVals]
  | cons hx _ ih =>
    rw [elemsOfVals_eq] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := valEls_length_le hs hx
    rw [Nat.mul_succ]
    omega

/-- **The room of `add_list_elements` (and `given_rows`) from the state of the heap**, for a set
with at most `2 ^ 32` lists. -/
theorem add_list_elements_room {heap : eval.heap.Heap} (hs : CellsSmall heap) (hb : HeapBytes heap)
    (h64 : Usize.max = 2 ^ 64 - 1) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) (hL : (listsOf A).length ≤ 2 ^ 32) :
    heap.cells.val.length + 2 * (elemsOfVals (listsOf A)).length + 3 ≤ Usize.max := by
  have hls : ∃ ls : List Nat, List.Forall₂ (fun i x => ValueRep nodes heap i x) ls (listsOf A) := by
    rcases rep with p | v | ⟨f, p⟩ <;> rcases A with q | r | ⟨g, q⟩ <;>
      first
      | exact hA.elim
      | (obtain ⟨-, ⟨ls, -, hl⟩, -⟩ := hA
         exact ⟨ls, hl⟩)
      | exact ⟨[], List.Forall₂.nil⟩
  obtain ⟨ls, hl⟩ := hls
  have h1 := elemsOfVals_length_le hs hl
  have h2 := cells_le_of_bytes hb
  have h3 : 2 ^ 30 * (listsOf A).length ≤ 2 ^ 62 := by
    calc 2 ^ 30 * (listsOf A).length ≤ 2 ^ 30 * 2 ^ 32 := Nat.mul_le_mul_left _ hL
      _ = 2 ^ 62 := by norm_num
  omega

end Lemma.Link.QueryWorld
