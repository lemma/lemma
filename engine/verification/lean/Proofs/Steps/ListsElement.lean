module
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.ListsFrame

/-! The lazy access to the elements of a list or a table (`engine/src/core/eval/cells.rs`):
`list_len`, `element` and `as_list_prefix`. A rule takes the thunk of the element `k` of its operand
when it reads it; for a list it is the thunk of the list, for a table the ready thunk of the instance
of the row, which costs at most two cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem rowsRep_length {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Nat}
    (rows : List eval.heap.Row) :
    ∀ rl, RowsRep nodes heap vs rows rl → rows.length = rl.length := by
  induction rows with
  | nil => intro rl h; cases h; rfl
  | cons r xs ih =>
    intro rl h
    cases h with
    | cons _ _ _ hr => simp [ih _ hr]

theorem take_min_length {α : Type} (l : List α) (n : Nat) : l.take (min n l.length) = l.take n := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem rowsRep_get {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Nat}
    (rows : List eval.heap.Row) :
    ∀ rl, RowsRep nodes heap vs rows rl → ∀ (k : Nat) (r : eval.heap.Row), rows[k]? = some r →
      ∃ I ks, rl[k]? = some (I, ks) ∧ InstanceRep nodes heap r.instance.val I := by
  induction rows with
  | nil => intro rl h k r hk; simp at hk
  | cons r0 xs ih =>
    intro rl h k r hk
    cases h with
    | @cons _ _ _ I ks _ hi _ _ hr =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨I, ks, by simp, hi⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨I', ks', h1, h2⟩ := ih _ hr k r hk
        exact ⟨I', ks', by simpa using h1, h2⟩

/-- The number of elements of a list or a table. -/
theorem list_len_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value : Usize)
    (x : Value) (hx : ValueRep nodes heap value.val x) :
    eval.cells.list_len heap value ⦃ r =>
      match r, x.asList? with
      | none, none => True
      | some n, some ts => n.val = ts.length
      | _, _ => False ⦄ := by
  cases hx
  case bool h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case num hq hv h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case amt hv hq hm h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case text hp h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case range hx hy h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case inst hj h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp [Value.asList?]
  case list s ts' hs ht h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, Value.asList?, spec_ok]
    have := ht.length_eq
    rw [HeapSpec.spanIds_length hs] at this
    exact this
  case keyed s v rl hs hv hr h =>
    unfold eval.cells.list_len; rw [given_index_cell heap value _ h]
    simp only [Std.bind_ok, Value.asList?, spec_ok]
    have := rowsRep_length _ rl hr
    rw [HeapSpec.spanOf_length hs] at this
    simp [List.length_map, this]

theorem element_eq (heap : eval.heap.Heap) (value k : Usize) :
    eval.cells.element heap value k = (do
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) heap.cells value
      match c with
      | .List span =>
        massert (k < span.len)
        let slice ← heap.ids_of span
        let id ← Slice.index_usize slice k
        ok (id,heap)
      | .Keyed span _ =>
        massert (k < span.len)
        let slice ← heap.rows_of span
        let row ← Slice.index_usize slice k
        let (v,dst) ← eval.cells.value_inst heap row.instance
        eval.cells.thunk_ready dst v
      | _ => fail Error.panic) := by
  simp only [eval.cells.element,eval.cells.try_element,Std.bind_assoc]
  congr 1
  funext cell
  cases cell <;> try exact bind_fail ..
  · simp only [Std.bind_assoc,uncurry,bind_ok]
  · simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsRowBuffer.table_element,
      Std.bind_assoc,uncurry,bind_ok]
    congr 1
    funext checked
    congr 1
    funext slice
    congr 1
    funext row
    congr 1
    funext pair
    obtain ⟨v,dst⟩ := pair
    dsimp only
    exact Std.bind_pure (eval.cells.thunk_ready dst v)

/-- The thunk of the element `k` of a list or a table: the thunk of the list, or the ready thunk of
the instance of the row (at most two new cells). -/
theorem element_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (value k : Usize)
    (x : Value) (ts : List Ir.Thunk) (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 < Usize.max)
    (hx : ValueRep nodes heap value.val x) (hts : x.asList? = some ts)
    (hk : k.val < ts.length) :
    eval.cells.element heap value k ⦃ r =>
      Grew nodes heap r.2 2 ∧ ThunkRep nodes r.2 r.1.val ts[k.val] ⦄ := by
  have hg0 : Grew nodes heap heap 2 := (Grew.refl hwf).mono (by omega)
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
    rw [element_eq]; rw [given_index_cell heap value _ h]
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
    refine ⟨hg0, ?_⟩
    have := (List.forall₂_iff_get.mp ht).2 k.val
      (by simpa [spanIds, hsl] using hlt) (by omega)
    have e : (spanIds heap s)[k.val]'(by simpa [spanIds, hsl] using hlt) = i.val := by
      simp [spanIds, ← hsl, hi]
    simpa [e] using this
  case keyed s v rl hs hv hr h =>
    simp only [Value.asList?, Option.some.injEq] at hts
    subst hts
    rw [element_eq]; rw [given_index_cell heap value _ h]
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
    obtain ⟨I, ks, hrl, hI⟩ := rowsRep_get _ rl hr k.val row
      (by rw [← hrows, List.getElem?_eq_getElem hlt, hrow])
    have hl1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    step with value_inst_spec heap row.instance I hwf hl1 hI as ⟨v, h1, hg1, hv⟩
    have hl2 : h1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
    step with thunk_ready_spec h1 v (.inst I) hg1.2.1 hl2 hv as ⟨r3, hg2, ht3⟩
    refine ⟨?_, ?_⟩
    · have := hg1.trans hg2
      exact this
    · have hget : (rl.map fun r => Thunk.ready (Value.inst r.1))[k.val] = Thunk.ready (Value.inst I) := by
        have := List.getElem?_eq_getElem hk'
        rw [hrl] at this
        simp only [List.getElem_map]
        have h2 := Option.some.inj this
        rw [← h2]
      rw [hget]
      exact ht3

/-- The body of the loops that push the items of a `Vec` one by one. -/
def pushBody {α : Type} (rt c : alloc.vec.Vec α) (j : Usize) :
    Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)) := do
  let i := alloc.vec.Vec.len rt
  if j < i then
    let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) rt j
    let c1 ← alloc.vec.Vec.push c p
    let j1 ← j + 1#usize
    ok (ControlFlow.cont (c1, j1))
  else ok (ControlFlow.done c)

theorem pushBody_loop_spec {α : Type} (rt : alloc.vec.Vec α) (pre : List α) (c : alloc.vec.Vec α)
    (j : Usize) (hj : j.val ≤ rt.val.length) (hcap : pre.length + rt.val.length ≤ Usize.max)
    (h : c.val = pre ++ rt.val.take j.val) :
    loop (fun (q : alloc.vec.Vec α × Usize) => pushBody rt q.1 q.2) (c, j) ⦃ r =>
      r.val = pre ++ rt.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec α × Usize) => rt.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rt.val.length ∧ q.1.val = pre ++ rt.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold pushBody
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hlt' : j.val < rt.val.length := by simpa using hlt
      rw [Lemma.Machine.scan_vec_index_ok rt j _ (List.getElem?_eq_getElem hlt')]
      simp only [Std.bind_ok]
      have hl : c.val.length < Usize.max := by
        rw [hc]; simp only [List.length_append, List.length_take]; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · simp only [spec_ok]
      have : j.val = rt.val.length := by
        have : ¬ j.val < rt.val.length := by simpa using hlt
        omega
      rw [hc, this]; simp
  · exact ⟨hj, h⟩


abbrev directRows := plan.occurrences.Direct.Insts.Lemma_irEvalCellsRowBuffer

theorem direct_element {heap out : eval.heap.Heap} {a i id : Usize}
    (call : eval.cells.element heap a i = ok (id,out)) :
    eval.cells.try_element directRows heap a i () = ok (.Ok id,out,()) := by
  unfold eval.cells.element at call
  obtain ⟨⟨result,dst,state⟩,run,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases result with
  | Err => simp [uncurry] at eq
  | Ok => cases ok_injective eq; exact run

end Lemma.Link.Lists
