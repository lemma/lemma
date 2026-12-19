module

public import Proofs.Query.RustLists2LookAbs
public import Proofs.Heap.Lookups

/-! The loops of `lookup` of `astep/lists.rs` over the
rows of the tables of a concrete table rep (`lookup_loop3_loop0` and `lookup_loop3`; the copies
`lookup_loop5_loop0` and `lookup_loop5` are the same functions).

A row is kept when `lookup_row` holds of it (`lookupRow` over the reps of the distinct key places);
the rep is joined with its instance (`LRows`). The heap does not change: the value cell of the
instance of a row is in it (`keyed_rows_inst`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

variable {nodes : List ir.program.Node}

/-- The instances of the rows of `rl` that `lookupRow` keeps. -/
def LRows (aps : List ARep) (keys : List Nat) (rl : List (Instance × List Value))
    (o : Outcome) : Prop :=
  ∃ i key, (i, key) ∈ rl ∧ lookupRow aps keys key = true ∧ o = .val (.inst i)

theorem lRows_nil (aps : List ARep) (keys : List Nat) (o : Outcome) : ¬ LRows aps keys [] o := by
  rintro ⟨i, key, h, -⟩
  cases h

theorem lRows_snoc (aps : List ARep) (keys : List Nat) (rl : List (Instance × List Value))
    (I : Instance) (ks : List Value) (o : Outcome) :
    LRows aps keys (rl ++ [(I, ks)]) o ↔ LRows aps keys rl o ∨
      (lookupRow aps keys ks = true ∧ o = .val (.inst I)) := by
  constructor
  · rintro ⟨i, key, h, hr, ho⟩
    rcases List.mem_append.mp h with h | h
    · exact Or.inl ⟨i, key, h, hr, ho⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨hr, ho⟩
  · rintro (⟨i, key, h, hr, ho⟩ | ⟨hr, ho⟩)
    · exact ⟨i, key, List.mem_append_left _ h, hr, ho⟩
    · exact ⟨I, ks, List.mem_append_right _ (List.mem_singleton_self _), hr, ho⟩

/-- The row `r` of a table. -/
theorem rowsRep_get {heap : eval.heap.Heap} {vs : List Nat} :
    ∀ {rows : List eval.heap.Row} {rl : List (Instance × List Value)},
    RowsRep nodes heap vs rows rl → ∀ {r : Nat} {row : eval.heap.Row}, rows[r]? = some row →
    ∃ I ks, rl[r]? = some (I, ks) ∧ InstanceRep nodes heap row.instance.val I ∧
      row.key_start.val + row.key_len.val ≤ vs.length ∧
      List.Forall₂ (ValueRep nodes heap) ((vs.drop row.key_start.val).take row.key_len.val) ks := by
  intro rows
  induction rows with
  | nil => intro rl _ r row h; simp at h
  | cons x xs ih =>
    intro rl h r row hr
    cases h with
    | cons hi hs hk hrest =>
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact ⟨_, _, rfl, hi, hs, hk⟩
      | succ r =>
        simp only [List.getElem?_cons_succ] at hr
        obtain ⟨I, ks, h1, h2⟩ := ih hrest hr
        exact ⟨I, ks, by simpa using h1, h2⟩

theorem rowsRep_length {heap : eval.heap.Heap} {vs : List Nat} :
    ∀ {rows : List eval.heap.Row} {rl : List (Instance × List Value)},
    RowsRep nodes heap vs rows rl → rows.length = rl.length := by
  intro rows
  induction rows with
  | nil => intro rl h; cases h; rfl
  | cons x xs ih =>
    intro rl h
    cases h with
    | cons _ _ _ hrest => simp [ih hrest]

/-- **The instance of every row of a table has its value cell**: the values of a
table laid out by its rows (`KeyedLayout`) hold, for each row, a cell `Inst` of its instance. -/
theorem keyedLayout_inst {heap : eval.heap.Heap} :
    ∀ {rs : List eval.heap.Row} {o : Nat} {vs : List Nat}, KeyedLayout heap o rs vs →
      ∀ row ∈ rs, ∃ j : Nat, heap.cells.val[j]? = some (eval.heap.Cell.Inst row.instance) := by
  intro rs
  induction rs with
  | nil => intro o vs _ row h; cases h
  | cons r rs ih =>
    intro o vs h row hrow
    cases vs with
    | nil => simp only [KeyedLayout] at h
    | cons v vs =>
      simp only [KeyedLayout] at h
      obtain ⟨h1, -, -, h4⟩ := h
      rcases List.mem_cons.mp hrow with rfl | hrow
      · exact ⟨v, h1⟩
      · exact ih h4 row hrow

/-- **The rows of a table of a well formed heap have their value cells** (`CellValid` of the table,
`KeyedLayout`). -/
theorem keyed_rows_inst {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {t : Nat}
    {rows values : eval.heap.Span} (hc : heap.cells.val[t]? = some (.Keyed rows values)) :
    ∀ row ∈ spanOf heap.rows.val rows, ∃ j : Nat, heap.cells.val[j]? = some (eval.heap.Cell.Inst row.instance) :=
  keyedLayout_inst (hw.2.2.2.2.2.2.2.2.2.2.1 t _ hc)

/-- **`value_inst` of an instance whose value cell the heap has adds no cell**
(`Heap::intern` finds the cell, `intern_found`). -/
theorem value_inst_found_spec (heap : eval.heap.Heap) (i : Usize) (I : Instance)
    (hwf : WfHeap nodes heap) {j : Nat} (hj : heap.cells.val[j]? = some (eval.heap.Cell.Inst i))
    (hi : InstanceRep nodes heap i.val I) :
    eval.cells.value_inst heap i ⦃ r => r.2 = heap ∧ ValueRep nodes heap r.1.val (.inst I) ⦄ := by
  unfold eval.cells.value_inst
  have hv : eval.heap.view heap (.Inst i) = ok (.Inst i) :=
    (view_eq_ok_iff _ _ _).mpr (by simp [CellDraft])
  apply spec_mono (Lists.intern_found heap (.Inst i) hwf ⟨j, _, hj, hv⟩)
  rintro r ⟨h1, c, hc, hv'⟩
  exact ⟨h1, (valueRep_iff_view hc hv').mpr hi⟩

open Classical in
/-- **The rows of one table** (`lookup_loop3_loop0`): the rep is joined with the instance of every
row that `lookup_row` keeps, and the heap does not change. -/
theorem lookup_rows_loop_spec (heap : eval.heap.Heap) (keys : alloc.vec.Vec Usize)
    (key_reps : alloc.vec.Vec eval.query.table.Rep) {aps : List ARep}
    (hkr : List.Forall₂ (RepRep nodes heap) key_reps.val aps)
    (rows values : eval.heap.Span) {rl : List (Instance × List Value)}
    (hsr : SpanIn heap.rows.val rows) (hsv : SpanIn heap.ids.val values)
    (hR : RowsRep nodes heap (spanIds heap values) (spanOf heap.rows.val rows) rl)
    (hw : WfHeap nodes heap)
    (rep0 : eval.query.table.Rep) {A0 : ARep} (hA0r : RepRep nodes heap rep0 A0)
    {T : Outcome → Prop} (hA0 : Exact (Clo T) A0)
    (hInst : ∀ row ∈ spanOf heap.rows.val rows,
      ∃ j : Nat, heap.cells.val[j]? = some (eval.heap.Cell.Inst row.instance))
    (hroomA : A0.size + rl.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_loop3_loop0 heap keys key_reps rep0 rows values 0#usize ⦃ r =>
      r.1 = heap ∧ ∃ C, RepRep nodes heap r.2 C ∧
        Exact (Clo (Union T (LRows aps (keys.val.map (·.val)) rl))) C ∧
        C.size ≤ A0.size + rl.length ⦄ := by
  set K := keys.val.map (·.val) with hK
  obtain ⟨sR, hsR, hsRv⟩ := spec_imp_exists (rows_of_spec heap rows hsr)
  obtain ⟨sV, hsV, hsVv⟩ := spec_imp_exists (ids_of_spec heap values hsv)
  have hlen : rows.len.val = rl.length := by
    rw [← spanOf_length hsr, rowsRep_length hR]
  have hVl : (spanIds heap values).length = sV.val.length := by
    simp [spanIds, hsVv]
  unfold eval.query.astep.lists.lookup_loop3_loop0
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.table.Rep × Usize => rl.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ rl.length ∧ x.1 = heap ∧ ∃ C, RepRep nodes heap x.2.1 C ∧
        Exact (Clo (Union T (LRows aps K (rl.take x.2.2.val)))) C ∧
        C.size ≤ A0.size + x.2.2.val)
  · rintro ⟨heap1, rep, r⟩ ⟨hr, hh, C, hC, hCx, hCs⟩
    dsimp only at hr hh hC hCx hCs ⊢
    subst hh
    unfold eval.query.astep.lists.lookup_loop3_loop0.body
    by_cases hlt : r < rows.len
    · have hlt' : r.val < rl.length := by rw [← hlen]; scalar_tac
      rw [hsR, hsV]
      have hrl : (spanOf heap1.rows.val rows).length = rl.length := rowsRep_length hR
      obtain ⟨row, hrow⟩ : ∃ row, sR.val[r.val]? = some row :=
        ⟨sR.val[r.val]'(by rw [hsRv, hrl]; exact hlt'), List.getElem?_eq_getElem _⟩
      obtain ⟨I, ks, hrlI, hI, hks, hkv⟩ := rowsRep_get hR (by rw [← hsRv]; exact hrow)
      have hksV : row.key_start.val + row.key_len.val ≤ sV.val.length := by omega
      have hmaxV : sV.val.length ≤ Usize.max := by scalar_tac
      simp only [hlt, ↓reduceIte, bind_ok, slice_index_ok sR r row hrow]
      step as ⟨i1, hi1⟩
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
      have hcond : row.key_start ≤ i1 ∧ i1 ≤ Slice.length sV := by
        constructor
        · scalar_tac
        · have : i1.val ≤ sV.val.length := by omega
          scalar_tac
      rw [ite_eq_left hcond, bind_ok]
      set s2 : Slice Usize := Slice.from (sV.val.slice row.key_start.val i1.val) (by scalar_tac)
        with hs2
      have hs2v : s2.val = (sV.val.drop row.key_start.val).take row.key_len.val := by
        simp only [hs2, Slice.from_val, List.slice]
        congr 1
        omega
      obtain ⟨parts, hp, hpv⟩ := spec_imp_exists (to_vec_usize_spec s2)
      rw [hp, bind_ok]
      have hpr : PartsRepL nodes heap1 parts.val ks := by
        rw [hpv, hs2v]
        have e : ((spanIds heap1 values).drop row.key_start.val).take row.key_len.val =
            ((sV.val.drop row.key_start.val).take row.key_len.val).map (·.val) := by
          simp [spanIds, hsVv, List.map_drop, List.map_take]
        rw [e] at hkv
        exact List.forall₂_map_left_iff.mp hkv
      have hkr' : List.Forall₂ (RepRep nodes heap1) (alloc.vec.Vec.deref key_reps).val aps := by
        simpa [alloc.vec.Vec.deref] using hkr
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists (lookup_row_spec (alloc.vec.Vec.deref key_reps) hkr'
        (alloc.vec.Vec.deref keys) (alloc.vec.Vec.deref parts) (by simpa using hpr))
      rw [hb, bind_ok]
      have hKd : (alloc.vec.Vec.deref keys).val.map (·.val) = K := by simp [hK]
      rw [hKd] at hbv
      have htk : rl.take (r.val + 1) = rl.take r.val ++ [(I, ks)] := by
        rw [List.take_add_one, hrlI]; rfl
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ⟨C, hC, ?_, by omega⟩, by omega⟩
        refine exact_congr (clo_congr fun o => ?_) hCx
        rw [hr1, htk, RecordJoin.Union, RecordJoin.Union, lRows_snoc]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | ⟨h1, -⟩)
          · exact Or.inl h
          · exact Or.inr h
          · rw [← hbv] at h1; cases h1
      | true =>
        simp only [↓reduceIte]
        obtain ⟨jI, hjI⟩ := hInst row (by rw [← hsRv]; exact List.mem_of_getElem? hrow)
        obtain ⟨⟨i2, heap2⟩, hvi, hh2, hi2⟩ := spec_imp_exists
          (value_inst_found_spec heap1 row.instance I hw hjI hI)
        simp only at hh2
        subst hh2
        simp only [hvi, bind_ok, Std.uncurry_apply_pair]
        obtain ⟨rep2, hadd, C2, hC2r, hC2s⟩ := spec_imp_exists (rep_add_spec hw
          (fun x y => @decide (x = y) (Classical.propDecidable _)) (fun i j x y hx' hy' => by
            simp only [decide_eq_true_eq]
            constructor
            · rintro rfl
              exact usize_ext (valueRep_inj hw _ _ _ hx' hy')
            · rintro rfl
              exact valueRep_fun' _ _ _ hx' hy') hC (OutcomeRep.val hi2) (by omega))
        rw [hadd, bind_ok, bind_ok]
        step as ⟨r1, hr1⟩
        have hjoin := join_rule hCx (exact_clo (aRep_ofOutcome_exact (.val (.inst I))))
        rw [← eqv_classical] at hjoin
        have hex := exact_same (aRep_same_symm hC2s) hjoin
        have hsz := same_join_size hw hC2r _ hC2s
        have h1 := ofOutcome_size (.val (.inst I))
        refine ⟨by omega, ⟨C2, hC2r, ?_, by rw [hr1]; omega⟩, by omega⟩
        refine exact_congr (clo_congr fun o => ?_) hex
        rw [hr1, htk, RecordJoin.Union, RecordJoin.Union, RecordJoin.Union, lRows_snoc]
        constructor
        · rintro ((h | h) | rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨hbv.symm, rfl⟩)
        · rintro (h | h | ⟨-, rfl⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hreq : r.val = rl.length := by
        have : rl.length ≤ r.val := by rw [← hlen]; scalar_tac
        omega
      rw [hreq, List.take_length] at hCx
      rw [hreq] at hCs
      exact ⟨trivial, C, hC, hCx, hCs⟩
  · refine ⟨by simp, rfl, A0, hA0r, ?_, by simp⟩
    exact union_none hA0 (fun o h => lRows_nil _ _ _ (by simpa using h))

/-- The instances that `LRows` keeps from any of the tables `tabs`. -/
def LTabs (aps : List ARep) (keys : List Nat) (tabs : List (List (Instance × List Value)))
    (o : Outcome) : Prop :=
  ∃ rl ∈ tabs, LRows aps keys rl o

/-- The number of rows of the tables `tabs`. -/
def tabRows (tabs : List (List (Instance × List Value))) : Nat := (tabs.map List.length).sum

open Classical in
/-- **The tables** (`lookup_loop3`): the rep is joined with the instances that `LRows` keeps from
every table of the list `tables`, then gathered. A heap with no room stops. -/
theorem lookup_tables_loop_spec (heap : eval.heap.Heap) (keys : alloc.vec.Vec Usize)
    (key_reps : alloc.vec.Vec eval.query.table.Rep) {aps : List ARep}
    (hkr : List.Forall₂ (RepRep nodes heap) key_reps.val aps)
    (tables : alloc.vec.Vec Usize) {tabs : List (List (Instance × List Value))}
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes heap t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {rs : List Place}
    (hg : GatheredRep nodes heap g ARep.empty rs false)
    (rep0 : eval.query.table.Rep) {A0 : ARep} (hA0r : RepRep nodes heap rep0 A0)
    {T : Outcome → Prop} (hA0 : Exact (Clo T) A0)
    (hroomA : A0.size + tabRows tabs + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_loop3 heap keys key_reps g rep0 tables 0#usize ⦃ r =>
      r.2 = heap ∧ (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
      ∀ res, r.1 = .Ok res → ∃ C, RepRep nodes heap res.rep C ∧
        List.Forall₂ (PlaceRep nodes heap) res.reads.val rs ∧
        Exact (Clo (Union T (LTabs aps (keys.val.map (·.val)) tabs))) C ⦄ := by
  have hlen : tables.val.length = tabs.length := htabs.length_eq
  have hsum : ∀ k, tabRows (tabs.take k) ≤ tabRows tabs := by
    intro k
    have := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop k tabs)
    simp only [List.map_append, List.sum_append] at this
    unfold tabRows
    omega
  unfold eval.query.astep.lists.lookup_loop3
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.table.Rep × Usize => tabs.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ tabs.length ∧ x.1 = heap ∧
      ∃ C, RepRep nodes heap x.2.1 C ∧
        Exact (Clo (Union T (LTabs aps (keys.val.map (·.val)) (tabs.take x.2.2.val)))) C ∧
        C.size ≤ A0.size + tabRows (tabs.take x.2.2.val))
  · rintro ⟨heap1, rep, k⟩ ⟨hk, hh, C, hC, hCx, hCs⟩
    dsimp only at hk hh hC hCx hCs ⊢
    subst hh
    unfold eval.query.astep.lists.lookup_loop3.body
    by_cases hlt : k < alloc.vec.Vec.len tables
    · have hlt' : k.val < tabs.length := by rw [← hlen]; scalar_tac
      simp only [hlt, ↓reduceIte]
      refine spec_bind (Lemma.Link.WorldEnsure.table_room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err e =>
        subst hr1
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        exact ⟨trivial, fun e he => by cases he; rfl, fun res he => by cases he⟩
      | Ok u =>
        simp only [QueryWorld.branch_ok', bind_ok]
        obtain ⟨t, hto⟩ : ∃ t, tables.val[k.val]? = some t :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨rl, hrl⟩ : ∃ rl, tabs[k.val]? = some rl := ⟨_, List.getElem?_eq_getElem hlt'⟩
        have hv : ValueRep nodes heap1 t.val (.keyed rl) := by
          obtain ⟨rl', hrl', h⟩ := Lists.forall₂_getElem?_left htabs hto
          rw [hrl] at hrl'
          cases hrl'
          exact h
        cases hv with
        | keyed hc hs hsv hR =>
          simp only [bind_ok, Lists.vec_index_ok tables k t hto, Lists.vec_index_ok heap1.cells t _ hc]
          have htk : tabs.take (k.val + 1) = tabs.take k.val ++ [rl] := by
            rw [List.take_add_one, hrl]; rfl
          have hrk : tabRows (tabs.take (k.val + 1)) = tabRows (tabs.take k.val) + rl.length := by
            rw [htk]; simp [tabRows]
          have hrk2 := hsum (k.val + 1)
          refine spec_bind (lookup_rows_loop_spec heap1 keys key_reps hkr _ _ hs hsv hR hw rep hC
            hCx (keyed_rows_inst hw hc) (by omega)) ?_
          rintro ⟨heap2, rep1⟩ ⟨hh2, C1, hC1, hC1x, hC1s⟩
          dsimp only at hh2 hC1 hC1x hC1s ⊢
          subst hh2
          simp only [Std.uncurry_apply_pair]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ⟨C1, hC1, ?_, ?_⟩, by omega⟩
          · rw [hk1, htk]
            refine exact_congr (clo_congr fun o => ?_) hC1x
            simp only [RecordJoin.Union, LTabs, List.mem_append, List.mem_singleton]
            constructor
            · rintro ((h | ⟨r, hr, h⟩) | h)
              · exact Or.inl h
              · exact Or.inr ⟨r, Or.inl hr, h⟩
              · exact Or.inr ⟨rl, Or.inr rfl, h⟩
            · rintro (h | ⟨r, (hr | rfl), h⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨r, hr, h⟩)
              · exact Or.inr h
          · rw [hk1, hrk]; omega
    · simp only [hlt, ↓reduceIte]
      have hreq : k.val = tabs.length := by
        have : tabs.length ≤ k.val := by rw [← hlen]; scalar_tac
        omega
      rw [hreq, List.take_length] at hCx hCs
      refine spec_bind (gathered_join_rep_spec hw hg hC (by rw [aRep_empty_size0]; omega)
        exact_empty hCx) ?_
      rintro g3 ⟨C', hg3, hC'x, -⟩
      refine spec_bind (gathered_into_result_spec g3) ?_
      rintro res ⟨hr1, hr2⟩
      rw [spec_ok]
      refine ⟨rfl, fun q hq => (by cases hq), fun res' hres' => ?_⟩
      simp only [core.result.Result.Ok.injEq] at hres'
      subst hres'
      exact ⟨C', by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1,
        exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hC'x⟩
  · refine ⟨by simp, rfl, A0, hA0r, ?_, by simp [tabRows]⟩
    have e : RecordJoin.Union T (LTabs aps (keys.val.map (·.val)) (tabs.take (0#usize).val))
        = T := funext fun o => propext (by simp [RecordJoin.Union, LTabs])
    rw [e]
    exact hA0

end Lemma.Link.QueryLists
