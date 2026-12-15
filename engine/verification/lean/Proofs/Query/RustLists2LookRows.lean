module

public import Proofs.Query.RustLists2LookAbs
public import Proofs.Query.RustLists1Join
public import Proofs.Query.RustSearchWit
public import Proofs.Heap.Lookups
public import Proofs.Machine.History

/-! Part C8 of goal 5 (proof plan 2.5), run 2: the loops of `lookup` of `astep/lists.rs` over the
rows of the tables of a concrete table rep (`lookup_loop3_loop0` and `lookup_loop3`; the copies
`lookup_loop5_loop0` and `lookup_loop5` are the same functions).

A row is kept when `lookup_row` holds of it (`lookupRow` over the reps of the distinct key places)
and its instance is within the depth limit; the rep is joined with that instance (`LRows`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.QueryWorld (repRep_mono)

variable {nodes : List ir.program.Node}

/-- The instances of the rows of `rl` that `lookupRow` keeps, within the depth limit. -/
def LRows (aps : List ARep) (keys : List Nat) (rl : List (Instance × List Value)) (lim : Nat)
    (o : Outcome) : Prop :=
  ∃ i key, (i, key) ∈ rl ∧ lookupRow aps keys key = true ∧ o = .val (.inst i) ∧ o.DepthLE lim

theorem lRows_nil (aps : List ARep) (keys : List Nat) (lim : Nat) (o : Outcome) :
    ¬ LRows aps keys [] lim o := by
  rintro ⟨i, key, h, -⟩
  cases h

theorem lRows_snoc (aps : List ARep) (keys : List Nat) (rl : List (Instance × List Value))
    (I : Instance) (ks : List Value) (lim : Nat) (o : Outcome) :
    LRows aps keys (rl ++ [(I, ks)]) lim o ↔ LRows aps keys rl lim o ∨
      (lookupRow aps keys ks = true ∧ o = .val (.inst I) ∧ o.DepthLE lim) := by
  constructor
  · rintro ⟨i, key, h, hr, ho, hd⟩
    rcases List.mem_append.mp h with h | h
    · exact Or.inl ⟨i, key, h, hr, ho, hd⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨hr, ho, hd⟩
  · rintro (⟨i, key, h, hr, ho, hd⟩ | ⟨hr, ho, hd⟩)
    · exact ⟨i, key, List.mem_append_left _ h, hr, ho, hd⟩
    · exact ⟨I, ks, List.mem_append_right _ (List.mem_singleton_self _), hr, ho, hd⟩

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

/-- sl-run-12, job 3: **the instance of every row of a table has its value cell**: the values of a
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

/-- A cell of a heap is a cell of every heap that extends it. -/
theorem cell_of_extends {h h' : eval.heap.Heap} (hx : HeapExtends h h') {i : Nat}
    {c : eval.heap.Cell} (hc : h.cells.val[i]? = some c) : h'.cells.val[i]? = some c := by
  obtain ⟨t, ht⟩ := hx.1
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]
  exact hc

/-- **The rows of a table of a well formed heap have their value cells** (`CellValid` of the table,
`KeyedLayout`). -/
theorem keyed_rows_inst {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {t : Nat}
    {rows values : eval.heap.Span} (hc : heap.cells.val[t]? = some (.Keyed rows values)) :
    ∀ row ∈ spanOf heap.rows.val rows, ∃ j : Nat, heap.cells.val[j]? = some (eval.heap.Cell.Inst row.instance) :=
  keyedLayout_inst (hw.2.2.2.2.2.2.2.2.2.2.1 t _ hc)

/-- sl-run-12, job 3: **`value_inst` of an instance whose value cell the heap has adds no cell**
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

open Lemma.eval.query.table Lemma.eval.query.astep.lists

abbrev RowState := eval.heap.Heap × DepthTable × Rep × Usize
abbrev RowResult := eval.heap.Heap × DepthTable × Rep

/-- The actual row slice is copied before the match and depth tests. -/
def RowWork (ns : List ir.program.Node) (limit : Usize) (keys : alloc.vec.Vec Usize)
    (reps : alloc.vec.Vec Rep) (rows values : eval.heap.Span) (z : RowState)
    (out : ControlFlow RowState RowResult) : Prop :=
  match out with
  | .done y => y = (z.1,z.2.1,z.2.2.1)
  | .cont (h,d,y,_) =>
    h = z.1 ∧ ∃ (row : eval.heap.Row) (s : Slice Usize) (parts : alloc.vec.Vec Usize) (hit : Bool), (spanOf h.rows.val rows)[z.2.2.2.val]? = some row ∧
      s.val = ((spanOf h.ids.val values).drop row.key_start.val).take row.key_len.val ∧
      alloc.slice.Slice.to_vec core.clone.CloneUsize s = ok parts ∧
      parts.val = s.val ∧ parts.val.length ≤ values.len.val ∧
      eval.query.decide.lookup_row h reps.deref keys.deref parts.deref = ok hit ∧
      if hit then ∃ id keep, eval.cells.value_inst h row.instance = ok (id,h) ∧
        (∃ o, OutcomeRep ns h (.Val id) o) ∧ DepthRep ns h z.2.1 ∧
        z.2.1.within h (.Val id) limit = ok (keep,d) ∧
        if keep then (∃ a, RepRep ns h z.2.2.1 a) ∧ Rep.add h z.2.2.1 (.Val id) = ok y
        else y = z.2.2.1
      else d = z.2.1 ∧ y = z.2.2.1

def RowTrace (ns : List ir.program.Node) (limit : Usize) (keys : alloc.vec.Vec Usize)
    (reps : alloc.vec.Vec Rep) (rows values : eval.heap.Span) :=
  Machine.History (fun z : RowState => lookup_loop3_loop0.body limit keys reps rows values
    z.1 z.2.1 z.2.2.1 z.2.2.2) (RowWork ns limit keys reps rows values)

def TableWork (ns : List ir.program.Node) (limit : Usize) (keys : alloc.vec.Vec Usize)
    (reps : alloc.vec.Vec Rep) (tables : alloc.vec.Vec Usize) (z : RowState)
    (out : ControlFlow RowState RowResult) : Prop :=
  match out with
  | .done y => y = (z.1,z.2.1,z.2.2.1)
  | .cont (h,d,y,_) => ∃ (t : Usize) (rows values : eval.heap.Span), tables.val[z.2.2.2.val]? = some t ∧
      z.1.cells.val[t.val]? = some (.Keyed rows values) ∧
      lookup_loop3_loop0 z.1 z.2.1 limit keys reps z.2.2.1 rows values 0#usize = ok (h,d,y) ∧
      RowTrace ns limit keys reps rows values (z.1,z.2.1,z.2.2.1,0#usize) (h,d,y)

def TableTrace (ns : List ir.program.Node) (limit : Usize) (keys : alloc.vec.Vec Usize)
    (reps : alloc.vec.Vec Rep) (tables : alloc.vec.Vec Usize) :=
  Machine.History (fun z : RowState => lookup_loop3.body limit keys reps tables
    z.1 z.2.1 z.2.2.1 z.2.2.2) (TableWork ns limit keys reps tables)

open Classical in
/-- **The rows of one table** (`lookup_loop3_loop0`): the rep is joined with the instance of every
row that `lookup_row` keeps within the depth limit, and the heap gains no cell (sl-run-12: the value
cell of the instance of each row is in the heap, `hInst`, so `value_inst` finds it). -/
theorem lookup_rows_loop_spec (heap0 : eval.heap.Heap) (depths0 : eval.query.table.DepthTable)
    (i : Usize) (keys : alloc.vec.Vec Usize) (key_reps : alloc.vec.Vec eval.query.table.Rep)
    {aps : List ARep} (hkr : List.Forall₂ (RepRep nodes heap0) key_reps.val aps)
    (rows values : eval.heap.Span) {rl : List (Instance × List Value)}
    (hsr : SpanIn heap0.rows.val rows) (hsv : SpanIn heap0.ids.val values)
    (hR : RowsRep nodes heap0 (spanIds heap0 values) (spanOf heap0.rows.val rows) rl)
    (hw : WfHeap nodes heap0) (hD : DepthRep nodes heap0 depths0)
    (rep0 : eval.query.table.Rep) {A0 : ARep} (hA0r : RepRep nodes heap0 rep0 A0)
    {T : Outcome → Prop} (hA0 : Exact (Clo T) A0)
    (hInst : ∀ row ∈ spanOf heap0.rows.val rows, ∃ j : Nat, heap0.cells.val[j]? = some (eval.heap.Cell.Inst row.instance))
    (hroomA : A0.size + rl.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_loop3_loop0 heap0 depths0 i keys key_reps rep0 rows values
      0#usize ⦃ r => RowTrace nodes i keys key_reps rows values (heap0,depths0,rep0,0#usize) r ∧
        Grew nodes heap0 r.1 0 ∧ DepthRep nodes r.1 r.2.1 ∧
        ∃ C, RepRep nodes r.1 r.2.2 C ∧
          Exact (Clo (Union T (LRows aps (keys.val.map (·.val)) rl i.val))) C ∧
          C.size ≤ A0.size + rl.length ⦄ := by
  set K := keys.val.map (·.val) with hK
  obtain ⟨sR, hsR, hsRv⟩ := spec_imp_exists (rows_of_spec heap0 rows hsr)
  obtain ⟨sV, hsV, hsVv⟩ := spec_imp_exists (ids_of_spec heap0 values hsv)
  have hlen : rows.len.val = rl.length := by
    rw [← spanOf_length hsr, rowsRep_length hR]
  have hVl : (spanIds heap0 values).length = sV.val.length := by
    simp [spanIds, hsVv]
  unfold eval.query.astep.lists.lookup_loop3_loop0
  apply Machine.history
    (measure := fun x : eval.heap.Heap × eval.query.table.DepthTable × eval.query.table.Rep ×
      Usize => rl.length - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ rl.length ∧ Grew nodes heap0 x.1 0 ∧
      DepthRep nodes x.1 x.2.1 ∧ ∃ C, RepRep nodes x.1 x.2.2.1 C ∧
        Exact (Clo (Union T (LRows aps K (rl.take x.2.2.2.val) i.val))) C ∧
        C.size ≤ A0.size + x.2.2.2.val)
  · rintro ⟨heap, depths, rep, r⟩ ⟨hr, hG, hDr, C, hC, hCx, hCs⟩
    dsimp only at hr hG hDr hC hCx hCs ⊢
    unfold eval.query.astep.lists.lookup_loop3_loop0.body
    by_cases hlt : r < rows.len
    · have hlt' : r.val < rl.length := by rw [← hlen]; scalar_tac
      have hx := hG.1
      have hwh := hG.2.1
      rw [rows_of_extend hx hsR, ids_of_extend hx hsV]
      have hrl : (spanOf heap0.rows.val rows).length = rl.length := rowsRep_length hR
      obtain ⟨row, hrow⟩ : ∃ row, sR.val[r.val]? = some row := by
        refine ⟨sR.val[r.val]'(by rw [hsRv, hrl]; exact hlt'), List.getElem?_eq_getElem _⟩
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
      have hpr : PartsRepL nodes heap parts.val ks := by
        rw [hpv, hs2v]
        have e : ((spanIds heap0 values).drop row.key_start.val).take row.key_len.val =
            ((sV.val.drop row.key_start.val).take row.key_len.val).map (·.val) := by
          simp [spanIds, hsVv, List.map_drop, List.map_take]
        rw [e] at hkv
        exact (List.forall₂_map_left_iff.mp hkv).imp fun a b h => repMono hx h
      have hkr' : List.Forall₂ (RepRep nodes heap) (alloc.vec.Vec.deref key_reps).val aps := by
        simpa [alloc.vec.Vec.deref] using hkr.imp fun a b h => repRep_mono hx h
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists (lookup_row_spec (alloc.vec.Vec.deref key_reps) hkr'
        (alloc.vec.Vec.deref keys) (alloc.vec.Vec.deref parts) (by simpa using hpr))
      rw [hb, bind_ok]
      have hKd : (alloc.vec.Vec.deref keys).val.map (·.val) = K := by simp [hK]
      rw [hKd] at hbv
      have htk : rl.take (r.val + 1) = rl.take r.val ++ [(I, ks)] := by
        rw [List.take_add_one, hrlI]; rfl
      have size : parts.val.length ≤ values.len.val := by
        rw [hpv, hs2v, hsVv, List.length_take, List.length_drop, spanOf_length hsv]
        omega
      rw [hsRv, ← spanOf_extend hx.rows hsr] at hrow
      rw [hsVv, ← spanOf_extend hx.ids hsv] at hs2v
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨r1, hr1⟩
        refine ⟨⟨rfl,row,s2,parts,false,hrow,hs2v,hp,hpv,size,hb,rfl,rfl⟩,
          by omega, hG.mono (by omega), hDr, ⟨C, hC, ?_, by omega⟩, by omega⟩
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
        obtain ⟨jI, hjI⟩ := hInst row (by rw [← spanOf_extend hx.rows hsr]; exact List.mem_of_getElem? hrow)
        obtain ⟨⟨i2, heap2⟩, hvi, hh2, hi2⟩ := spec_imp_exists
          (value_inst_found_spec heap row.instance I hwh (cell_of_extends hx hjI)
            (instanceMono hx hI))
        simp only at hh2
        subst hh2
        simp only [hvi, bind_ok, Std.uncurry_apply_pair]
        obtain ⟨⟨b1, depths2⟩, hwi, hb1, hD3, -⟩ := spec_imp_exists
          (depthTable_within_spec hwh hDr (OutcomeRep.val hi2) i)
        simp only at hwi
        simp only [hwi, bind_ok, Std.uncurry_apply_pair]
        have hGt : Grew nodes heap0 heap2 0 := hG
        have hC2 : RepRep nodes heap2 rep C := hC
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨r1, hr1⟩
          refine ⟨⟨rfl,row,s2,parts,true,hrow,hs2v,hp,hpv,size,hb,i2,false,hvi,
            ⟨_,OutcomeRep.val hi2⟩,hDr,hwi,rfl⟩,
            by omega, hGt, hD3, ⟨C, hC2, ?_, by omega⟩, by omega⟩
          refine exact_congr (clo_congr fun o => ?_) hCx
          rw [hr1, htk, RecordJoin.Union, RecordJoin.Union, lRows_snoc]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | ⟨-, rfl, hd⟩)
            · exact Or.inl h
            · exact Or.inr h
            · have := hb1.mpr hd; cases this
        | true =>
          simp only [↓reduceIte]
          have hroomA' : C.size + 3 ≤ Usize.max := by omega
          obtain ⟨rep2, hadd, C2, hC2r, hC2s⟩ := spec_imp_exists (rep_add_spec hwh
            (fun x y => @decide (x = y) (Classical.propDecidable _)) (fun i j x y hx' hy' => by
              simp only [decide_eq_true_eq]
              constructor
              · rintro rfl
                exact usize_ext (valueRep_inj hwh _ _ _ hx' hy')
              · rintro rfl
                exact valueRep_fun' _ _ _ hx' hy') hC2 (OutcomeRep.val hi2) hroomA')
          rw [hadd, bind_ok, bind_ok]
          step as ⟨r1, hr1⟩
          have hjoin := join_rule hCx (exact_clo (aRep_ofOutcome_exact (.val (.inst I))))
          rw [← eqv_classical] at hjoin
          have hex := exact_same (aRep_same_symm hC2s) hjoin
          have hsz := same_join_size hwh hC2r _ hC2s
          have h1 := ofOutcome_size (.val (.inst I))
          refine ⟨⟨rfl,row,s2,parts,true,hrow,hs2v,hp,hpv,size,hb,i2,true,hvi,
            ⟨_,OutcomeRep.val hi2⟩,hDr,hwi,⟨_,hC2⟩,hadd⟩,
            by omega, hGt, hD3, ⟨C2, hC2r, ?_, by rw [hr1]; omega⟩,
            by omega⟩
          refine exact_congr (clo_congr fun o => ?_) hex
          rw [hr1, htk, RecordJoin.Union, RecordJoin.Union, RecordJoin.Union, lRows_snoc]
          have hd := hb1.mp rfl
          constructor
          · rintro ((h | h) | rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨hbv.symm, rfl, hd⟩)
          · rintro (h | h | ⟨-, rfl, -⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : rl.length ≤ r.val := by rw [← hlen]; scalar_tac
      have hreq : r.val = rl.length := by omega
      rw [hreq, List.take_length] at hCx
      rw [hreq] at hCs
      exact ⟨rfl,hG, hDr, C, hC, hCx, hCs⟩
  · refine ⟨by simp, by simpa using Grew.refl hw, hD, A0, hA0r, ?_, by simp⟩
    exact union_none hA0 (fun o h => lRows_nil _ _ _ _ (by simpa using h))

/-- The instances that `LRows` keeps from any of the tables `tabs`. -/
def LTabs (aps : List ARep) (keys : List Nat) (tabs : List (List (Instance × List Value)))
    (lim : Nat) (o : Outcome) : Prop :=
  ∃ rl ∈ tabs, LRows aps keys rl lim o

/-- The number of rows of the tables `tabs`. -/
def tabRows (tabs : List (List (Instance × List Value))) : Nat := (tabs.map List.length).sum

open Classical in
/-- **The tables** (`lookup_loop3`): the rep is joined with the instances that `LRows` keeps from
every table of the list `tables`, and the heap gains no cell (`keyed_rows_inst`). -/
theorem lookup_tables_loop_spec (heap0 : eval.heap.Heap) (depths0 : eval.query.table.DepthTable)
    (i : Usize) (keys : alloc.vec.Vec Usize) (key_reps : alloc.vec.Vec eval.query.table.Rep)
    {aps : List ARep} (hkr : List.Forall₂ (RepRep nodes heap0) key_reps.val aps)
    (tables : alloc.vec.Vec Usize) {tabs : List (List (Instance × List Value))}
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes heap0 t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes heap0) (hD : DepthRep nodes heap0 depths0)
    (rep0 : eval.query.table.Rep) {A0 : ARep} (hA0r : RepRep nodes heap0 rep0 A0)
    {T : Outcome → Prop} (hA0 : Exact (Clo T) A0)
    (hroomA : A0.size + tabRows tabs + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_loop3 heap0 depths0 i keys key_reps rep0 tables 0#usize
      ⦃ r => TableTrace nodes i keys key_reps tables (heap0,depths0,rep0,0#usize) r ∧
        Grew nodes heap0 r.1 0 ∧ DepthRep nodes r.1 r.2.1 ∧
        ∃ C, RepRep nodes r.1 r.2.2 C ∧
          Exact (Clo (Union T (LTabs aps (keys.val.map (·.val)) tabs i.val))) C ∧
          C.size ≤ A0.size + tabRows tabs ⦄ := by
  have hlen : tables.val.length = tabs.length := htabs.length_eq
  have hsum : ∀ k, tabRows (tabs.take k) ≤ tabRows tabs := by
    intro k
    have := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop k tabs)
    simp only [List.map_append, List.sum_append] at this
    unfold tabRows
    omega
  unfold eval.query.astep.lists.lookup_loop3
  apply Machine.history
    (measure := fun x : eval.heap.Heap × eval.query.table.DepthTable × eval.query.table.Rep ×
      Usize => tabs.length - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ tabs.length ∧
      Grew nodes heap0 x.1 0 ∧
      DepthRep nodes x.1 x.2.1 ∧ ∃ C, RepRep nodes x.1 x.2.2.1 C ∧
        Exact (Clo (Union T (LTabs aps (keys.val.map (·.val)) (tabs.take x.2.2.2.val) i.val))) C ∧
        C.size ≤ A0.size + tabRows (tabs.take x.2.2.2.val))
  · rintro ⟨heap, depths, rep, k⟩ ⟨hk, hG, hDr, C, hC, hCx, hCs⟩
    dsimp only at hk hG hDr hC hCx hCs ⊢
    unfold eval.query.astep.lists.lookup_loop3.body
    by_cases hlt : k < alloc.vec.Vec.len tables
    · have hlt' : k.val < tabs.length := by rw [← hlen]; scalar_tac
      have hx := hG.1
      obtain ⟨t, hto⟩ : ∃ t, tables.val[k.val]? = some t :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨rl, hrl⟩ : ∃ rl, tabs[k.val]? = some rl :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hv : ValueRep nodes heap t.val (.keyed rl) := by
        have := List.Forall₂.get htabs (by omega) (by omega) (i := k.val)
        simp only [List.getElem?_eq_some_iff] at hto hrl
        obtain ⟨_, rfl⟩ := hto
        obtain ⟨_, rfl⟩ := hrl
        exact repMono hx this
      cases hv with
      | keyed hc hs hsv hR =>
        simp only [hlt, ↓reduceIte, bind_ok, Lists.vec_index_ok tables k t hto,
          Lists.vec_index_ok heap.cells t _ hc]
        have hkr' : List.Forall₂ (RepRep nodes heap) key_reps.val aps :=
          hkr.imp fun a b h => repRep_mono hx h
        have htk : tabs.take (k.val + 1) = tabs.take k.val ++ [rl] := by
          rw [List.take_add_one, hrl]; rfl
        have hrk : tabRows (tabs.take (k.val + 1)) = tabRows (tabs.take k.val) + rl.length := by
          rw [htk]; simp [tabRows]
        have hrk2 := hsum (k.val + 1)
        refine spec_bind (QueryWorld.with_call (lookup_rows_loop_spec heap depths i keys key_reps hkr' _ _ hs hsv hR
          hG.2.1 hDr rep hC hCx (keyed_rows_inst hG.2.1 hc) (by omega))) ?_
        rintro ⟨heap1, depths1, rep1⟩ ⟨run,trace,hG1, hD1, C1, hC1, hC1x, hC1s⟩
        dsimp only at hG1 hD1 hC1 hC1x hC1s ⊢
        step as ⟨k1, hk1⟩
        refine ⟨⟨t,_,_,hto,hc,run,trace⟩,by omega, ?_, hD1, ⟨C1, hC1, ?_, ?_⟩, by omega⟩
        · simpa using hG.trans hG1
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
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : tabs.length ≤ k.val := by rw [← hlen]; scalar_tac
      have hreq : k.val = tabs.length := by omega
      rw [hreq, List.take_length] at hCx hCs
      exact ⟨rfl,hG, hDr, C, hC, hCx, hCs⟩
  · refine ⟨by simp, by simpa [tabRows] using Grew.refl hw, hD, A0, hA0r, ?_, by simp [tabRows]⟩
    have e : RecordJoin.Union T (LTabs aps (keys.val.map (·.val)) (tabs.take (0#usize).val) i.val)
        = T := funext fun o => propext (by simp [RecordJoin.Union, LTabs])
    rw [e]
    exact hA0

end Lemma.Link.QueryLists
