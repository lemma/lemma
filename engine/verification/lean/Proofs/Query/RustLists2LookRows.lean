module

public import Proofs.Query.RustLists2LookAbs
public import Proofs.Heap.Lookups

public import Proofs.Query.LookupCandidates
public import Proofs.Query.LookupRow

/-! Missing lookup keys admit every row whose components can be
matched by the distinct input places. The table owns each row's
instance cell, so gathering the ids leaves the heap unchanged. -/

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

theorem find_inst_spec (heap : eval.heap.Heap) (i : Usize) (I : Instance)
    (hwf : WfHeap nodes heap) {j : Nat} (hj : heap.cells.val[j]? = some (eval.heap.Cell.Inst i))
    (hi : InstanceRep nodes heap i.val I) :
    heap.find (.Inst i) ⦃ r => ∃ v, r = some v ∧ ValueRep nodes heap v.val (.inst I) ⦄ := by
  apply spec_mono (HeapSpec.find_spec heap (.Inst i) hwf.inv.index)
  rintro (_ | v) found
  · exact False.elim (found _ _ hj ((view_eq_ok_iff _ _ _).mpr (by simp [CellDraft])))
  · obtain ⟨c,hc,hv⟩ := found
    exact ⟨v,rfl,(valueRep_iff_view hc hv).mpr hi⟩


theorem lookup_slice (heap : eval.heap.Heap)
    (rows values : eval.heap.Span) {rl : List (Instance × List Value)}
    (hsr : SpanIn heap.rows.val rows) (hsv : SpanIn heap.ids.val values)
    (hR : RowsRep nodes heap (spanIds heap values) (spanOf heap.rows.val rows) rl)
    (r : Usize) (hlt : r.val < rl.length) :
    (do
      let rs ← eval.heap.Heap.rows_of heap rows
      let row ← Slice.index_usize rs r
      let vs ← eval.heap.Heap.ids_of heap values
      let stop ← row.key_start + row.key_len
      let parts ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Usize) vs { start := row.key_start, «end» := stop }
      ok (row,parts)) ⦃ x =>
        x.1 ∈ spanOf heap.rows.val rows ∧ ∃ I ks, rl[r.val]? = some (I,ks) ∧
        InstanceRep nodes heap x.1.instance.val I ∧ PartsRepL nodes heap x.2.val ks ⦄ := by
  obtain ⟨sR, hsR, hsRv⟩ := spec_imp_exists (rows_of_spec heap rows hsr)
  obtain ⟨sV, hsV, hsVv⟩ := spec_imp_exists (ids_of_spec heap values hsv)
  have hVl : (spanIds heap values).length = sV.val.length := by
    simp [spanIds, hsVv]
  rw [hsR,bind_ok]
  have hrl : (spanOf heap.rows.val rows).length = rl.length := Lemma.Proofs.kd_rowsRep_length hR
  obtain ⟨row, hrow⟩ : ∃ row, sR.val[r.val]? = some row :=
    ⟨sR.val[r.val]'(by rw [hsRv, hrl]; exact hlt), List.getElem?_eq_getElem _⟩
  obtain ⟨I, ks, hrlI, hI, hks, hkv⟩ := rowsRep_get hR (by rw [← hsRv]; exact hrow)
  have hksV : row.key_start.val + row.key_len.val ≤ sV.val.length := by omega
  have hmaxV : sV.val.length ≤ Usize.max := by scalar_tac
  rw [typ_slice_index sR r row hrow,bind_ok,hsV,bind_ok]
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
  have hpr : PartsRepL nodes heap s2.val ks := by
    rw [hs2v]
    have e : ((spanIds heap values).drop row.key_start.val).take row.key_len.val =
        ((sV.val.drop row.key_start.val).take row.key_len.val).map (·.val) := by
      simp [spanIds, hsVv, List.map_drop, List.map_take]
    rw [e] at hkv
    exact List.forall₂_map_left_iff.mp hkv
  rw [spec_ok]
  exact ⟨by rw [← hsRv]; exact List.mem_of_getElem? hrow,I,ks,hrlI,hI,hpr⟩

open Classical in
/-- Each prefix represents the same closed set as joining its matches one by one. -/
theorem lookup_rows_loop_spec (heap : eval.heap.Heap) (keys : Slice Usize)
    (key_reps : Slice eval.query.table.Rep) {aps : List ARep}
    (hkr : List.Forall₂ (RepRep nodes heap) key_reps.val aps)
    (rows values : eval.heap.Span) {rl : List (Instance × List Value)}
    (hsr : SpanIn heap.rows.val rows) (hsv : SpanIn heap.ids.val values)
    (hR : RowsRep nodes heap (spanIds heap values) (spanOf heap.rows.val rows) rl)
    (hw : WfHeap nodes heap)
    (rep0 : eval.query.table.IdSet) {A0 : List Instance} (hA0r : CandidateIds nodes heap rep0 A0)
    {T : Outcome → Prop} (hA0 : Exact (Clo T) (candidates A0))
    (hInst : ∀ row ∈ spanOf heap.rows.val rows,
      ∃ j : Nat, heap.cells.val[j]? = some (eval.heap.Cell.Inst row.instance))
    (hroomA : A0.length + rl.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.matching_rows_loop directIds Merge.SortHost.direct.limbs heap keys key_reps rows values rep0 () 0#usize ⦃ r =>
      r.1 = .Ok () ∧ ∃ C, CandidateIds nodes heap r.2.1 C ∧
        Exact (Clo (Union T (LRows aps (keys.val.map (·.val)) rl))) (candidates C) ∧
        C.length ≤ A0.length + rl.length ⦄ := by
  set K := keys.val.map (·.val) with hK
  have hlen : rows.len.val = rl.length := by
    rw [← spanOf_length hsr, Lemma.Proofs.kd_rowsRep_length hR]
  unfold eval.query.astep.lists.matching_rows_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.table.IdSet × Unit × Usize => rl.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ rl.length ∧ ∃ C, CandidateIds nodes heap x.1 C ∧
        Exact (Clo (Union T (LRows aps K (rl.take x.2.2.val)))) (candidates C) ∧
        C.length ≤ A0.length + x.2.2.val)
  · rintro ⟨rep, ⟨⟩, r⟩ ⟨hr, C, hC, hCx, hCs⟩
    dsimp only at hr hC hCx hCs ⊢
    unfold eval.query.astep.lists.matching_rows_loop.body
    by_cases hlt : r < rows.len
    · have hlt' : r.val < rl.length := by rw [← hlen]; scalar_tac
      obtain ⟨⟨row,s2⟩,slice,member,I,ks,hrlI,hI,hpr⟩ :=
        spec_imp_exists (lookup_slice heap rows values hsr hsv hR r hlt')
      simp only [not_le.mpr hlt,ite_false]
      obtain ⟨rs,read,slice⟩ := (bind_eq_ok ..).mp slice
      obtain ⟨row',pick,slice⟩ := (bind_eq_ok ..).mp slice
      obtain ⟨vs,ids,slice⟩ := (bind_eq_ok ..).mp slice
      obtain ⟨stop,add,slice⟩ := (bind_eq_ok ..).mp slice
      obtain ⟨parts,select,slice⟩ := (bind_eq_ok ..).mp slice
      cases ok_injective slice
      rw [read,bind_ok,pick,bind_ok,ids,bind_ok,add,bind_ok,select,bind_ok]
      have hb := lookup_row_spec key_reps hkr keys s2 hpr
      simp only [hb,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      generalize hbv : lookupRow aps (keys.val.map (·.val)) ks = b
      rw [← hK] at hbv
      symm at hbv
      have htk : rl.take (r.val + 1) = rl.take r.val ++ [(I, ks)] := by
        rw [List.take_add_one, hrlI]; rfl
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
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
        obtain ⟨jI, hjI⟩ := hInst row member
        obtain ⟨_,find,i2,rfl,hi2⟩ := spec_imp_exists (find_inst_spec heap row.instance I hw hjI hI)
        obtain ⟨⟨fresh,out⟩,hadd,C2,hC2r,hC2s,hsz⟩ := spec_imp_exists (hC.insert hi2 (by omega))
        simp only [find,core.option.Option.expect,ofOption,bind_ok,direct_insert_id,hadd,uncurry]
        step as ⟨r1, hr1⟩
        have hjoin := join_rule hCx (exact_clo (aRep_ofOutcome_exact (.val (.inst I))))
        rw [candidate_join] at hjoin
        have hex := exact_same (Lemma.Ir.ARep.Same.symm' hC2s) hjoin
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
    · simp only [le_of_not_gt hlt, ↓reduceIte, spec_ok]
      have hreq : r.val = rl.length := by
        have : rl.length ≤ r.val := by rw [← hlen]; scalar_tac
        omega
      rw [hreq, List.take_length] at hCx
      rw [hreq] at hCs
      exact ⟨by simp, C, hC, hCx, hCs⟩
  · refine ⟨by simp, A0, hA0r, ?_, by simp⟩
    exact union_none hA0 (fun o h => lRows_nil _ _ _ (by simpa using h))

/-- The instances that `LRows` keeps from any of the tables `tabs`. -/
def LTabs (aps : List ARep) (keys : List Nat) (tabs : List (List (Instance × List Value)))
    (o : Outcome) : Prop :=
  ∃ rl ∈ tabs, LRows aps keys rl o

/-- The number of rows of the tables `tabs`. -/
def tabRows (tabs : List (List (Instance × List Value))) : Nat := (tabs.map List.length).sum

/-- A scan of the tables uses one ordered set across every row. -/
theorem lookup_tables_loop_spec (heap : eval.heap.Heap) (keys : Slice Usize)
    (key_reps : Slice eval.query.table.Rep) {aps : List ARep}
    (hkr : List.Forall₂ (RepRep nodes heap) key_reps.val aps)
    (tables : Slice Usize) {tabs : List (List (Instance × List Value))}
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes heap t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes heap)
    (hroomA : tabRows tabs + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_candidates directIds Merge.SortHost.direct.limbs heap keys key_reps tables () ⦃ r =>
      (∀ e, r.1 = .Err e → e = .Index ∧ heapRoom < heap.cells.val.length) ∧
      ∀ res, r.1 = .Ok res → ∃ C, RepRep nodes heap res C ∧
        Exact (Clo (Union RV (LTabs aps (keys.val.map (·.val)) tabs))) C ⦄ := by
  have hlen : tables.val.length = tabs.length := htabs.length_eq
  have hsum : ∀ k, tabRows (tabs.take k) ≤ tabRows tabs := by
    intro k
    have := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop k tabs)
    simp only [List.map_append, List.sum_append] at this
    unfold tabRows
    omega
  obtain ⟨empty,init,hinit⟩ := spec_imp_exists idSet_new_spec
  simp only [eval.query.astep.lists.lookup_candidates,direct_new_ids,init,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.query.astep.lists.lookup_candidates_loop
  apply loop.spec_decr_nat
    (measure := fun x : Unit × eval.query.table.IdSet × Usize => tabs.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ tabs.length ∧
      ∃ C, CandidateIds nodes heap x.2.1 C ∧
        Exact (Clo (Union RV (LTabs aps (keys.val.map (·.val)) (tabs.take x.2.2.val)))) (candidates C) ∧
        C.length ≤ tabRows (tabs.take x.2.2.val))
  · rintro ⟨⟨⟩, rep, k⟩ ⟨hk, C, hC, hCx, hCs⟩
    dsimp only at hk hC hCx hCs ⊢
    unfold eval.query.astep.lists.lookup_candidates_loop.body
    by_cases hlt : k < tables.len
    · have hlt' : k.val < tabs.length := by rw [← hlen]; scalar_tac
      simp only [not_le.mpr hlt,ite_false]
      refine spec_bind (Lemma.Machine.room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err e =>
        obtain ⟨rfl,limit⟩ := hr1
        simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at limit
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok,limit]
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        obtain ⟨t, hto⟩ : ∃ t, tables.val[k.val]? = some t :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨rl, hrl⟩ : ∃ rl, tabs[k.val]? = some rl := ⟨_, List.getElem?_eq_getElem hlt'⟩
        have hv : ValueRep nodes heap t.val (.keyed rl) := by
          obtain ⟨rl', hrl', h⟩ := Lemma.Ir.forall₂_getElem? htabs hto
          rw [hrl] at hrl'
          cases hrl'
          exact h
        cases hv with
        | keyed hc hs hsv hR =>
          simp only [bind_ok, Lemma.Link.typ_slice_index tables k t hto, Lemma.Machine.scan_vec_index_ok heap.cells t _ hc]
          have htk : tabs.take (k.val + 1) = tabs.take k.val ++ [rl] := by
            rw [List.take_add_one, hrl]; rfl
          have hrk : tabRows (tabs.take (k.val + 1)) = tabRows (tabs.take k.val) + rl.length := by
            rw [htk]; simp [tabRows]
          have hrk2 := hsum (k.val + 1)
          obtain ⟨⟨result,rep1,⟨⟩⟩,scan,eq,C1,hC1,hC1x,hC1s⟩ := spec_imp_exists
            (lookup_rows_loop_spec heap keys key_reps hkr _ _ hs hsv hR hw rep hC
              hCx (keyed_rows_inst hw hc) (by omega))
          change result = _ at eq
          subst result
          simp only [eval.query.astep.lists.matching_rows,scan,bind_ok,uncurry]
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
    · have hreq : k.val = tabs.length := by scalar_tac
      rw [hreq,List.take_length] at hCx
      simp only [le_of_not_gt hlt,ite_true,direct_new_ids,init,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      refine ⟨(fun _ h => by cases h), fun res h => ?_⟩
      cases h
      exact ⟨candidates C,⟨⟨[],hinit,.nil⟩,hC,⟨[],hinit,.nil⟩⟩,hCx⟩
  · refine ⟨by simp, [], ⟨[],hinit,.nil⟩, ?_, by simp [tabRows]⟩
    have e : RecordJoin.Union RV (LTabs aps (keys.val.map (·.val)) (tabs.take (0#usize).val))
        = RV := funext fun o => propext (by simp [RecordJoin.Union, LTabs])
    rw [e]
    exact topR_exact

end Lemma.Link.QueryLists
