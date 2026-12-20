module

public import Proofs.Query.WorldHeap
public import Proofs.Query.ComputeDefs
public import Proofs.Steps.ListsCIter
public import Proofs.Steps.ListsElement

/-! **The elements that the rules of `compute` add** (`world.rs`): `add_elements` (the elements of a
value that is a list or a table, none of another value), `add_list_elements` (the elements of every
list of a set of outcomes), and `Elems::add` (the elements and families of a record). Each looks
for room before it makes an element (`table::room`), so the heap stays within what the rules allow
(`Fit`), or it stops for the indices. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}

/-- What a function that adds elements gives: a heap that extends the heap and stays within the room
of a rule, the families kept, and the elements of `E`; or a stop for the indices. -/
def ElemsGrew (nodes : List ir.program.Node) (heap : eval.heap.Heap) (el : eval.query.world.Elems)
    (E : Thunk → Prop)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × eval.query.world.Elems) :
    Prop :=
  match r.1 with
  | .Ok _ => HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧ (CellsSmall heap → CellsSmall r.2.1) ∧
      (∀ k, 2 ≤ k → Fit heap k → Fit r.2.1 k) ∧ r.2.2.families = el.families ∧
      ThunksOf nodes r.2.1 r.2.2.elems E
  | .Err h => h = .Stop .Index

theorem ElemsGrew.mono {el : eval.query.world.Elems} {E E' : Thunk → Prop}
    {r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × eval.query.world.Elems}
    (h : ElemsGrew nodes heap el E r) (hE : ∀ t, E' t ↔ E t) : ElemsGrew nodes heap el E' r := by
  unfold ElemsGrew at *
  split
  · rename_i heq
    rw [heq] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.congr hE⟩
  · rename_i heq
    rw [heq] at h
    exact h

theorem ElemsGrew.refl (hw : WfHeap nodes heap) {el : eval.query.world.Elems} {E : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E) : ElemsGrew nodes heap el E (.Ok (), heap, el) :=
  ⟨heapExtends_refl _, hw, id, fun _ _ h => h, rfl, hE⟩

/-- The elements of a value: those of its list, none of a value that is no list. -/
def valEls (x : Value) : List Thunk := (x.asList?).getD []

theorem elemsOfVals_take_succ {vs : List Value} {k : Nat} (hk : k < vs.length) :
    elemsOfVals (vs.take (k + 1)) = elemsOfVals (vs.take k) ++ valEls vs[k] := by
  show (vs.take (k + 1)).flatMap valEls = (vs.take k).flatMap valEls ++ valEls vs[k]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]

/-- **`add_elements`**: the elements of the value `x`. -/
theorem add_elements_spec (hw : WfHeap nodes heap) {v : Usize} {x : Value}
    (hx : ValueRep nodes heap v.val x) {el : eval.query.world.Elems} {E : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E) :
    eval.query.world.add_elements heap v el ⦃ r =>
      ElemsGrew nodes heap el (fun t => E t ∨ t ∈ valEls x) r ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.add_elements
  obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap v x hx)
  rw [ho, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨n, hn, hnl, hts⟩ : ∃ n : Usize, core.option.Option.unwrap_or o 0#usize = n ∧
      n.val = (valEls x).length ∧ (0 < n.val → x.asList? = some (valEls x)) := by
    cases o with
    | none =>
      cases h : x.asList? with
      | none => exact ⟨0#usize, rfl, by simp [valEls, h], by simp⟩
      | some _ => rw [h] at hlm; exact hlm.elim
    | some m =>
      cases h : x.asList? with
      | none => rw [h] at hlm; exact hlm.elim
      | some ts =>
        rw [h] at hlm
        exact ⟨m, rfl, by simpa [valEls, h] using hlm, fun _ => by simp [valEls, h]⟩
  rw [hn]
  unfold eval.query.world.add_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.query.world.Elems × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧
      ElemsGrew nodes heap el (fun t => E t ∨ t ∈ (valEls x).take q.2.2.val) (.Ok (), q.1, q.2.1))
  · rintro ⟨h1, e, i⟩ ⟨hi, hext, hw1, hsm, hfit, hfam, hT⟩
    dsimp only at hi hext hw1 hsm hfit hfam hT ⊢
    unfold eval.query.world.add_elements_loop.body
    by_cases hlt : i < n
    · have hin : i.val < n.val := hlt
      simp only [hlt, ↓reduceIte]
      refine spec_bind (Pₘ := fun r => match r with
        | .Ok _ => h1.cells.val.length ≤ heapRoom
        | .Err h => h = .Stop .Index) ?_ ?_
      · unfold eval.query.table.room
        refine spec_bind (Machine.room_spec _) ?_
        intro r hr
        cases r with
        | Ok _ => simpa using hr
        | Err s => simp only [spec_ok]; rw [hr.1]
      intro r hr
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact hr
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        dsimp only at hr
        have hil : i.val < (valEls x).length := by omega
        refine spec_bind (element_spec h1 v i x (valEls x) hw1 (by omega)
          (heapExtends_value hext hx) (hts (by omega)) hil) ?_
        rintro ⟨t1, h2⟩ ⟨hg2, ht1⟩
        dsimp only at hg2 ht1
        simp only [uncurry]
        have hl2 := hg2.2.2.1
        refine spec_bind ((hT.mono hg2.1).insert ht1 (by omega)) ?_
        rintro ⟨b, is⟩ his
        dsimp only at his ⊢
        obtain ⟨i', hi', hi'v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        have hi'' : i'.val = i.val + 1 := by simpa using hi'v
        simp only [uncurry, hi', bind_ok, spec_ok]
        refine ⟨⟨by omega, heapExtends_trans hext hg2.1, hg2.2.1, fun h => hg2.2.2.2 (hsm h),
          fun k hk _ => by unfold Fit; dsimp only; omega, hfam, his.congr fun t => ?_⟩, by omega⟩
        rw [hi'', List.take_succ_eq_append_getElem hil, List.mem_append, List.mem_singleton,
          or_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = (valEls x).length := by
        have : ¬ i.val < n.val := hlt
        omega
      rw [hie, List.take_length] at hT
      exact ⟨hext, hw1, hsm, hfit, hfam, hT⟩
  · exact ⟨by simp, heapExtends_refl _, hw, id, fun _ _ h => h, rfl, hE.congr fun t => by simp⟩

/-- `lists_of`: the lists of a `Plain` rep, none otherwise. -/
theorem lists_of_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.world.lists_of r ⦃ v =>
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) v.val (listsOf A) ⦄ := by
  unfold eval.query.world.lists_of
  cases r with
  | Top p =>
    cases A with
    | top q => simp [listsOf]
    | single _ => exact h.elim
    | plain _ _ => exact h.elim
  | Single v =>
    cases A with
    | top q => exact h.elim
    | single _ => simp [listsOf]
    | plain _ _ => exact h.elim
  | Plain f p =>
    cases A with
    | top q => exact h.elim
    | single _ => exact h.elim
    | plain g q =>
      obtain ⟨-, ⟨ls, ⟨hls, -⟩, hl⟩, -⟩ := h
      refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl)) ?_
      intro v hv
      simp only [listsOf]
      have hv' : v.val = p.lists.items.val := by
        have h2 := congrArg Slice.val hv
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using h2.symm
      rw [hv']
      subst hls
      exact List.forall₂_map_left_iff.mp hl

/-- **`add_list_elements`**: the elements of every list of a set of outcomes. -/
theorem add_list_elements_spec (hw : WfHeap nodes heap) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) {el : eval.query.world.Elems} {E : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E) :
    eval.query.world.add_list_elements heap rep el ⦃ r =>
      ElemsGrew nodes heap el (fun t => E t ∨ t ∈ elemsOfVals (listsOf A)) r ⦄ := by
  unfold eval.query.world.add_list_elements
  refine spec_bind (lists_of_spec (nodes := nodes) hA) ?_
  intro ls hls
  generalize listsOf A = vs at hls ⊢
  have hlen : ls.val.length = vs.length := hls.length_eq
  unfold eval.query.world.add_list_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.query.world.Elems × Usize) => vs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ vs.length ∧
      ElemsGrew nodes heap el (fun t => E t ∨ t ∈ elemsOfVals (vs.take q.2.2.val))
        (.Ok (), q.1, q.2.1))
  · rintro ⟨h1, e, i⟩ ⟨hi, hext, hw1, hsm, hfit, hfam, hT⟩
    dsimp only at hi hext hw1 hsm hfit hfam hT ⊢
    unfold eval.query.world.add_list_elements_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len ls
    · have hil : i.val < ls.val.length := hlt
      have hiv : i.val < vs.length := by omega
      simp only [hlt, ↓reduceIte]
      rw [vec_index_ok (List.getElem?_eq_getElem hil), bind_ok]
      have hx := (List.forall₂_iff_get.mp hls).2 i.val hil hiv
      refine spec_bind (add_elements_spec hw1 (heapExtends_value hext hx) hT) ?_
      rintro ⟨r, h2, e2⟩ hr
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact hr
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨hext2, hw2, hsm2, hfit2, hfam2, hT2⟩ := hr
        dsimp only at hext2 hw2 hsm2 hfit2 hfam2 hT2
        obtain ⟨i', hi', hi'v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        have hi'' : i'.val = i.val + 1 := by simpa using hi'v
        rw [hi', bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, heapExtends_trans hext hext2, hw2, fun h => hsm2 (hsm h),
          fun k hk h => hfit2 k hk (hfit k hk h), hfam2.trans hfam, hT2.congr fun t => ?_⟩,
          by dsimp only; omega⟩
        rw [hi'', elemsOfVals_take_succ hiv, List.mem_append, or_assoc]
        rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = vs.length := by
        have : ¬ i.val < ls.val.length := hlt
        omega
      rw [hie, List.take_length] at hT
      exact ⟨hext, hw1, hsm, hfit, hfam, hT⟩
  · exact ⟨by simp, heapExtends_refl _, hw, id, fun _ _ h => h, rfl,
      hE.congr fun t => by simp [elemsOfVals]⟩

/-- **`Elems::add`** of a record: its elements and its families. -/
theorem elems_add_spec {ws : eval.query.ways.Ways} {el : eval.query.world.Elems}
    {E : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes heap ps el E F)
    {r : eval.query.table.Record} {a : ARec} (hr : RecordRep nodes heap ps ws r a)
    (hheap : Fit heap 1024) (hps : ps.length ≤ heapRoom + 1) :
    eval.query.world.Elems.add el r ⦃ e =>
      ElemsOf nodes heap ps e (fun t => E t ∨ t ∈ a.elems) (fun σ => F σ ∨ σ ∈ a.families) ⦄ := by
  have hbig := usize_big
  unfold Fit at hheap
  have hl1 := hel.1.length
  have hl2 := hel.2.length
  obtain ⟨⟨ts, hts, htt, hEi⟩, ⟨xs, hxs, hxl, hFi⟩⟩ := hel
  obtain ⟨-, ⟨us, hus, huf⟩, ⟨fs, hfs, hff⟩, -⟩ := hr
  have hut : ∀ i ∈ us, ∃ t, ThunkRep nodes heap i t := fun i hi => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨t, -, h⟩ := Lemma.Ir.forall₂_getElem? huf hk
    exact ⟨t, h⟩
  have hfl : ∀ i ∈ fs, i < ps.length := fun i hi => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨t, -, h⟩ := Lemma.Ir.forall₂_getElem? hff hk
    exact (List.getElem?_eq_some_iff.mp h).1
  have hl3 : us.length ≤ heap.cells.val.length :=
    nodup_lt_length hus.2.1 fun x hx => Lemma.Link.ThunkRep.lt (hut x hx).choose_spec
  have hl4 := nodup_lt_length hfs.2.1 hfl
  rw [idSetRep_length hts] at hl1
  rw [idSetRep_length hxs] at hl2
  unfold eval.query.world.Elems.add
  refine spec_bind (idSet_insert_all_spec hts hus (by omega)) ?_
  rintro ⟨b1, is⟩ ⟨-, his⟩
  simp only [uncurry]
  refine spec_bind (idSet_insert_all_spec hxs hfs (by omega)) ?_
  rintro ⟨b2, is1⟩ ⟨-, his1⟩
  simp only [uncurry, spec_ok]
  dsimp only at his his1
  refine ⟨⟨_, his, fun i hi => ?_, fun t => ?_⟩, ⟨_, his1, fun i hi => ?_, fun σ => ?_⟩⟩
  · rcases mem_idUnion.mp hi with hi | hi
    · exact htt i hi
    · exact hut i hi
  · show E t ∨ t ∈ a.elems ↔ _
    rw [hEi t]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, mem_idUnion.mpr (Or.inl hi), h⟩
      · obtain ⟨i, hi, h⟩ := Lemma.Ir.FFold.forall₂_right_mem huf h
        exact ⟨i, mem_idUnion.mpr (Or.inr hi), h⟩
    · rintro ⟨i, hi, h⟩
      rcases mem_idUnion.mp hi with hi | hi
      · exact Or.inl ⟨i, hi, h⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
        obtain ⟨t', ht', h'⟩ := Lemma.Ir.forall₂_getElem? huf hk
        have := Lists.thunkFun h' _ h
        subst this
        exact Or.inr (List.mem_of_getElem? ht')
  · rcases mem_idUnion.mp hi with hi | hi
    · exact hxl i hi
    · exact hfl i hi
  · show F σ ∨ σ ∈ a.families ↔ _
    rw [hFi σ]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, mem_idUnion.mpr (Or.inl hi), h⟩
      · obtain ⟨i, hi, h⟩ := Lemma.Ir.FFold.forall₂_right_mem hff h
        exact ⟨i, mem_idUnion.mpr (Or.inr hi), h⟩
    · rintro ⟨i, hi, h⟩
      rcases mem_idUnion.mp hi with hi | hi
      · exact Or.inl ⟨i, hi, h⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
        obtain ⟨t', ht', h'⟩ := Lemma.Ir.forall₂_getElem? hff hk
        rw [h'] at h
        cases h
        exact Or.inr (List.mem_of_getElem? ht')

end Lemma.Link.WorldEnsure
