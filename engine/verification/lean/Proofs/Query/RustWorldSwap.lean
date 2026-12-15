module
public import Proofs.Query.RustWorldModel
public import Proofs.Query.RoomLedgerIdPrefix

/-! Part C9a of goal 5, continued: the swaps of records of `engine/src/core/eval/query/world.rs`
(`swap_ids`, `swap_places`, `swap_parts`, `swap_rep`, `ids_of`, `materialize`, `recall`) against
the model of `Proofs/QueryRecordRename.lean` (`renParts`, `renRep`, `renRec`).

A swap of two roots that are equal or incomparable renames every key by `swapK`, an involution, so
it renames distinct values, thunks and places to distinct ones: the sets of ids that a swap gives
are the renamed lists, no id dropped as a duplicate. Each cell is renamed by `Renamer::cell`
(`cell_spec`, part C4), each place by `Renamer::place` (`place_spec`); `materialize` gives ids
(`World::id`) only to the final images of the families and reads (`ids_of`). The room is
explicit: each renaming grows the load by at most one `stepF` (`cell_step`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## The swap is an involution -/

/-- The swap of two roots that are equal or incomparable is an involution. -/
theorem swapK_invol {Ra Rb : Key} (h : Incomparable Ra Rb) (k : Key) :
    swapK Ra Rb (swapK Ra Rb k) = k := by
  rcases h with rfl | ⟨h1, h2⟩
  · by_cases hp : Ra <+: k
    · rw [swap_one hp, swap_one (List.prefix_append _ _)]
      simp only [List.drop_left]
      exact (List.prefix_append_drop hp).symm
    · rw [swap_none hp hp, swap_none hp hp]
  · by_cases ha : Ra <+: k
    · rw [swap_one ha]
      have hna : ¬ Ra <+: Rb ++ k.drop Ra.length := by
        intro hc
        rcases le_total Ra.length Rb.length with hl | hl
        · exact h1 (List.prefix_of_prefix_length_le hc (List.prefix_append _ _) hl)
        · exact h2 (List.prefix_of_prefix_length_le (List.prefix_append _ _) hc hl)
      simp only [swapK, hna, List.prefix_append, ↓reduceIte, List.drop_left]
      exact (List.prefix_append_drop ha).symm
    · by_cases hb : Rb <+: k
      · have e : swapK Ra Rb k = Ra ++ k.drop Rb.length := by simp [swapK, ha, hb]
        rw [e, swap_one (List.prefix_append _ _), List.drop_left]
        exact (List.prefix_append_drop hb).symm
      · rw [swap_none ha hb, swap_none ha hb]

/-- A list of distinct numbers below `n` has at most `n` of them. -/
theorem nodup_length_le {xs : List Nat} (hnd : xs.Nodup) {n : Nat} (hlt : ∀ x ∈ xs, x < n) :
    xs.length ≤ n := by
  have := (List.subperm_of_subset hnd (fun x hx => List.mem_range.mpr (hlt x hx))).length_le
  simpa using this

/-! ## One cell -/

/-- **`Renamer::cell` of one cell of the world**: renamed, within one `stepF` of the load.
Transitional (load-relative; route B form: `cell_ledger_step`). -/
theorem cell_step {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {id : Usize}
    (hs : Stands nodes heap id.val) (hid : id.val < heap.cells.val.length)
    (hroom : stepF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.cell W.renamer heap s id ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ (CellsSmall heap → CellsSmall q.2.2) ∧
      RenamerRep nodes q.2.2 q.2.1 ∧
      CellRenamed nodes q.2.2 (swapK Ra Rb) id.val q.1.val ∧
      load { W with renamer := q.2.1 } q.2.2 ps ≤ stepF g (load W heap ps) ⦄ := by
  have hRa := pathRep_length_le hw ha
  have hRal := ha.lt
  have hRb := pathRep_length_le hw hb
  have hRbl := hb.lt
  have eL : load W heap ps = heap.cells.val.length + kidsSum heap heap.cells.val.length +
      W.renamer.memo.entries.val.length + ps.length := rfl
  have hsF : stepF g (load W heap ps) = 2 * load W heap ps + 1 +
      3 * load W heap ps * load W heap ps + g (load W heap ps) := rfl
  have hprod : (id.val + 1) * (id.val + Ra.length + Rb.length + 1) ≤
      3 * load W heap ps * load W heap ps := by
    have e1 := Nat.mul_le_mul (show id.val + 1 ≤ load W heap ps by omega)
      (show id.val + Ra.length + Rb.length + 1 ≤ 3 * load W heap ps by omega)
    calc _ ≤ load W heap ps * (3 * load W heap ps) := e1
      _ = 3 * load W heap ps * load W heap ps := by ring
  have hkf := kidsSum_mono heap (show id.val + 1 ≤ heap.cells.val.length by omega)
  have hrS : 2 * kidsSum heap (id.val + 1) + 2 ≤ Usize.max := by omega
  have hrC : heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) + 1 ≤
      Usize.max := by omega
  have hrM : W.renamer.memo.entries.val.length + id.val + 2 ≤ Usize.max := by omega
  have hgk : g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ≤ g (load W heap ps) :=
    hg.1 (by omega)
  refine spec_mono (spec_and (cell_spec hw hwe hr ha hb hinc id hs (kidsFit_of_kidsSum (by omega)) hrC hrM)
    (hK.2.2.2 W.renamer heap s id Ra Rb hw hwe hr ha hb hinc hs hrS hrC hrM)) ?_
  rintro ⟨x, r1, h1⟩ ⟨⟨he, hw1, hr1, -, hcr, hcells, hent, hcs⟩, hk⟩
  refine ⟨he, hw1, hcs, hr1, hcr, ?_⟩
  have e1 : load { W with renamer := r1 } h1 ps = h1.cells.val.length +
      kidsSum h1 h1.cells.val.length + r1.memo.entries.val.length + ps.length := rfl
  dsimp only at hcells hent hk
  change h1.cells.val.length + kidsSum h1 h1.cells.val.length + r1.memo.entries.val.length +
    ps.length ≤ stepF g (load W heap ps)
  omega

/-! ## Sets of ids -/

/-- What the ids of one set of a record stand for, and how a renaming renames it: a cell stands
for one thing, two cells for one thing are one cell, and the renaming of an involution is one. -/
structure IdKind (nodes : List ir.program.Node) (α : Type) where
  rel : eval.heap.Heap → Nat → α → Prop
  ren : (Key → Key) → α → α
  mono : ∀ {h h' : eval.heap.Heap} {i : Nat} {x : α}, HeapExtends h h' → rel h i x → rel h' i x
  stands : ∀ {h : eval.heap.Heap} {i : Nat} {x : α}, rel h i x → Stands nodes h i
  lt : ∀ {h : eval.heap.Heap} {i : Nat} {x : α}, rel h i x → i < h.cells.val.length
  renamed : ∀ {h : eval.heap.Heap} {fk : Key → Key} {i j : Nat} {x : α},
    CellRenamed nodes h fk i j → rel h i x → rel h j (ren fk x)
  inj : ∀ {h : eval.heap.Heap} {i i' : Nat} {x : α}, WfHeap nodes h → rel h i x → rel h i' x →
    i = i'
  func : ∀ {h : eval.heap.Heap} {i : Nat} {x x' : α}, rel h i x → rel h i x' → x = x'
  invol : ∀ {fk : Key → Key}, (∀ k, fk (fk k) = k) → ∀ x, ren fk (ren fk x) = x

theorem IdKind.ren_inj {nodes : List ir.program.Node} {α : Type} (K : IdKind nodes α)
    {fk : Key → Key} (hk : ∀ k, fk (fk k) = k) {x y : α} (h : K.ren fk x = K.ren fk y) : x = y := by
  rw [← K.invol hk x, ← K.invol hk y, h]

/-- The values of a set (`lists`, `other`). -/
def valK (nodes : List ir.program.Node) : IdKind nodes Value where
  rel h i v := ValueRep nodes h i v
  ren := rV
  mono he h := heapExtends_value he h
  stands h := Or.inr (Or.inl ⟨_, h⟩)
  lt h := h.lt
  renamed hc h := renamed_value hc h
  inj hw a b := (wfHeap_iff.mp hw).2.1.value _ _ _ a b
  func a b := Lists.valueFun a _ b
  invol hk v := rV_rV hk v

/-- The instances of a set (`insts`). -/
def instK (nodes : List ir.program.Node) : IdKind nodes Instance where
  rel h i I := ValueRep nodes h i (.inst I)
  ren := rI
  mono he h := heapExtends_value he h
  stands h := Or.inr (Or.inl ⟨_, h⟩)
  lt h := h.lt
  renamed hc h := renamed_value hc h
  inj hw a b := (wfHeap_iff.mp hw).2.1.value _ _ _ a b
  func a b := by have := Lists.valueFun a _ b; injection this
  invol hk I := rI_rI hk I

/-- The thunks of a set (`elems`). -/
def thunkK (nodes : List ir.program.Node) : IdKind nodes Thunk where
  rel h i t := ThunkRep nodes h i t
  ren := rT
  mono he h := heapExtends_thunk he h
  stands h := Or.inr (Or.inr (Or.inl ⟨_, h⟩))
  lt h := h.lt
  renamed hc h := renamed_thunk hc h
  inj hw a b := (wfHeap_iff.mp hw).2.1.thunk _ _ _ a b
  func a b := Lists.thunkFun a _ b
  invol hk t := rT_rT hk t

theorem forall₂_getElem?_both {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} (hi : i < l.length) :
    ∃ a b, l[i]? = some a ∧ m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => exact ⟨_, _, rfl, rfl, hr⟩
    | succ i =>
      obtain ⟨a, b, h1, h2, h3⟩ := ih (by simpa using hi)
      exact ⟨a, b, by simpa using h1, by simpa using h2, h3⟩

theorem forall₂_mem_left' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {x : α} (hx : x ∈ l) :
    ∃ (i : Nat) (b : β), l[i]? = some x ∧ m[i]? = some b ∧ R x b := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨0, _, rfl, rfl, hr⟩
    · obtain ⟨i, b, h1, h2, h3⟩ := ih hx
      exact ⟨i + 1, b, by simpa using h1, by simpa using h2, h3⟩

/-- The state of the loop of `swap_ids` after `i` ids: the renamed cells of the first `i`. -/
def IdsInv {nodes : List ir.program.Node} {α : Type} (K : IdKind nodes α) (g : Nat → Nat)
    (W : eval.query.world.World) (heap0 : eval.heap.Heap) (ps : List Place) (ts : List Nat)
    (xs : List α) (fk : Key → Key)
    (q : eval.query.canon.Renamer × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  q.2.2.2.val ≤ ts.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧
    (CellsSmall heap0 → CellsSmall q.2.1) ∧ RenamerRep nodes q.2.1 q.1 ∧
    load { W with renamer := q.1 } q.2.1 ps ≤ (stepF g)^[q.2.2.2.val] (load W heap0 ps) ∧
    ∃ js, IdSetRep q.2.2.1 js ∧
      List.Forall₂ (K.rel q.2.1) js ((xs.take q.2.2.2.val).map (K.ren fk))

/-- **The loop of `swap_ids`**: every cell of the set renamed, in order, none dropped. -/
theorem swap_ids_loop_spec {nodes : List ir.program.Node} {α : Type} (K : IdKind nodes α)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap0 : eval.heap.Heap} {ps : List Place}
    (hw0 : WfHeap nodes heap0) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap0 s.a.val Ra) (hb : PathRep heap0 s.b.val Rb) (hinc : Incomparable Ra Rb)
    {set : eval.query.table.IdSet} {ts : List Nat} {xs : List α} (hset : IdSetRep set ts)
    (hrel : List.Forall₂ (K.rel heap0) ts xs)
    (hroom : (stepF g)^[ts.length] (load W heap0 ps) + 2 ≤ Usize.max)
    (r : eval.query.canon.Renamer) (heap : eval.heap.Heap) (out : eval.query.table.IdSet)
    (i : Usize) (hI : IdsInv K g W heap0 ps ts xs (swapK Ra Rb) (r, heap, out, i)) :
    eval.query.world.World.swap_ids_loop r heap s set out i ⦃ q =>
      HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ (CellsSmall heap0 → CellsSmall q.2.1) ∧
      RenamerRep nodes q.2.1 q.1 ∧
      load { W with renamer := q.1 } q.2.1 ps ≤ (stepF g)^[ts.length] (load W heap0 ps) ∧
      ∃ js, IdSetRep q.2.2 js ∧ List.Forall₂ (K.rel q.2.1) js (xs.map (K.ren (swapK Ra Rb))) ⦄ := by
  have hS := grows_stepF hg
  have hlen : set.items.val.length = ts.length := by rw [← hset.1, List.length_map]
  have hxl : xs.length = ts.length := hrel.length_eq.symm
  have hinv := swapK_invol hinc
  have hts0 : ts.length ≤ heap0.cells.val.length := nodup_length_le hset.2.1 (fun t ht => by
    obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hrel ht
    exact K.lt h3)
  have hL0 : heap0.cells.val.length ≤ load W heap0 ps := by unfold load; omega
  have hLn := iterate_le_iterate hS (Nat.zero_le ts.length) (load W heap0 ps)
  simp only [Function.iterate_zero, id] at hLn
  unfold eval.query.world.World.swap_ids_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.canon.Renamer × eval.heap.Heap × eval.query.table.IdSet ×
      Usize => ts.length - q.2.2.2.val)
    (inv := IdsInv K g W heap0 ps ts xs (swapK Ra Rb))
  · rintro ⟨r, heap, out, i⟩ ⟨hi, hext, hw, hcs, hr, hload, js, hjs, hjf⟩
    dsimp only at hi hext hw hcs hr hload hjs hjf ⊢
    unfold eval.query.world.World.swap_ids_loop.body
    by_cases hlt : i < alloc.vec.Vec.len set.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < ts.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        omega
      obtain ⟨t, x, hts, hxs, htx⟩ := forall₂_getElem?_both hrel hlt'
      have hil : i.val < set.items.val.length := by omega
      have hu : set.items.val[i.val]? = some (set.items.val[i.val]) := List.getElem?_eq_getElem hil
      have hut : (set.items.val[i.val]).val = t := by
        have : ts[i.val]? = some (set.items.val[i.val]).val := by
          rw [← hset.1, List.getElem?_map, hu]; rfl
        rw [hts] at this
        exact (Option.some.inj this).symm
      rw [vec_index_ok hu, bind_ok]
      have hrt : K.rel heap (set.items.val[i.val]).val x := by rw [hut]; exact K.mono hext htx
      have h1 : (stepF g)^[i.val + 1] (load W heap0 ps) ≤ (stepF g)^[ts.length] (load W heap0 ps) :=
        iterate_le_iterate hS (by omega) _
      have h2 : stepF g (load { W with renamer := r } heap ps) ≤
          (stepF g)^[i.val + 1] (load W heap0 ps) := by
        rw [Function.iterate_succ_apply']; exact hS.1 hload
      refine spec_bind (cell_step hg hK (W := { W with renamer := r }) (ps := ps) hw hwe hr
        (heapExtends_path hext ha) (heapExtends_path hext hb) hinc (K.stands hrt) (K.lt hrt)
        (by omega)) ?_
      rintro ⟨j, r1, h1'⟩ ⟨he1, hw1, hcs1, hr1, hcr, hl1⟩
      dsimp only at he1 hw1 hcs1 hr1 hcr hl1
      have hjrel : K.rel h1' j.val (K.ren (swapK Ra Rb) x) := K.renamed hcr (K.mono he1 hrt)
      have hjsl : js.length = i.val := by
        rw [hjf.length_eq, List.length_map, List.length_take]; omega
      have hnot : j.val ∉ js := by
        intro hm
        obtain ⟨m, y, hjm, hym, hry⟩ := forall₂_mem_left' hjf hm
        have hml : m < i.val := by
          have := (List.getElem?_eq_some_iff.mp hym).1
          simp at this; omega
        obtain ⟨t', x', hts', hxs', htx'⟩ := forall₂_getElem?_both hrel (show m < ts.length by omega)
        have hy : y = K.ren (swapK Ra Rb) x' := by
          rw [List.getElem?_map, List.getElem?_take_of_lt hml, hxs'] at hym
          exact (Option.some.inj hym).symm
        have e1 := K.func (K.mono he1 hry) hjrel
        rw [hy] at e1
        have e2 : x' = x := K.ren_inj hinv e1
        rw [e2] at htx'
        have e3 : t' = t := K.inj hw0 htx' htx
        rw [e3] at hts'
        have := (List.Nodup.getElem?_inj (show m < ts.length by omega) hset.2.1).mp
          (hts'.trans hts.symm)
        omega
      have hjroom : js.length + 2 ≤ Usize.max := by omega
      refine spec_bind (idSet_insert_spec hjs j hjroom) ?_
      rintro ⟨b, out1⟩ ⟨-, hout⟩
      simp only [hnot, ↓reduceIte] at hout
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (r1, h1', out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨show i4.val ≤ ts.length by omega, heapExtends_trans hext he1, hw1,
        fun h0 => hcs1 (hcs h0), hr1, ?_, js ++ [j.val], hout, ?_⟩, ?_⟩
      · have hl1' : load { W with renamer := r1 } h1' ps ≤
            stepF g (load { W with renamer := r } heap ps) := hl1
        show load { W with renamer := r1 } h1' ps ≤ (stepF g)^[i4.val] (load W heap0 ps)
        rw [hi4']
        exact le_trans hl1' h2
      · rw [hi4', List.take_add_one, hxs]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append (hjf.imp fun _ _ h => K.mono he1 h) (.cons hjrel .nil)
      · show ts.length - i4.val < ts.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = ts.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, not_lt] at this
        omega
      rw [hi'] at hload hjf
      rw [List.take_of_length_le (by omega)] at hjf
      exact ⟨hext, hw, hcs, hr, hload, js, hjs, hjf⟩
  · exact hI

/-- **`World::swap_ids`**: the set of the cells of a set renamed, in order, none dropped; only the
renamer of the world changes, and the load grows by at most one `stepF` a cell.
Transitional (load-relative; route B form: `swap_ids_ledger_spec`). -/
theorem swap_ids_spec {nodes : List ir.program.Node} {α : Type} (K : IdKind nodes α)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb)
    (hinc : Incomparable Ra Rb) {set : eval.query.table.IdSet} {ts : List Nat} {xs : List α}
    (hset : IdSetRep set ts) (hrel : List.Forall₂ (K.rel heap) ts xs)
    (hroom : (stepF g)^[ts.length] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_ids W heap s set ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ (CellsSmall heap → CellsSmall q.2.2) ∧
      q.2.1 = { W with renamer := q.2.1.renamer } ∧
      RenamerRep nodes q.2.2 q.2.1.renamer ∧
      load q.2.1 q.2.2 ps ≤ (stepF g)^[ts.length] (load W heap ps) ∧
      ∃ js, IdSetRep q.1 js ∧ List.Forall₂ (K.rel q.2.2) js (xs.map (K.ren (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_ids
  refine spec_bind idSet_new_spec ?_
  intro out hout
  refine spec_bind (swap_ids_loop_spec K hg hK hwe hw ha hb hinc hset hrel hroom W.renamer heap
    out 0#usize ⟨by simp, heapExtends_refl _, hw, fun h => h, hr, by simp, [], hout,
      by simp⟩) ?_
  rintro ⟨r, h1, out1⟩ ⟨he, hw1, hcs, hr1, hl, js, hjs, hjf⟩
  exact (spec_ok _).mpr ⟨he, hw1, hcs, rfl, hr1, hl, js, hjs, hjf⟩

/-! ## Worlds that grow -/

/-- `W'` is `W` with more places, swaps, records and another renamer: the vectors of the places
only grow at their ends, every other field is kept, and no place is decided that `W` did not decide
(the places added are undecided). -/
def Grown (W W' : eval.query.world.World) : Prop :=
  ∃ (t : eval.query.table.PlaceTable) (c : alloc.vec.Vec (Option Usize))
    (s : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap)) (f wt : alloc.vec.Vec Bool)
    (a : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) (r : eval.query.canon.Renamer),
    W' = { W with
      table := t, canon := c, swaps := s, finished := f, waiting := wt, asked := a,
      renamer := r } ∧
    W.canon.val <+: c.val ∧ W.swaps.val <+: s.val ∧ W.finished.val <+: f.val ∧
    (∃ k, wt.val = W.waiting.val ++ List.replicate k false) ∧ W.asked.val <+: a.val ∧
    W.table.records.val <+: t.records.val ∧
    ∀ (i : Nat) (j : Usize), c.val[i]? = some (some j) → W.canon.val[i]? = some (some j)

theorem grown_refl (W : eval.query.world.World) : Grown W W :=
  ⟨W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.renamer, rfl, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, ⟨0, by simp⟩, List.prefix_refl _,
    List.prefix_refl _, fun _ _ h => h⟩

theorem grown_trans {W W' W'' : eval.query.world.World} (h1 : Grown W W') (h2 : Grown W' W'') :
    Grown W W'' := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, p1, p2, p3, p4, p5, p6, p7⟩ := h1
  obtain ⟨t', c', s', f', wt', a', r', rfl, q1, q2, q3, q4, q5, q6, q7⟩ := h2
  obtain ⟨k, hk⟩ := p4
  obtain ⟨k', hk'⟩ := q4
  exact ⟨t', c', s', f', wt', a', r', rfl, p1.trans q1, p2.trans q2, p3.trans q3,
    ⟨k + k', by rw [hk', hk, List.append_assoc, List.replicate_add]⟩, p5.trans q5, p6.trans q6,
    fun i j h => p7 i j (q7 i j h)⟩

theorem grown_renamer (W : eval.query.world.World) (r : eval.query.canon.Renamer) :
    Grown W { W with renamer := r } :=
  ⟨W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, r, rfl, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, ⟨0, by simp⟩, List.prefix_refl _,
    List.prefix_refl _, fun _ _ h => h⟩

theorem grown_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) : Grown W W' := by
  obtain ⟨t, c, s, f, wt, a, rfl, hc, hs, hf, hwt, ha, -, -, hr⟩ := h
  refine ⟨t, c, s, f, wt, a, W.renamer, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact List.prefix_append _ _
  · rw [hs]; exact List.prefix_append _ _
  · rw [hf]; exact List.prefix_append _ _
  · exact ⟨k, hwt⟩
  · rw [ha]; exact List.prefix_append _ _
  · rw [← hr]; exact List.take_prefix _ _
  · intro i j hij
    rw [hc] at hij
    by_cases hi : i < W.canon.val.length
    · rwa [List.getElem?_append_left hi] at hij
    · rw [List.getElem?_append_right (by omega)] at hij
      have := (List.getElem?_eq_some_iff.mp hij)
      simp only [List.getElem_replicate] at this
      cases this.2

/-- A world that grows keeps what `ensure` relies on. -/
theorem keeps_grown {W W' : eval.query.world.World} (h : Grown W W') : Keeps W W' := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, p1, -, p3, p4, -, -⟩ := h
  exact ⟨fun i hi => getElem?_of_prefix p3 hi, fun i j hi => getElem?_of_prefix p1 hi, p4, rfl⟩

theorem askedKeep_grown {W W' : eval.query.world.World} (h : Grown W W') (S : Nat → Prop) :
    AskedKeep W W' S := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, -, -, -, -, p5, -⟩ := h
  exact fun i v _ hv => getElem?_of_prefix p5 hv

theorem keepsA_grown {W W' : eval.query.world.World} (h : Grown W W') : KeepsA W W' :=
  ⟨keeps_grown h, askedKeep_grown h _⟩

/-! ## One place -/

/-- **`Renamer::place` of one place of the world**: renamed, within one `stepF` of the load.
Transitional (load-relative; route B form: `place_ledger_step`). -/
theorem place_step {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : stepF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.place W.renamer heap s p ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ (CellsSmall heap → CellsSmall q.2.2) ∧
      RenamerRep nodes q.2.2 q.2.1 ∧
      PlaceRep nodes q.2.2 q.1 (rP (swapK Ra Rb) π) ∧
      load { W with renamer := q.2.1 } q.2.2 ps ≤ stepF g (load W heap ps) ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_step hg hK hw hwe hr ha hb hinc hs hp.1.lt hroom) ?_
  rintro ⟨i, r1, h1⟩ ⟨he, hw1, hcs, hr1, hcr, hl⟩
  exact (spec_ok _).mpr ⟨he, hw1, hcs, hr1, ⟨renamed_frame hcr (heapExtends_frame he hp.1), hp.2⟩,
    hl⟩

/-! ## Lists of places -/

/-- The state of the loop of `swap_places` after `i` places: the first `i` renamed, in order. -/
def PlacesInv (nodes : List ir.program.Node) (g : Nat → Nat) (W : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps : List Place) (πs : List Place) (fk : Key → Key)
    (q : eval.query.canon.Renamer × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) :
    Prop :=
  q.2.2.2.val ≤ πs.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧
    (CellsSmall heap0 → CellsSmall q.2.1) ∧ RenamerRep nodes q.2.1 q.1 ∧
    load { W with renamer := q.1 } q.2.1 ps ≤ (stepF g)^[q.2.2.2.val] (load W heap0 ps) ∧
    List.Forall₂ (PlaceRep nodes q.2.1) q.2.2.1.val ((πs.take q.2.2.2.val).map (rP fk))

/-- **The loop of `swap_places`**: every place of the list renamed, in order. -/
theorem swap_places_loop_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps : List Place} {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap0 s.a.val Ra) (hb : PathRep heap0 s.b.val Rb) (hinc : Incomparable Ra Rb)
    {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap0) pl.val πs)
    (hroom : (stepF g)^[πs.length] (load W heap0 ps) + 2 ≤ Usize.max)
    (r : eval.query.canon.Renamer) (heap : eval.heap.Heap)
    (out : alloc.vec.Vec eval.outcome.Place) (i : Usize)
    (hI : PlacesInv nodes g W heap0 ps πs (swapK Ra Rb) (r, heap, out, i)) :
    eval.query.world.World.swap_places_loop r heap s pl out i ⦃ q =>
      HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ (CellsSmall heap0 → CellsSmall q.2.1) ∧
      RenamerRep nodes q.2.1 q.1 ∧
      load { W with renamer := q.1 } q.2.1 ps ≤ (stepF g)^[πs.length] (load W heap0 ps) ∧
      List.Forall₂ (PlaceRep nodes q.2.1) q.2.2.val (πs.map (rP (swapK Ra Rb))) ⦄ := by
  have hS := grows_stepF hg
  have hxl : pl.val.length = πs.length := hrel.length_eq
  have hpm : pl.val.length ≤ Usize.max := pl.property
  unfold eval.query.world.World.swap_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.canon.Renamer × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place × Usize => πs.length - q.2.2.2.val)
    (inv := PlacesInv nodes g W heap0 ps πs (swapK Ra Rb))
  · rintro ⟨r, heap, out, i⟩ ⟨hi, hext, hw, hcs, hr, hload, hout⟩
    dsimp only at hi hext hw hcs hr hload hout ⊢
    unfold eval.query.world.World.swap_places_loop.body
    have hlen : (Slice.len pl).val = pl.val.length := Slice.len_val pl
    by_cases hlt : i < Slice.len pl
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv] at this
        omega
      obtain ⟨p, π, hp, hπs, hpπ⟩ := forall₂_getElem?_both hrel (show i.val < pl.val.length by omega)
      rw [slice_index_ok hp, bind_ok]
      have h1 : (stepF g)^[i.val + 1] (load W heap0 ps) ≤ (stepF g)^[πs.length] (load W heap0 ps) :=
        iterate_le_iterate hS (by omega) _
      have h2 : stepF g (load { W with renamer := r } heap ps) ≤
          (stepF g)^[i.val + 1] (load W heap0 ps) := by
        rw [Function.iterate_succ_apply']; exact hS.1 hload
      refine spec_bind (place_step hg hK (W := { W with renamer := r }) (ps := ps) hw hwe hr
        (heapExtends_path hext ha) (heapExtends_path hext hb) hinc
        (placeRep_mono (nodesMono_refl nodes) hext hpπ) (by omega)) ?_
      rintro ⟨q, r1, h1'⟩ ⟨he1, hw1, hcs1, hr1, hq, hl1⟩
      dsimp only at he1 hw1 hcs1 hr1 hq hl1
      have hol : out.val.length = i.val := by
        rw [hout.length_eq, List.length_map, List.length_take]; omega
      refine spec_bind (alloc.vec.Vec.push_spec out q (by omega)) ?_
      intro out1 hout1
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (r1, h1', out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨show i4.val ≤ πs.length by omega, heapExtends_trans hext he1, hw1,
        fun h0 => hcs1 (hcs h0), hr1, ?_, ?_⟩, ?_⟩
      · have hl1' : load { W with renamer := r1 } h1' ps ≤
            stepF g (load { W with renamer := r } heap ps) := hl1
        show load { W with renamer := r1 } h1' ps ≤ (stepF g)^[i4.val] (load W heap0 ps)
        rw [hi4']
        exact le_trans hl1' h2
      · rw [hout1, hi4', List.take_add_one, hπs]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append (hout.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he1 h)
          (.cons hq .nil)
      · show πs.length - i4.val < πs.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, not_lt] at this
        omega
      rw [hi'] at hload hout
      rw [List.take_of_length_le (by omega)] at hout
      exact ⟨hext, hw, hcs, hr, hload, hout⟩
  · exact hI

/-- **`World::swap_places`**: the places of a list renamed, in order; only the renamer of the world
changes, and the load grows by at most one `stepF` a place. Transitional (load-relative; route B
form: `swap_places_ledger_spec`). -/
theorem swap_places_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap) pl.val πs)
    (hroom : (stepF g)^[πs.length] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_places W heap s pl ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ (CellsSmall heap → CellsSmall q.2.2) ∧
      q.2.1 = { W with renamer := q.2.1.renamer } ∧ RenamerRep nodes q.2.2 q.2.1.renamer ∧
      load q.2.1 q.2.2 ps ≤ (stepF g)^[πs.length] (load W heap ps) ∧
      List.Forall₂ (PlaceRep nodes q.2.2) q.1.val (πs.map (rP (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_places
  refine spec_bind (swap_places_loop_spec hg hK hwe ha hb hinc hrel hroom W.renamer heap
    (alloc.vec.Vec.new eval.outcome.Place) 0#usize
    ⟨by simp, heapExtends_refl _, hw, fun h => h, hr, by simp, by simp⟩) ?_
  rintro ⟨r, h1, out1⟩ ⟨he, hw1, hcs, hr1, hl, hout⟩
  exact (spec_ok _).mpr ⟨he, hw1, hcs, rfl, hr1, hl, hout⟩

/-- The places of the ids of a set, in order (`places_in`). -/
theorem places_in_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.query.table.PlaceTable} {ps : List Place} (h : PlaceTableRep nodes heap t ps)
    {set : eval.query.table.IdSet} {fs : List Nat} {πs : List Place} (hset : IdSetRep set fs)
    (hrel : List.Forall₂ (fun i π => ps[i]? = some π) fs πs) :
    eval.query.world.places_in t set ⦃ v => List.Forall₂ (PlaceRep nodes heap) v.val πs ⦄ := by
  have hlen : set.items.val.length = fs.length := by rw [← hset.1, List.length_map]
  have hxl : πs.length = fs.length := hrel.length_eq.symm
  have hpm : set.items.val.length ≤ Usize.max := set.items.property
  unfold eval.query.world.places_in eval.query.world.places_in_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => fs.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.length ∧
      List.Forall₂ (PlaceRep nodes heap) q.1.val (πs.take q.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    dsimp only at hi hout ⊢
    unfold eval.query.world.places_in_loop.body
    by_cases hlt : i < alloc.vec.Vec.len set.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < fs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        omega
      obtain ⟨f, π, hfs, hπs, hfπ⟩ := forall₂_getElem?_both hrel hlt'
      have hil : i.val < set.items.val.length := by omega
      have hu : set.items.val[i.val]? = some (set.items.val[i.val]) := List.getElem?_eq_getElem hil
      have hut : (set.items.val[i.val]).val = f := by
        have : fs[i.val]? = some (set.items.val[i.val]).val := by
          rw [← hset.1, List.getElem?_map, hu]; rfl
        rw [hfs] at this
        exact (Option.some.inj this).symm
      rw [vec_index_ok hu, bind_ok]
      have hπ1 : ps[(set.items.val[i.val]).val]? = some π := by rw [hut]; exact hfπ
      refine spec_bind (placeTable_place_spec h hπ1) ?_
      rintro p ⟨hp, -⟩
      have hol : out.val.length = i.val := by
        rw [hout.length_eq, List.length_take]; omega
      refine spec_bind (alloc.vec.Vec.push_spec out p (by omega)) ?_
      intro out1 hout1
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨show i4.val ≤ fs.length by omega, ?_⟩, ?_⟩
      · rw [hout1, hi4', List.take_add_one, hπs]
        exact List.rel_append hout (.cons hp .nil)
      · show fs.length - i4.val < fs.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = fs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, not_lt] at this
        omega
      rw [hi', ← hxl, List.take_length] at hout
      exact hout
  · exact ⟨by simp, by simp⟩

/-! ## The ids of places -/

/-- The state of the loop of `ids_of` after `i` places: their ids. -/
def IdsOfInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : World) (wid : Bool)
    (W0 : eval.query.world.World) (ps0 : List Place) (T : List Key) (πs : List Place)
    (q : eval.query.world.World × eval.query.table.IdSet × Usize) : Prop :=
  q.2.2.val ≤ πs.length ∧ Grown W0 q.1 ∧ q.1.renamer = W0.renamer ∧
    ∃ ps, ps0 <+: ps ∧ ps.length ≤ ps0.length + q.2.2.val ∧ (∀ π ∈ ps, π ∈ ps0 ∨ π ∈ πs) ∧
      WorldRep nodes heap q.1 w wid ps T ∧
      ∃ js, IdSetRep q.2.1 js ∧ List.Forall₂ (fun j π => ps[j]? = some π) js (πs.take q.2.2.val)

/-- **The loop of `ids_of`**. -/
theorem world_ids_of_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {w : World} {wid : Bool}
    {W0 : eval.query.world.World} {ps0 : List Place} {T : List Key}
    {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap) pl.val πs) (hnd : πs.Nodup)
    {paid : Finset Place} (old : ∀ p ∈ ps0, p ∈ paid) (images : ∀ p ∈ πs, p ∈ paid)
    (hroom : paid.card + 2 ≤ Usize.max)
    (W : eval.query.world.World) (out : eval.query.table.IdSet) (i : Usize)
    (hI : IdsOfInv nodes heap w wid W0 ps0 T πs (W, out, i)) :
    eval.query.world.World.ids_of_loop W pl out i ⦃ y =>
      ∃ W' out', y = tup W' out' ∧ Grown W0 W' ∧ W'.renamer = W0.renamer ∧
        ∃ ps, ps0 <+: ps ∧ ps.length ≤ ps0.length + πs.length ∧ (∀ π ∈ ps, π ∈ ps0 ∨ π ∈ πs) ∧
          WorldRep nodes heap W' w wid ps T ∧
          ∃ js, IdSetRep out' js ∧ List.Forall₂ (fun j π => ps[j]? = some π) js πs ⦄ := by
  have hxl : pl.val.length = πs.length := hrel.length_eq
  have hpm : pl.val.length ≤ Usize.max := pl.property
  unfold eval.query.world.World.ids_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.query.table.IdSet × Usize =>
      πs.length - q.2.2.val)
    (inv := IdsOfInv nodes heap w wid W0 ps0 T πs)
  · rintro ⟨W1, out, i⟩ ⟨hi, hG, hren, ps1, hps1, hpl1, hin1, h1, js, hjs, hjf⟩
    dsimp only at hi hG hren hps1 hpl1 hin1 h1 hjs hjf ⊢
    unfold eval.query.world.World.ids_of_loop.body
    have hlen : (Slice.len pl).val = pl.val.length := Slice.len_val pl
    by_cases hlt : i < Slice.len pl
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv] at this
        omega
      obtain ⟨p, π, hp, hπs, hpπ⟩ := forall₂_getElem?_both hrel (show i.val < pl.val.length by omega)
      rw [slice_index_ok hp, bind_ok]
      have slots : PrefixSlots (fun _ => True) (fun _ p => p ∈ paid) T ps1 :=
        fun _ _ _ p mem => (hin1 p mem).elim (old p) (images p)
      refine spec_bind (world_id_slots_at hwe hw h1 hpπ slots trivial
        (fun _ _ _ _ => images π (List.mem_of_getElem? hπs)) (fun _ inside => inside) hroom) ?_
      rintro ⟨i3, W2⟩ ⟨ps2, hps2, hi3, h2, hpad, hpre, origins⟩
      dsimp only at hps2 hi3 h2 hpad hpre
      have hps2l : ps2.length ≤ ps1.length + 1 := by
        rcases hps2 with e | ⟨-, e⟩ <;> subst e <;> simp
      have hjsl : js.length = i.val := by
        rw [hjf.length_eq, List.length_take]; omega
      have hnot : i3.val ∉ js := by
        intro hm
        obtain ⟨m, y, hjm, hym, hry⟩ := forall₂_mem_left' hjf hm
        have hml : m < i.val := by
          have := (List.getElem?_eq_some_iff.mp hym).1
          simp at this; omega
        have hy : πs[m]? = some y := by
          rw [List.getElem?_take_of_lt hml] at hym; exact hym
        have e1 : y = π := by
          have a1 := getElem?_of_prefix hpre hry
          rw [hi3] at a1
          exact (Option.some.inj a1).symm
        rw [e1] at hy
        have := (List.Nodup.getElem?_inj (show m < πs.length by omega) hnd).mp (hy.trans hπs.symm)
        omega
      have imageCount := RoomLedger.length_le_card hnd images
      have hjroom : js.length + 2 ≤ Usize.max := by omega
      refine spec_bind (idSet_insert_spec hjs i3 hjroom) ?_
      rintro ⟨b, out1⟩ ⟨-, hout⟩
      simp only [hnot, ↓reduceIte] at hout
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (W2, out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      have hW2 := hpad
      obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := hW2
      refine ⟨⟨show i4.val ≤ πs.length by omega, grown_trans hG (grown_padded hpad), hren, ps2,
        hps1.trans hpre, show ps2.length ≤ ps0.length + i4.val by omega, ?_, h2, js ++ [i3.val],
        hout, ?_⟩, ?_⟩
      · intro σ hσ
        rcases hps2 with rfl | ⟨-, rfl⟩
        · exact hin1 σ hσ
        · rcases List.mem_append.mp hσ with hσ | hσ
          · exact hin1 σ hσ
          · rw [List.mem_singleton.mp hσ]
            exact Or.inr (List.mem_of_getElem? hπs)
      · rw [hi4', List.take_add_one, hπs]
        simp only [Option.toList_some]
        exact List.rel_append (hjf.imp fun _ _ h => getElem?_of_prefix hpre h) (.cons hi3 .nil)
      · show πs.length - i4.val < πs.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = πs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, not_lt] at this
        omega
      rw [hi'] at hjf hpl1
      rw [List.take_of_length_le (by omega)] at hjf
      exact ⟨W1, out, rfl, hG, hren, ps1, hps1, hpl1, hin1, h1, js, hjs, hjf⟩
  · exact hI

/-- **`World::ids_of`**: the ids of distinct places, in order; a place the table lacks is added
after its places. Only the place table and the vectors of the places grow. -/
theorem world_ids_of_at {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {w : World} {wid : Bool}
    {W : eval.query.world.World} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap) pl.val πs) (hnd : πs.Nodup)
    {paid : Finset Place} (old : ∀ p ∈ ps, p ∈ paid) (images : ∀ p ∈ πs, p ∈ paid)
    (hroom : paid.card + 2 ≤ Usize.max) :
    eval.query.world.World.ids_of W pl ⦃ q =>
      Grown W q.2 ∧ q.2.renamer = W.renamer ∧
      ∃ ps', ps <+: ps' ∧ ps'.length ≤ ps.length + πs.length ∧ (∀ π ∈ ps', π ∈ ps ∨ π ∈ πs) ∧
        WorldRep nodes heap q.2 w wid ps' T ∧
        ∃ js, IdSetRep q.1 js ∧ List.Forall₂ (fun j π => ps'[j]? = some π) js πs ⦄ := by
  unfold eval.query.world.World.ids_of
  refine spec_bind idSet_new_spec ?_
  intro out hout
  refine spec_bind (world_ids_of_loop_spec hwe hw hrel hnd old images hroom W out 0#usize
    ⟨by simp, grown_refl W, rfl, ps, List.prefix_refl _, by simp, fun π hπ => Or.inl hπ, h, [],
      hout, by simp⟩) ?_
  rintro y ⟨W', out', rfl, hG, hren, ps', hps', hpl, hin, h', js, hjs, hjf⟩
  exact (spec_ok _).mpr ⟨hG, hren, ps', hps', hpl, hin, h', js, hjs, hjf⟩

theorem world_ids_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {w : World} {wid : Bool}
    {W : eval.query.world.World} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {pl : Slice eval.outcome.Place} {πs : List Place}
    (hrel : List.Forall₂ (PlaceRep nodes heap) pl.val πs) (hnd : πs.Nodup)
    (hroom : ps.length + πs.length + 2 ≤ Usize.max) :
    eval.query.world.World.ids_of W pl ⦃ q =>
      Grown W q.2 ∧ q.2.renamer = W.renamer ∧
      ∃ ps', ps <+: ps' ∧ ps'.length ≤ ps.length + πs.length ∧ (∀ π ∈ ps', π ∈ ps ∨ π ∈ πs) ∧
        WorldRep nodes heap q.2 w wid ps' T ∧
        ∃ js, IdSetRep q.1 js ∧ List.Forall₂ (fun j π => ps'[j]? = some π) js πs ⦄ := by
  let paid := ps.toFinset ∪ πs.toFinset
  apply world_ids_of_at hwe hw h hrel hnd (paid := paid)
  · exact fun _ mem => Finset.mem_union_left _ (List.mem_toFinset.mpr mem)
  · exact fun _ mem => Finset.mem_union_right _ (List.mem_toFinset.mpr mem)
  · have bound := Finset.card_union_le ps.toFinset πs.toFinset
    have old := List.toFinset_card_le ps
    have images := List.toFinset_card_le πs
    dsimp [paid]
    omega

/-! ## Records -/

/-- A bound of the steps of one swap undone by `materialize`: one a cell of the rep and the
elements, one a family and a read (counted twice). -/
def recSize (a : ARec) : Nat :=
  a.rep.size + a.elems.length + 2 * a.families.length + 2 * a.reads.length

/-- The bound of a call after the bound of the calls before it. -/
theorem iterate_after {f : Nat → Nat} (hf : Grows f) {L x m n k : Nat} (hx : x ≤ f^[n] L)
    (hk : m + n ≤ k) : f^[m] x ≤ f^[k] L :=
  calc f^[m] x ≤ f^[m] (f^[n] L) := iterate_mono hf m hx
    _ = f^[m + n] L := (Function.iterate_add_apply f m n L).symm
    _ ≤ f^[k] L := iterate_le_iterate hf hk L

/-- **`World::swap_parts`**: the three sets of values renamed; only the renamer changes.
Transitional (load-relative; route B form: `swap_parts_ledger_spec`). -/
theorem swap_parts_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {p : eval.query.table.Parts} {q : AParts} (hp : PartsRep nodes heap p q)
    (hroom : (stepF g)^[q.size] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_parts W heap s p ⦃ y =>
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧ (CellsSmall heap → CellsSmall y.2.2) ∧
      ∃ r, y.2.1 = { W with renamer := r } ∧ RenamerRep nodes y.2.2 r ∧
        load y.2.1 y.2.2 ps ≤ (stepF g)^[q.size] (load W heap ps) ∧
        PartsRep nodes y.2.2 y.1 (renParts (swapK Ra Rb) q) ⦄ := by
  have hS := grows_stepF hg
  obtain ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩ := hp
  have e2 := h2.length_eq
  have e4 := h4.length_eq
  have e6 := h6.length_eq
  have hP : q.size = q.lists.length + q.insts.length + q.other.length := rfl
  have hL0 : load W heap ps ≤ (stepF g)^[0] (load W heap ps) := le_rfl
  have hR0 := iterate_after hS hL0 (m := ls.length) (show ls.length + 0 ≤ q.size by omega)
  unfold eval.query.world.World.swap_parts
  refine spec_bind (swap_ids_spec (valK nodes) hg hK hwe (ps := ps) hw hr ha hb hinc h1 h2
    (by omega)) ?_
  rintro ⟨is1, W1, heap1⟩ ⟨he1, hw1, hcs1, hW1, hr1, hl1, js1, hjs1, hjf1⟩
  dsimp only at he1 hw1 hcs1 hW1 hr1 hl1 hjs1 hjf1
  obtain ⟨r1, rfl⟩ : ∃ r, W1 = { W with renamer := r } := ⟨_, hW1⟩
  have hR1 := iterate_after hS hl1 (m := is.length)
    (show is.length + ls.length ≤ q.size by omega)
  refine spec_bind (swap_ids_spec (instK nodes) hg hK hwe (ps := ps) hw1 hr1
    (heapExtends_path he1 ha) (heapExtends_path he1 hb) hinc h3
    (h4.imp fun _ _ h => (instK nodes).mono he1 h) (by omega)) ?_
  rintro ⟨is2, W2, heap2⟩ ⟨he2, hw2, hcs2, hW2, hr2, hl2, js2, hjs2, hjf2⟩
  dsimp only at he2 hw2 hcs2 hW2 hr2 hl2 hjs2 hjf2
  obtain ⟨r2, rfl⟩ : ∃ r, W2 = { W with renamer := r } := ⟨_, hW2⟩
  have hl2' := hl2.trans (iterate_after hS hl1 (m := is.length) le_rfl)
  have hR2 := iterate_after hS hl2' (m := os.length)
    (show os.length + (is.length + ls.length) ≤ q.size by omega)
  have he12 := heapExtends_trans he1 he2
  refine spec_bind (swap_ids_spec (valK nodes) hg hK hwe (ps := ps) hw2 hr2
    (heapExtends_path he12 ha) (heapExtends_path he12 hb) hinc h5
    (h6.imp fun _ _ h => (valK nodes).mono he12 h) (by omega)) ?_
  rintro ⟨is3, W3, heap3⟩ ⟨he3, hw3, hcs3, hW3, hr3, hl3, js3, hjs3, hjf3⟩
  dsimp only at he3 hw3 hcs3 hW3 hr3 hl3 hjs3 hjf3
  obtain ⟨r3, rfl⟩ : ∃ r, W3 = { W with renamer := r } := ⟨_, hW3⟩
  have hl3' := hl3.trans (iterate_after hS hl2' (m := os.length) le_rfl)
  have hl3'' := hl3'.trans (iterate_le_iterate hS
    (show os.length + (is.length + ls.length) ≤ q.size by omega) _)
  refine (spec_ok _).mpr ⟨heapExtends_trans he12 he3, hw3, fun h0 => hcs3 (hcs2 (hcs1 h0)), r3,
    rfl, hr3, hl3'', ?_⟩
  exact ⟨⟨js1, hjs1, hjf1.imp fun _ _ h => (valK nodes).mono (heapExtends_trans he2 he3) h⟩,
    ⟨js2, hjs2, hjf2.imp fun _ _ h => (instK nodes).mono he3 h⟩, ⟨js3, hjs3, hjf3⟩⟩

/-- **`World::swap_rep`**: the parts of a rep renamed; a rigid value stays.
Transitional (load-relative; route B form: `swap_rep_ledger_spec`). -/
theorem swap_rep_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {rp : eval.query.table.Rep} {a : ARep} (hp : RepRep nodes heap rp a)
    (hroom : (stepF g)^[a.size] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_rep W heap s rp ⦃ y =>
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧ (CellsSmall heap → CellsSmall y.2.2) ∧
      ∃ r, y.2.1 = { W with renamer := r } ∧ RenamerRep nodes y.2.2 r ∧
        load y.2.1 y.2.2 ps ≤ (stepF g)^[a.size] (load W heap ps) ∧
        RepRep nodes y.2.2 y.1 (renRep (swapK Ra Rb) a) ⦄ := by
  unfold eval.query.world.World.swap_rep
  cases rp <;> cases a <;> simp only [RepRep] at hp
  · refine spec_bind (swap_parts_spec hg hK hwe hw hr ha hb hinc hp hroom) ?_
    rintro ⟨p1, W1, heap1⟩ ⟨he, hw1, hcs, r, hW, hr1, hl, hp1⟩
    exact (spec_ok _).mpr ⟨he, hw1, hcs, r, hW, hr1, hl, hp1⟩
  · exact (spec_ok _).mpr ⟨heapExtends_refl _, hw, fun h => h, W.renamer, rfl, hr, le_rfl, hp⟩
  · obtain ⟨rfl, hp⟩ := hp
    refine spec_bind (swap_parts_spec hg hK hwe hw hr ha hb hinc hp hroom) ?_
    rintro ⟨p1, W1, heap1⟩ ⟨he, hw1, hcs, r, hW, hr1, hl, hp1⟩
    exact (spec_ok _).mpr ⟨he, hw1, hcs, r, hW, hr1, hl, rfl, hp1⟩

/-! ## Materializing a record -/

theorem recSize_renRec (fk : Key → Key) (a : ARec) : recSize (renRec fk a) = recSize a := by
  have hr : (renRep fk a.rep).size = a.rep.size := by
    cases a.rep <;> simp [renRep, ARep.size, ARep.parts, renParts, AParts.size]
  simp only [recSize, renRec, hr, List.length_map]

theorem recSize_materialize : ∀ (ks : List (Key × Key)) (a : ARec),
    recSize (Ren.materialize ks a) = recSize a
  | [], _ => rfl
  | k :: ks, a => by
    simp only [Ren.materialize, recSize_renRec, recSize_materialize ks a]

theorem materialize_drop {ks : List (Key × Key)} {k : Nat} (hk : k < ks.length) (a : ARec) :
    Ren.materialize (ks.drop k) a =
      renRec (swapK ks[k].1 ks[k].2) (Ren.materialize (ks.drop (k + 1)) a) := by
  rw [List.drop_eq_getElem_cons hk]
  rfl

/-- The swaps of a place are of two roots of one class each. -/
theorem swapsOk_class {w : World} : ∀ {ks : List (Key × Key)} {π : Place}, SwapsOk w ks π →
    ∀ s ∈ ks, ∃ dd, OneClass w s.1 s.2 dd
  | [], _, _, _, hs => by cases hs
  | _ :: _, _, ⟨hc, _, _, hr⟩, _, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hc
    · exact swapsOk_class hr _ hs

theorem forall₂_length_le {α : Type} {R : Nat → α → Prop} {xs : List Nat} {ys : List α}
    (hnd : xs.Nodup) (h : List.Forall₂ R xs ys) {n : Nat} (hlt : ∀ i x, R i x → i < n) :
    ys.length ≤ n := by
  rw [← h.length_eq]
  exact nodup_length_le hnd (fun i hi => by
    obtain ⟨_, _, _, _, h3⟩ := forall₂_mem_left' h hi
    exact hlt _ _ h3)

theorem partsSize_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    q.size ≤ 3 * heap.cells.val.length := by
  obtain ⟨⟨ls, a1, a2⟩, ⟨is, a3, a4⟩, ⟨os, a5, a6⟩⟩ := h
  have := forall₂_length_le a1.2.1 a2 (fun _ _ h => h.lt)
  have := forall₂_length_le a3.2.1 a4 (fun _ _ h => h.lt)
  have := forall₂_length_le a5.2.1 a6 (fun _ _ h => h.lt)
  unfold AParts.size
  omega

theorem repSize_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rp : eval.query.table.Rep} {q : ARep} (h : RepRep nodes heap rp q) :
    q.size ≤ 3 * heap.cells.val.length := by
  cases rp <;> cases q <;> simp only [RepRep] at h
  · exact partsSize_le h
  · simp [ARep.size, ARep.parts, AParts.empty, AParts.size]
  · exact partsSize_le h.2

/-- The steps of a record are bounded by the load: its ids are distinct cells and places. -/
theorem recSize_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {r : eval.query.table.Record} {a : ARec} (h : RecordRep nodes heap ps r a) :
    recSize a ≤ 4 * (heap.cells.val.length + ps.length) ∧ a.size ≤ recSize a := by
  obtain ⟨hrp, ⟨ts, h1, h2⟩, ⟨fs, h3, h4⟩, ⟨rs, h5, h6⟩, -⟩ := h
  have := repSize_le hrp
  have := forall₂_length_le h1.2.1 h2 (fun _ _ h => h.lt)
  have := forall₂_length_le h3.2.1 h4 (fun _ _ h => (List.getElem?_eq_some_iff.mp h).1)
  have := forall₂_length_le h5.2.1 h6 (fun _ _ h => (List.getElem?_eq_some_iff.mp h).1)
  unfold recSize ARec.size
  omega

/-- The parts of a record that the loop of `materialize` carries: the rep and the elements as in a
record, the families and the reads as places. -/
def MatRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (rep : eval.query.table.Rep)
    (elems : eval.query.table.IdSet) (fam reads : alloc.vec.Vec eval.outcome.Place) (a : ARec) :
    Prop :=
  RepRep nodes heap rep a.rep ∧
  (∃ ts, IdSetRep elems ts ∧ List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts a.elems) ∧
  List.Forall₂ (PlaceRep nodes heap) fam.val a.families ∧
  List.Forall₂ (PlaceRep nodes heap) reads.val a.reads

theorem matRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {rep : eval.query.table.Rep} {elems : eval.query.table.IdSet}
    {fam reads : alloc.vec.Vec eval.outcome.Place} {a : ARec}
    (h : MatRep nodes heap rep elems fam reads a) : MatRep nodes heap' rep elems fam reads a := by
  obtain ⟨h1, ⟨ts, h2, h3⟩, h4, h5⟩ := h
  exact ⟨repRep_mono he h1, ⟨ts, h2, h3.imp fun _ _ h => (thunkK nodes).mono he h⟩,
    h4.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he h,
    h5.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he h⟩

theorem materialize_global : ∀ (ks : List (Key × Key)) (a : ARec),
    (Ren.materialize ks a).global = a.global
  | [], _ => rfl
  | k :: ks, a => by
    show (Ren.materialize ks a).global = a.global
    exact materialize_global ks a

/-- A renaming by an involution keeps the places of a list distinct. -/
theorem nodup_map_rP {fk : Key → Key} (hk : ∀ k, fk (fk k) = k) {πs : List Place}
    (h : πs.Nodup) : (πs.map (rP fk)).Nodup :=
  h.map fun a b e => by rw [← rP_rP hk a, e, rP_rP hk b]

/-- The swaps of a place undone keep the families and the reads of a record distinct. -/
theorem materialize_nodup : ∀ (ks : List (Key × Key)), (∀ s ∈ ks, Incomparable s.1 s.2) →
    ∀ (a : ARec), a.families.Nodup → a.reads.Nodup →
    (Ren.materialize ks a).families.Nodup ∧ (Ren.materialize ks a).reads.Nodup
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | k :: ks, hinc, a, h1, h2 => by
    obtain ⟨e1, e2⟩ := materialize_nodup ks (fun s hs => hinc s (List.mem_cons_of_mem _ hs)) a h1 h2
    have hk := swapK_invol (hinc k List.mem_cons_self)
    exact ⟨nodup_map_rP hk e1, nodup_map_rP hk e2⟩

theorem forall₂_mem_right_of {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {y : β} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- The places of a set of a record are distinct: distinct ids of a table without repeats. -/
theorem forall₂_places_nodup {ps : List Place} (hnd : ps.Nodup) :
    ∀ {fs : List Nat} {πs : List Place}, fs.Nodup →
      List.Forall₂ (fun i π => ps[i]? = some π) fs πs → πs.Nodup
  | _, _, _, .nil => List.nodup_nil
  | i :: _, _ :: _, hfs, .cons hi h => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, forall₂_places_nodup hnd (List.nodup_cons.mp hfs).2 h⟩
    obtain ⟨j, hj, hjπ⟩ := forall₂_mem_right_of h hm
    have e : i = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp
      (hi.trans hjπ.symm)
    subst e
    exact (List.nodup_cons.mp hfs).1 hj

/-- The state of the loop of `materialize` with `k` swaps left: the parts of the record of the
canonical place with the swaps from `k` on undone. -/
def MatInv (nodes : List ir.program.Node) (g : Nat → Nat) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps : List Place) (ks : List (Key × Key)) (a0 : ARec)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep × eval.query.table.IdSet ×
      alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec eval.outcome.Place × Usize) : Prop :=
  q.2.2.2.2.2.2.val ≤ ks.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧
    (CellsSmall heap0 → CellsSmall q.2.1) ∧ q.1 = { W0 with renamer := q.1.renamer } ∧
    RenamerRep nodes q.2.1 q.1.renamer ∧
    load q.1 q.2.1 ps ≤
      (stepF g)^[(ks.length - q.2.2.2.2.2.2.val) * recSize a0] (load W0 heap0 ps) ∧
    MatRep nodes q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      (Ren.materialize (ks.drop q.2.2.2.2.2.2.val) a0)

/-- **The loop of `materialize`**: the swaps of the place undone on the parts of the record, last
swap first; only the renamer of the world changes. -/
theorem materialize_loop_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps : List Place}
    {id : Usize} {v : alloc.vec.Vec eval.query.canon.Swap} (hv : W0.swaps.val[id.val]? = some v)
    {ks : List (Key × Key)} (hks : SwapsRep heap0 v.val ks)
    (hinc : ∀ s ∈ ks, Incomparable s.1 s.2) {a0 : ARec}
    (hroom : (stepF g)^[ks.length * recSize a0] (load W0 heap0 ps) + 2 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (rep : eval.query.table.Rep)
    (elems : eval.query.table.IdSet) (fam reads : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hI : MatInv nodes g W0 heap0 ps ks a0 (W, heap, rep, elems, fam, reads, k)) :
    eval.query.world.World.materialize_loop W heap id rep elems fam reads k ⦃ y =>
      ∃ W' heap' rep' elems' fam' reads', y = tup W' (heap', rep', elems', fam', reads') ∧
        HeapExtends heap0 heap' ∧ WfHeap nodes heap' ∧ (CellsSmall heap0 → CellsSmall heap') ∧
        W' = { W0 with renamer := W'.renamer } ∧ RenamerRep nodes heap' W'.renamer ∧
        load W' heap' ps ≤ (stepF g)^[ks.length * recSize a0] (load W0 heap0 ps) ∧
        MatRep nodes heap' rep' elems' fam' reads' (Ren.materialize ks a0) ⦄ := by
  have hS := grows_stepF hg
  have hvl : v.val.length = ks.length := hks.length_eq
  unfold eval.query.world.World.materialize_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.table.IdSet × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Place × Usize => q.2.2.2.2.2.2.val)
    (inv := MatInv nodes g W0 heap0 ps ks a0)
  · rintro ⟨W1, heap1, rep1, el1, fa1, rd1, k1⟩ ⟨hk, hext, hw1, hcs, hW1, hr1, hload, hmr⟩
    dsimp only at hk hext hw1 hcs hW1 hr1 hload hmr ⊢
    unfold eval.query.world.World.materialize_loop.body
    by_cases hpos : k1 > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < k1.val := by simpa using hpos
      obtain ⟨k2, hk2, hk2v⟩ := usize_sub_ok (x := k1) (y := 1#usize) (by simp; omega)
      have hk2' : k2.val = k1.val - 1 := by simpa using hk2v
      simp only [hk2, bind_ok]
      have hv1 : W1.swaps.val[id.val]? = some v := by rw [hW1]; exact hv
      rw [vec_index_ok hv1, bind_ok]
      have hkl : k2.val < ks.length := by omega
      obtain ⟨sw, kk, hsw, hkk, hp⟩ := forall₂_getElem?_both hks (show k2.val < v.val.length by omega)
      rw [vec_index_ok hsw, bind_ok]
      have hkk' : kk = ks[k2.val] := by
        rw [List.getElem?_eq_getElem hkl] at hkk
        exact (Option.some.inj hkk).symm
      subst hkk'
      have hc : Incomparable ks[k2.val].1 ks[k2.val].2 := hinc _ (List.getElem_mem hkl)
      set M := Ren.materialize (ks.drop k1.val) a0 with hM
      have hsz : recSize M = recSize a0 := recSize_materialize _ _
      obtain ⟨hrp, ⟨ts, hts, htf⟩, hfa, hrd⟩ := hmr
      have e1 := htf.length_eq
      have e2 := hfa.length_eq
      have e3 := hrd.length_eq
      have hP : recSize M = M.rep.size + M.elems.length + 2 * M.families.length +
          2 * M.reads.length := rfl
      have hR := iterate_after hS hload (m := recSize a0)
        (show recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 by
          have : recSize a0 + (ks.length - k1.val) * recSize a0 =
              (ks.length - k1.val + 1) * recSize a0 := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega))
      have hpa := heapExtends_path hext hp.1
      have hpb := heapExtends_path hext hp.2
      have hL0 : load W1 heap1 ps ≤ (stepF g)^[0] (load W1 heap1 ps) := le_rfl
      have hR0 := iterate_after hS hL0 (m := M.rep.size) (show M.rep.size + 0 ≤ recSize M by omega)
      refine spec_bind (swap_rep_spec hg hK hwe (ps := ps) hw1 hr1 hpa hpb hc hrp
        (by
          have := iterate_after hS hload (m := M.rep.size) (show M.rep.size +
            (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 by
              have : recSize a0 + (ks.length - k1.val) * recSize a0 =
                  (ks.length - k1.val + 1) * recSize a0 := by ring
              have h' : recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 := by
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              omega)
          omega)) ?_
      rintro ⟨rep2, W2, heap2⟩ ⟨he2, hw2, hcs2, r2, hW2, hr2, hl2, hrp2⟩
      dsimp only at he2 hw2 hcs2 hW2 hr2 hl2 hrp2
      subst hW2
      have hl2' := hl2.trans (iterate_after hS hload (m := M.rep.size) le_rfl)
      refine spec_bind (swap_ids_spec (thunkK nodes) hg hK hwe (ps := ps) hw2 hr2
        (heapExtends_path he2 hpa) (heapExtends_path he2 hpb) hc hts
        (htf.imp fun _ _ h => (thunkK nodes).mono he2 h)
        (by
          have := iterate_after hS hl2' (m := ts.length) (show ts.length + (M.rep.size +
            (ks.length - k1.val) * recSize a0) ≤ ks.length * recSize a0 by
              have : recSize a0 + (ks.length - k1.val) * recSize a0 =
                  (ks.length - k1.val + 1) * recSize a0 := by ring
              have h' : recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 := by
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              omega)
          omega)) ?_
      rintro ⟨el3, W3, heap3⟩ ⟨he3, hw3, hcs3, hW3, hr3, hl3, js3, hjs3, hjf3⟩
      dsimp only at he3 hw3 hcs3 hW3 hr3 hl3 hjs3 hjf3
      obtain ⟨r3, rfl⟩ : ∃ r, W3 = { W1 with renamer := r } := ⟨_, by rw [hW3]⟩
      have hl3' := hl3.trans (iterate_after hS hl2' (m := ts.length) le_rfl)
      have he23 := heapExtends_trans he2 he3
      refine spec_bind (swap_places_spec hg hK hwe (ps := ps) hw3 hr3
        (heapExtends_path he23 hpa) (heapExtends_path he23 hpb) hc
        (pl := alloc.vec.Vec.deref fa1)
        (by rw [deref_val]; exact hfa.imp fun _ _ h =>
          placeRep_mono (nodesMono_refl nodes) he23 h)
        (by
          have := iterate_after hS hl3' (m := M.families.length) (show M.families.length +
            (ts.length + (M.rep.size + (ks.length - k1.val) * recSize a0)) ≤
              ks.length * recSize a0 by
              have : recSize a0 + (ks.length - k1.val) * recSize a0 =
                  (ks.length - k1.val + 1) * recSize a0 := by ring
              have h' : recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 := by
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              omega)
          omega)) ?_
      rintro ⟨fa4, W4, heap4⟩ ⟨he4, hw4, hcs4, hW4, hr4, hl4, hfa4⟩
      dsimp only at he4 hw4 hcs4 hW4 hr4 hl4 hfa4
      obtain ⟨r4, rfl⟩ : ∃ r, W4 = { W1 with renamer := r } := ⟨_, by rw [hW4]⟩
      have hl4' := hl4.trans (iterate_after hS hl3' (m := M.families.length) le_rfl)
      have he24 := heapExtends_trans he23 he4
      refine spec_bind (swap_places_spec hg hK hwe (ps := ps) hw4 hr4
        (heapExtends_path he24 hpa) (heapExtends_path he24 hpb) hc
        (pl := alloc.vec.Vec.deref rd1)
        (by rw [deref_val]; exact hrd.imp fun _ _ h =>
          placeRep_mono (nodesMono_refl nodes) he24 h)
        (by
          have := iterate_after hS hl4' (m := M.reads.length) (show M.reads.length +
            (M.families.length + (ts.length + (M.rep.size + (ks.length - k1.val) * recSize a0))) ≤
              ks.length * recSize a0 by
              have : recSize a0 + (ks.length - k1.val) * recSize a0 =
                  (ks.length - k1.val + 1) * recSize a0 := by ring
              have h' : recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 := by
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              omega)
          omega)) ?_
      rintro ⟨rd5, W5, heap5⟩ ⟨he5, hw5, hcs5, hW5, hr5, hl5, hrd5⟩
      dsimp only at he5 hw5 hcs5 hW5 hr5 hl5 hrd5
      obtain ⟨r5, rfl⟩ : ∃ r, W5 = { W1 with renamer := r } := ⟨_, by rw [hW5]⟩
      have hl5' := hl5.trans (iterate_after hS hl4' (m := M.reads.length) le_rfl)
      refine (spec_ok _).mpr ⟨⟨show k2.val ≤ ks.length by omega,
        heapExtends_trans hext (heapExtends_trans he24 he5), hw5,
        fun h0 => hcs5 (hcs4 (hcs3 (hcs2 (hcs h0)))), by rw [hW1], hr5, ?_, ?_⟩, ?_⟩
      · refine hl5'.trans (iterate_le_iterate hS ?_ _)
        rw [hk2']
        have : recSize a0 + (ks.length - k1.val) * recSize a0 =
            (ks.length - (k1.val - 1)) * recSize a0 := by
          rw [show ks.length - (k1.val - 1) = ks.length - k1.val + 1 by omega]
          ring
        omega
      · rw [materialize_drop (show k2.val < ks.length by omega), show k2.val + 1 = k1.val by omega]
        have he35 := heapExtends_trans he3 (heapExtends_trans he4 he5)
        show MatRep nodes heap5 rep2 el3 fa4 rd5 (renRec (swapK ks[k2.val].1 ks[k2.val].2) M)
        exact ⟨repRep_mono he35 hrp2,
          ⟨js3, hjs3, hjf3.imp fun _ _ h => (thunkK nodes).mono (heapExtends_trans he4 he5) h⟩,
          hfa4.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) he5 h, hrd5⟩
      · show k2.val < k1.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k1.val = 0 := by
        have : ¬ 0 < k1.val := fun h => hpos (by simpa using h)
        omega
      rw [hk0] at hload hmr
      simp only [Nat.sub_zero, List.drop_zero] at hload hmr
      exact ⟨W1, heap1, rep1, el1, fa1, rd1, rfl, hext, hw1, hcs, hW1, hr1, hload, hmr⟩
  · exact hI

theorem iterate_three {g : Nat → Nat} (L : Nat) : 8 * L ≤ (stepF g)^[3] L := by
  have a1 := stepF_ge g L
  have a2 := stepF_ge g (stepF g L)
  have a3 := stepF_ge g (stepF g (stepF g L))
  show 8 * L ≤ stepF g (stepF g (stepF g L))
  omega

theorem materialize_lengths : ∀ (ks : List (Key × Key)) (a : ARec),
    (Ren.materialize ks a).families.length = a.families.length ∧
      (Ren.materialize ks a).reads.length = a.reads.length
  | [], _ => ⟨rfl, rfl⟩
  | _ :: ks, a => by
    obtain ⟨e1, e2⟩ := materialize_lengths ks a
    exact ⟨by simp [Ren.materialize, renRec, e1], by simp [Ren.materialize, renRec, e2]⟩

/-- The record `materialize` sets, in the world after it, from the parts the loop carried and the
ids of the final images. -/
theorem mat_recordRep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {r : eval.query.table.Record} {rep : eval.query.table.Rep} {elems : eval.query.table.IdSet}
    {fam reads : alloc.vec.Vec eval.outcome.Place} {is is1 : eval.query.table.IdSet}
    {js js1 : List Nat} {a : ARec}
    (hm : MatRep nodes heap rep elems fam reads a) (hjs : IdSetRep is js)
    (hjf : List.Forall₂ (fun j π => ps[j]? = some π) js a.families) (hjs1 : IdSetRep is1 js1)
    (hjf1 : List.Forall₂ (fun j π => ps[j]? = some π) js1 a.reads) (hg : r.global = a.global) :
    RecordRep nodes heap ps { r with rep := rep, elems := elems, families := is, reads := is1 } a :=
  ⟨hm.1, hm.2.1, ⟨js, hjs, hjf⟩, ⟨js1, hjs1, hjf1⟩, hg⟩

/-- **`World::materialize`**: the record of a decided place, from the finished record of its
canonical place with its swaps undone, last swap first, is exact for the place
(`Ren.materialize_rep`); only the final images of its families and reads get ids; the place is
finished. Transitional (load-relative; route B form: `materialize_ledger_spec`). -/
theorem materialize_spec {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {id c : Usize} (hc : W.canon.val[id.val]? = some (some c))
    (hfc : W.finished.val[c.val]? = some true) {v : alloc.vec.Vec eval.query.canon.Swap}
    (hv : W.swaps.val[id.val]? = some v)
    (hroom : (stepF g)^[v.val.length * (4 * load W heap ps) + 3] (load W heap ps) + 2 ≤
      Usize.max) :
    eval.query.world.World.materialize W heap id c ⦃ q =>
      HeapExtends heap q.2 ∧ WfHeap nodes q.2 ∧ (CellsSmall heap → CellsSmall q.2) ∧
      (∃ W' t, Grown W W' ∧ q.1 = { W' with table := t, finished := W'.finished.set id true } ∧
        t.places = W'.table.places ∧ t.index = W'.table.index ∧
        ∃ r', t.records.val = W'.table.records.val.set id.val r') ∧
      ∃ ps', ps <+: ps' ∧ WorldRep nodes q.2 q.1 w wid ps' T ∧
        load q.1 q.2 ps' ≤ (stepF g)^[v.val.length * (4 * load W heap ps) + 3] (load W heap ps) ∧
        q.1.finished.val[id.val]? = some true ⦄ := by
  have hS := grows_stepF hg
  obtain ⟨π, π', v', ks, hπ, hπ', hv', hks, hcan, hok, -, -⟩ := h.canon id.val c hc
  rw [hv] at hv'
  cases hv'
  have hvl : v.val.length = ks.length := hks.length_eq
  have hcl : c.val < ps.length := (List.getElem?_eq_some_iff.mp hπ').1
  have hidl : id.val < ps.length := (List.getElem?_eq_some_iff.mp hπ).1
  have hL : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.materialize
  refine spec_bind (placeTable_record_spec h.table hcl) ?_
  intro r hr
  obtain ⟨a0, hra, har⟩ := h.finished c.val π' r hπ' hfc hr
  obtain ⟨hsz, -⟩ := recSize_le hra
  obtain ⟨hrp, ⟨ts, hts, htf⟩, ⟨fs, hfs, hff⟩, ⟨rs, hrs, hrf⟩, hgl⟩ := hra
  have e1 := htf.length_eq
  have e2 := hff.length_eq
  have e3 := hrf.length_eq
  have hfl0 : a0.families.length ≤ ps.length := by
    rw [← e2]
    exact nodup_length_le hfs.2.1 (fun f hf => by
      obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hff hf
      exact (List.getElem?_eq_some_iff.mp h3).1)
  have hrl0 : a0.reads.length ≤ ps.length := by
    rw [← e3]
    exact nodup_length_le hrs.2.1 (fun f hf => by
      obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hrf hf
      exact (List.getElem?_eq_some_iff.mp h3).1)
  have hrs0 : recSize a0 = a0.rep.size + a0.elems.length + 2 * a0.families.length +
      2 * a0.reads.length := rfl
  have h2 : 4 * (load W heap ps) + 3 ≤ (stepF g)^[2] (load W heap ps) := by
    have a1 := stepF_ge g (load W heap ps)
    have a2 := stepF_ge g (stepF g (load W heap ps))
    show 4 * (load W heap ps) + 3 ≤ stepF g (stepF g (load W heap ps))
    omega
  have hbig : (stepF g)^[2] (load W heap ps) ≤ (stepF g)^[v.val.length * (4 * (load W heap ps)) + 3] (load W heap ps) :=
    iterate_le_iterate hS (by omega) _
  refine spec_bind (rep_copy_spec hrp (by omega)) ?_
  intro rep1 hrep1
  refine spec_bind (idSet_copy_spec hts (by omega)) ?_
  intro el1 hel1
  refine spec_bind (places_in_spec h.table hfs hff) ?_
  intro fa1 hfa1
  refine spec_bind (places_in_spec h.table hrs hrf) ?_
  intro rd1 hrd1
  rw [vec_index_ok hv, bind_ok]
  have hinc : ∀ s ∈ ks, Incomparable s.1 s.2 := fun s hs => by
    obtain ⟨dd, hcl'⟩ := swapsOk_class hok s hs
    exact Ren.incomparable hcl'
  have hn : (alloc.vec.Vec.len v).val = ks.length := by
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hvl
  have hkR : ks.length * recSize a0 ≤ v.val.length * (4 * (load W heap ps)) := by
    rw [hvl]
    exact Nat.mul_le_mul_left _ (by omega)
  have hloop : (stepF g)^[ks.length * recSize a0] (load W heap ps) ≤
      (stepF g)^[v.val.length * (4 * (load W heap ps)) + 3] (load W heap ps) := iterate_le_iterate hS (by omega) (load W heap ps)
  refine spec_bind (materialize_loop_spec hg hK hwe (ps := ps) (a0 := a0) hv hks hinc
    (by omega) W heap rep1 el1 fa1 rd1 (alloc.vec.Vec.len v)
    ⟨by rw [hn], heapExtends_refl _, hw, fun h => h, rfl, h.renamer,
      by rw [hn, Nat.sub_self, Nat.zero_mul]; exact le_rfl,
      by rw [hn, List.drop_length]; exact ⟨hrep1, ⟨ts, hel1, htf⟩, hfa1, hrd1⟩⟩) ?_
  rintro y ⟨W', heap', rep', el', fa', rd', rfl, he, hw', hcs, hW', hr', hl', hmr⟩
  have h' : WorldRep nodes heap' W' w wid ps T := by
    rw [hW']; exact worldRep_renamer (worldRep_mono he h) hr'
  have hG1 : Grown W W' := by rw [hW']; exact grown_renamer W _
  have hnd0 := h.table.2.1
  obtain ⟨hfnM, hrnM⟩ := materialize_nodup ks hinc a0 (forall₂_places_nodup hnd0 hfs.2.1 hff)
    (forall₂_places_nodup hnd0 hrs.2.1 hrf)
  obtain ⟨hlf, hlr⟩ := materialize_lengths ks a0
  have hX : (load W heap ps) ≤ (stepF g)^[ks.length * recSize a0] (load W heap ps) := by
    simpa using iterate_le_iterate hS (Nat.zero_le (ks.length * recSize a0)) (load W heap ps)
  refine spec_bind (world_ids_of_spec hwe hw' h' (pl := alloc.vec.Vec.deref fa')
    (by rw [deref_val]; exact hmr.2.2.1) hfnM (by omega)) ?_
  rintro ⟨is, W2⟩ ⟨hG2, hren2, ps2, hps2, hpl2, -, h2', js, hjs, hjf⟩
  dsimp only at hG2 hren2 hps2 hpl2 h2' hjs hjf
  refine spec_bind (world_ids_of_spec hwe hw' h2' (pl := alloc.vec.Vec.deref rd')
    (by rw [deref_val]; exact hmr.2.2.2) hrnM (by omega)) ?_
  rintro ⟨is1, W3⟩ ⟨hG3, hren3, ps3, hps3, hpl3, -, h3', js1, hjs1, hjf1⟩
  dsimp only at hG3 hren3 hps3 hpl3 h3' hjs1 hjf1
  have hps' : ps <+: ps3 := hps2.trans hps3
  have hG : Grown W W3 := grown_trans hG1 (grown_trans hG2 hG3)
  have hidl' : id.val < ps3.length := by have := hps'.length_le; omega
  have hπ1 : ps3[id.val]? = some π := getElem?_of_prefix hps' hπ
  have hrec' : RecordRep nodes heap' ps3
      { r with rep := rep', elems := el', families := is, reads := is1 } (Ren.materialize ks a0) :=
    mat_recordRep hmr hjs (hjf.imp fun _ _ h => getElem?_of_prefix hps3 h) hjs1 hjf1
      (by rw [materialize_global]; exact hgl)
  refine spec_bind (placeTable_set_spec h3'.table hidl' _) ?_
  rintro t ⟨ht, htp, hti, htr⟩
  have hfl : id.val < W3.finished.val.length := by rw [h3'.finishedLen]; exact hidl'
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hfl), bind_ok]
  refine (spec_ok _).mpr ?_
  have hrl : id.val < W3.table.records.val.length := by rw [h3'.table.2.2.1]; exact hidl'
  have htid : t.records.val[id.val]? = some
      { r with rep := rep', elems := el', families := is, reads := is1 } := by
    rw [htr, List.getElem?_set_self hrl]
  have hfin : (alloc.vec.Vec.set W3.finished id true).val[id.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfl]
  refine ⟨he, hw', hcs, ⟨W3, t, hG, rfl, htp, hti, ?_⟩, ps3, hps', ?_, ?_, hfin⟩
  · exact ⟨_, htr⟩
  · refine ⟨h3'.kind, ht, h3'.canonLen, h3'.swapsLen, ?_, h3'.waitingLen, h3'.askedLen,
      h3'.undecided, h3'.canon, ?_, h3'.classes, h3'.reached, h3'.renamer, h3'.swapsLe,
      h3'.askedDem, ?_, h3'.depths, h3'.rowsLimit, h3'.depthLimit, h3'.askedNodup, h3'.globals,
      ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h3'.finishedLen
    · intro i π0 r0 hπ0 hfi hri
      by_cases hi : i = id.val
      · subst hi
        rw [hπ1] at hπ0
        cases hπ0
        rw [htid] at hri
        cases hri
        refine ⟨(Ren.materialize ks a0), hrec', ?_⟩
        exact Ren.materialize_rep E.hyp E.openKey ks π hok (by rw [hcan]; exact har)
      · have hfi' : W3.finished.val[i]? = some true := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        have hri' : W3.table.records.val[i]? = some r0 := by
          rw [htr, List.getElem?_set_ne (Ne.symm hi)] at hri
          exact hri
        exact h3'.finished i π0 r0 hπ0 hfi' hri'
    · intro i v hwi hfi hv
      replace hfi : (W3.finished.val.set id.val true)[i]? = some false := by
        rw [← alloc.vec.Vec.set_val_eq]; exact hfi
      have hil : i < W3.finished.val.length := by
        have := (List.getElem?_eq_some_iff.mp hfi).1
        rw [List.length_set] at this; exact this
      have hfi' := of_set_true hfi (List.getElem?_eq_getElem hil)
      exact allFin_mono (heapExtends_refl _) (List.prefix_refl _)
        (fun j hj => by
          show (alloc.vec.Vec.set W3.finished id true).val[j]? = some true
          rw [alloc.vec.Vec.set_val_eq]; exact set_true_of _ hj)
        (h3'.askedFin i v hwi hfi' hv)
    · intro i hfi
      show ∃ j : Usize, W3.canon.val[i]? = some (some j)
      by_cases hi : i = id.val
      · subst hi
        obtain ⟨t', c', s', f', wt', a', r'', hW3, hcp, -⟩ := hG
        subst hW3
        exact ⟨c, getElem?_of_prefix hcp hc⟩
      · have hfi' : W3.finished.val[i]? = some true := by
          change (alloc.vec.Vec.set W3.finished id true).val[i]? = some true at hfi
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        exact h3'.finCanon i hfi'
    · intro i j hfi hcj
      change W3.canon.val[i]? = some (some j) at hcj
      show (alloc.vec.Vec.set W3.finished id true).val[j.val]? = some true
      rw [alloc.vec.Vec.set_val_eq]
      by_cases hi : i = id.val
      · subst hi
        obtain ⟨t', c', s', f', wt', a', r'', hW3, hcp, -, hfp, -⟩ := hG
        subst hW3
        rw [getElem?_of_prefix hcp hc] at hcj
        cases hcj
        exact set_true_of _ (getElem?_of_prefix hfp hfc)
      · have hfi' : W3.finished.val[i]? = some true := by
          change (alloc.vec.Vec.set W3.finished id true).val[i]? = some true at hfi
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        exact set_true_of _ (h3'.canonFin i j hfi' hcj)
  · -- the load: the ids add at most the places of the record, twice the places
    have hlW : load W3 heap' ps3 ≤ load W' heap' ps + (Ren.materialize ks a0).families.length + (Ren.materialize ks a0).reads.length := by
      unfold load
      rw [hren3, hren2]
      omega
    show load W3 heap' ps3 ≤ _
    have hst : (stepF g)^[2] ((stepF g)^[ks.length * recSize a0] (load W heap ps)) =
        (stepF g)^[2 + ks.length * recSize a0] (load W heap ps) := (Function.iterate_add_apply _ _ _ _).symm
    have hY := stepF_ge g ((stepF g)^[ks.length * recSize a0] (load W heap ps))
    have hY2 := stepF_ge g (stepF g ((stepF g)^[ks.length * recSize a0] (load W heap ps)))
    have hle : (stepF g)^[2 + ks.length * recSize a0] (load W heap ps) ≤
        (stepF g)^[v.val.length * (4 * (load W heap ps)) + 3] (load W heap ps) := iterate_le_iterate hS (by omega) (load W heap ps)
    have hs2 : (stepF g)^[2] ((stepF g)^[ks.length * recSize a0] (load W heap ps)) =
        stepF g (stepF g ((stepF g)^[ks.length * recSize a0] (load W heap ps))) := rfl
    rw [hlf, hlr] at hlW
    omega

theorem le_iterate {f : Nat → Nat} (hf : Grows f) (k n : Nat) : n ≤ f^[k] n :=
  iterate_le_iterate hf (Nat.zero_le k) n

/-- The path of a place is shorter than the cells of a well formed heap. -/
theorem placeRep_path_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    (Place.path π).length < heap.cells.val.length := by
  obtain ⟨i, -, hi⟩ := spec_imp_exists (gv_frame_instance hp.1)
  obtain ⟨q, -, hq⟩ := spec_imp_exists (gv_instance_path hi)
  exact lt_of_le_of_lt (pathRep_length_le hw hq) hq.lt

/-- **`World::recall`**: the record of a place when it is known, exact for the place: its own
when finished, else that of its finished canonical place with its swaps undone (`materialize`).
The swaps of the place are at most its path (`WorldRep.swapsLe`), so fewer than the load.
Transitional (load-relative; route B form: `recall_ledger_spec`). -/
theorem recall_spec {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g)
    (hwe : WfExprs nodes) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 6] (load W heap ps + 1) + 2 ≤
      Usize.max) :
    eval.query.world.World.recall W heap p ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧
      ∃ ps', ps <+: ps' ∧ π ∈ ps' ∧ WorldRep nodes q.2.2 q.2.1 w wid ps' T ∧
        load q.2.1 q.2.2 ps' ≤
          (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1) ∧
        (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a) ∧
        (∀ e, q.1 = .Err e → e = p) ⦄ := by
  have hS := grows_stepF hg
  have hpl : ps.length ≤ load W heap ps := by unfold load; omega
  have hB := iterate_le_iterate hS (show 3 ≤ load W heap ps * (4 * (load W heap ps + 1)) + 6 by omega)
    (load W heap ps + 1)
  have h3 := iterate_three (g := g) (load W heap ps + 1)
  have hB3 : (stepF g)^[3] ((stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1))
      = (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 6] (load W heap ps + 1) := by
    rw [← Function.iterate_add_apply,
      show 3 + (load W heap ps * (4 * (load W heap ps + 1)) + 3) = load W heap ps * (4 * (load W heap ps + 1)) + 6 by omega]
  have h3' := iterate_three (g := g)
    ((stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1))
  have hle3 := le_iterate hS (load W heap ps * (4 * (load W heap ps + 1)) + 3) (load W heap ps + 1)
  unfold eval.query.world.World.recall
  step with world_id_spec hwe hw h hp (by omega) as ⟨id, W1, ps1, hps1, hid, h1, hpad, hpre⟩
  have hps1l : ps1.length ≤ ps.length + 1 := by
    rcases hps1 with e | ⟨-, e⟩ <;> subst e <;> simp
  have hL1 : load W1 heap ps1 ≤ load W heap ps + 1 := by
    obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := hpad
    show heap.cells.val.length + kidsSum heap heap.cells.val.length +
      W.renamer.memo.entries.val.length + ps1.length ≤ _
    unfold load
    omega
  have hc1 : heap.cells.val.length + ps1.length ≤ load W1 heap ps1 := by unfold load; omega
  have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
  have hmem : π ∈ ps1 := List.mem_of_getElem? hid
  have hfl : id.val < W1.finished.val.length := by rw [h1.finishedLen]; exact hidl
  obtain ⟨b, hb⟩ : ∃ b, W1.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : id.val < W1.canon.val.length := by rw [h1.canonLen]; exact hidl
    obtain ⟨o, ho⟩ : ∃ o, W1.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr ho, bind_ok]
    cases o with
    | none =>
      refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, ps1, hpre, hmem, h1, hL1.trans hle3,
        fun r e => ?_, fun e he => ?_⟩
      · cases e
      · injection he with he
        exact he.symm
    | some c =>
      dsimp only
      obtain ⟨π0, π', v, ks, hπ0, hπ', hv, -, -, -, -, -⟩ := h1.canon id.val c ho
      have hcl2 : c.val < W1.finished.val.length := by
        rw [h1.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
      obtain ⟨b1, hb1⟩ : ∃ b, W1.finished.val[c.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem hcl2⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb1, bind_ok]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, ps1, hpre, hmem, h1, hL1.trans hle3,
          fun r e => ?_, fun e he => ?_⟩
        · cases e
        · injection he with he
          exact he.symm
      · simp only [↓reduceIte]
        have hvS : v.val.length ≤ load W heap ps := by
          have h1 := h1.swapsLe id.val π v hid hv
          have h2 := placeRep_path_lt hw hp
          have h3 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
          omega
        have hk : v.val.length * (4 * load W1 heap ps1) + 3 ≤
            load W heap ps * (4 * (load W heap ps + 1)) + 3 := by
          have := Nat.mul_le_mul hvS (Nat.mul_le_mul_left 4 hL1)
          omega
        have hm3 : (stepF g)^[v.val.length * (4 * load W1 heap ps1) + 3] (load W1 heap ps1) ≤
            (stepF g)^[load W heap ps * (4 * (load W heap ps + 1)) + 3] (load W heap ps + 1) :=
          (iterate_mono hS _ hL1).trans (iterate_le_iterate hS hk _)
        refine spec_bind (materialize_spec E hg hK hwe hw h1 ho hb1 hv (by omega)) ?_
        rintro ⟨W2, heap2⟩ ⟨he2, hw2, -, -, ps2, hps2, h2, hl2, hf2⟩
        dsimp only at he2 hw2 hps2 h2 hl2 hf2
        have hid2 : ps2[id.val]? = some π := getElem?_of_prefix hps2 hid
        have hidl2 : id.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
        refine spec_bind (placeTable_record_spec h2.table hidl2) ?_
        intro r hr
        obtain ⟨a, hra, har⟩ := h2.finished id.val π r hid2 hf2 hr
        obtain ⟨hsz, hsz'⟩ := recSize_le hra
        have hc2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by
          unfold load; omega
        refine spec_bind (record_copy_spec hra (by omega)) ?_
        intro r1 hr1
        refine (spec_ok _).mpr ⟨he2, hw2, ps2, hpre.trans hps2, List.mem_of_getElem? hid2, h2,
          hl2.trans hm3, fun r' e => ?_, fun e he => ?_⟩
        · injection e with e
          subst e
          exact ⟨a, hr1, har⟩
        · cases he
  · simp only [↓reduceIte]
    refine spec_bind (placeTable_record_spec h1.table hidl) ?_
    intro r hr
    obtain ⟨a, hra, har⟩ := h1.finished id.val π r hid hb hr
    obtain ⟨hsz, hsz'⟩ := recSize_le hra
    refine spec_bind (record_copy_spec hra (by omega)) ?_
    intro r1 hr1
    refine (spec_ok _).mpr ⟨heapExtends_refl _, hw, ps1, hpre, hmem, h1, hL1.trans hle3,
      fun r' e => ?_, fun e he => ?_⟩
    · injection e with e
      subst e
      exact ⟨a, hr1, har⟩
    · cases he

end Lemma.Link.QueryWorld
