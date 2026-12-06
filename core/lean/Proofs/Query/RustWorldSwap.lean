module
public import Proofs.Query.RustWorldModel

/-! Part C9a of goal 5, continued: the swaps of records of `core/src/eval/query/world.rs`
(`swap_ids`, `swap_places`, `swap_parts`, `swap_rep`, `swap_record`) against the model of
`Proofs/QueryRecordRename.lean` (`renParts`, `renRep`, `renRec`).

A swap of two roots that are equal or incomparable renames every key by `swapK`, an involution, so
it renames distinct values, thunks and places to distinct ones: the sets of ids that a swap gives
are the renamed lists, no id dropped as a duplicate. Each cell is renamed by `Renamer::cell`
(`cell_spec`, part C4), each place by `Renamer::place` (`place_spec`) and `World::id`. The room is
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

/-- **`Renamer::cell` of one cell of the world**: renamed, within one `stepF` of the load. -/
theorem cell_step {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {id : Usize}
    (hs : Stands nodes heap id.val) (hid : id.val < heap.cells.val.length)
    (hroom : stepF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.cell W.renamer heap s id ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ RenamerRep nodes q.2.2 q.2.1 ∧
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
  refine spec_mono (spec_and (cell_spec hw hwe hr ha hb hinc id hs hrS hrC hrM)
    (hK.2.2.2 W.renamer heap s id Ra Rb hw hwe hr ha hb hinc hs hrS hrC hrM)) ?_
  rintro ⟨x, r1, h1⟩ ⟨⟨he, hw1, hr1, -, hcr, hcells, hent⟩, hk⟩
  refine ⟨he, hw1, hr1, hcr, ?_⟩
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
    RenamerRep nodes q.2.1 q.1 ∧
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
      HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ RenamerRep nodes q.2.1 q.1 ∧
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
  · rintro ⟨r, heap, out, i⟩ ⟨hi, hext, hw, hr, hload, js, hjs, hjf⟩
    dsimp only at hi hext hw hr hload hjs hjf ⊢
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
      rintro ⟨j, r1, h1'⟩ ⟨he1, hw1, hr1, hcr, hl1⟩
      dsimp only at he1 hw1 hr1 hcr hl1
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
      refine ⟨⟨show i4.val ≤ ts.length by omega, heapExtends_trans hext he1, hw1, hr1, ?_, js ++ [j.val], hout, ?_⟩, ?_⟩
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
      exact ⟨hext, hw, hr, hload, js, hjs, hjf⟩
  · exact hI

/-- **`World::swap_ids`**: the set of the cells of a set renamed, in order, none dropped; only the
renamer of the world changes, and the load grows by at most one `stepF` a cell. -/
theorem swap_ids_spec {nodes : List ir.program.Node} {α : Type} (K : IdKind nodes α)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb)
    (hinc : Incomparable Ra Rb) {set : eval.query.table.IdSet} {ts : List Nat} {xs : List α}
    (hset : IdSetRep set ts) (hrel : List.Forall₂ (K.rel heap) ts xs)
    (hroom : (stepF g)^[ts.length] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_ids W heap s set ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ q.2.1 = { W with renamer := q.2.1.renamer } ∧
      RenamerRep nodes q.2.2 q.2.1.renamer ∧
      load q.2.1 q.2.2 ps ≤ (stepF g)^[ts.length] (load W heap ps) ∧
      ∃ js, IdSetRep q.1 js ∧ List.Forall₂ (K.rel q.2.2) js (xs.map (K.ren (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_ids
  refine spec_bind idSet_new_spec ?_
  intro out hout
  refine spec_bind (swap_ids_loop_spec K hg hK hwe hw ha hb hinc hset hrel hroom W.renamer heap
    out 0#usize ⟨by simp, heapExtends_refl _, hw, hr, by simp, [], hout,
      by simp⟩) ?_
  rintro ⟨r, h1, out1⟩ ⟨he, hw1, hr1, hl, js, hjs, hjf⟩
  exact (spec_ok _).mpr ⟨he, hw1, rfl, hr1, hl, js, hjs, hjf⟩

/-! ## Worlds that grow -/

/-- `W'` is `W` with more places, decisions, swaps, records and another renamer: the vectors of
the places only grow at their ends, and every other field is kept. -/
def Grown (W W' : eval.query.world.World) : Prop :=
  ∃ (t : eval.query.table.PlaceTable) (c : alloc.vec.Vec (Option Usize))
    (s : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap)) (f wt : alloc.vec.Vec Bool)
    (a : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) (r : eval.query.canon.Renamer),
    W' = { W with
      table := t, canon := c, swaps := s, finished := f, waiting := wt, asked := a,
      renamer := r } ∧
    W.canon.val <+: c.val ∧ W.swaps.val <+: s.val ∧ W.finished.val <+: f.val ∧
    (∃ k, wt.val = W.waiting.val ++ List.replicate k false) ∧ W.asked.val <+: a.val ∧
    W.table.records.val <+: t.records.val

theorem grown_refl (W : eval.query.world.World) : Grown W W :=
  ⟨W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.renamer, rfl, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, ⟨0, by simp⟩, List.prefix_refl _,
    List.prefix_refl _⟩

theorem grown_trans {W W' W'' : eval.query.world.World} (h1 : Grown W W') (h2 : Grown W' W'') :
    Grown W W'' := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, p1, p2, p3, p4, p5, p6⟩ := h1
  obtain ⟨t', c', s', f', wt', a', r', rfl, q1, q2, q3, q4, q5, q6⟩ := h2
  obtain ⟨k, hk⟩ := p4
  obtain ⟨k', hk'⟩ := q4
  exact ⟨t', c', s', f', wt', a', r', rfl, p1.trans q1, p2.trans q2, p3.trans q3,
    ⟨k + k', by rw [hk', hk, List.append_assoc, List.replicate_add]⟩, p5.trans q5, p6.trans q6⟩

theorem grown_renamer (W : eval.query.world.World) (r : eval.query.canon.Renamer) :
    Grown W { W with renamer := r } :=
  ⟨W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, r, rfl, List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, ⟨0, by simp⟩, List.prefix_refl _,
    List.prefix_refl _⟩

theorem grown_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) : Grown W W' := by
  obtain ⟨t, c, s, f, wt, a, rfl, hc, hs, hf, hwt, ha, -, -, hr⟩ := h
  refine ⟨t, c, s, f, wt, a, W.renamer, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact List.prefix_append _ _
  · rw [hs]; exact List.prefix_append _ _
  · rw [hf]; exact List.prefix_append _ _
  · exact ⟨k, hwt⟩
  · rw [ha]; exact List.prefix_append _ _
  · rw [← hr]; exact List.take_prefix _ _

/-- A world that grows keeps what `ensure` relies on. -/
theorem keeps_grown {W W' : eval.query.world.World} (h : Grown W W') : Keeps W W' := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, p1, -, p3, p4, -, -⟩ := h
  exact ⟨fun i hi => getElem?_of_prefix p3 hi, fun i j hi => getElem?_of_prefix p1 hi, p4, rfl⟩

/-! ## One place -/

/-- **`Renamer::place` of one place of the world**: renamed, within one `stepF` of the load. -/
theorem place_step {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hr : RenamerRep nodes heap W.renamer)
    {s : eval.query.canon.Swap} {Ra Rb : Key} (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : stepF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.place W.renamer heap s p ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ RenamerRep nodes q.2.2 q.2.1 ∧
      PlaceRep nodes q.2.2 q.1 (rP (swapK Ra Rb) π) ∧
      load { W with renamer := q.2.1 } q.2.2 ps ≤ stepF g (load W heap ps) ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (cell_step hg hK hw hwe hr ha hb hinc hs hp.1.lt hroom) ?_
  rintro ⟨i, r1, h1⟩ ⟨he, hw1, hr1, hcr, hl⟩
  exact (spec_ok _).mpr ⟨he, hw1, hr1, ⟨renamed_frame hcr (heapExtends_frame he hp.1), hp.2⟩, hl⟩

/-! ## Sets of places -/

/-- The state of the loop of `swap_places` after `i` places: the ids of the first `i` renamed. -/
def PlacesInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T : List Key)
    (fs : List Nat) (πs : List Place) (fk : Key → Key)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  q.2.2.2.val ≤ fs.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ Grown W0 q.1 ∧
    ∃ ps, ps0 <+: ps ∧ WorldRep nodes q.2.1 q.1 w wid ps T ∧
      load q.1 q.2.1 ps ≤ (stepF g)^[2 * q.2.2.2.val] (load W0 heap0 ps0) ∧
      ∃ js, IdSetRep q.2.2.1 js ∧
        List.Forall₂ (fun j π => ps[j]? = some π) js ((πs.take q.2.2.2.val).map (rP fk))

/-- **The loop of `swap_places`**: every place of the set renamed and given its id, in order, none
dropped. -/
theorem swap_places_loop_spec {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T : List Key}
    (h0 : WorldRep nodes heap0 W0 w wid ps0 T) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap0 s.a.val Ra) (hb : PathRep heap0 s.b.val Rb) (hinc : Incomparable Ra Rb)
    {set : eval.query.table.IdSet} {fs : List Nat} {πs : List Place} (hset : IdSetRep set fs)
    (hrel : List.Forall₂ (fun i π => ps0[i]? = some π) fs πs)
    (hroom : (stepF g)^[2 * fs.length] (load W0 heap0 ps0) + 2 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (out : eval.query.table.IdSet)
    (i : Usize) (hI : PlacesInv nodes w wid g W0 heap0 ps0 T fs πs (swapK Ra Rb) (W, heap, out, i)) :
    eval.query.world.World.swap_places_loop W heap s set out i ⦃ y =>
      ∃ W' heap' out', y = tup W' (heap', out') ∧ HeapExtends heap0 heap' ∧ WfHeap nodes heap' ∧
        Grown W0 W' ∧ ∃ ps, ps0 <+: ps ∧ WorldRep nodes heap' W' w wid ps T ∧
        load W' heap' ps ≤ (stepF g)^[2 * fs.length] (load W0 heap0 ps0) ∧
        ∃ js, IdSetRep out' js ∧
          List.Forall₂ (fun j π => ps[j]? = some π) js (πs.map (rP (swapK Ra Rb))) ⦄ := by
  have hS := grows_stepF hg
  have hlen : set.items.val.length = fs.length := by rw [← hset.1, List.length_map]
  have hxl : πs.length = fs.length := hrel.length_eq.symm
  have hinv := swapK_invol hinc
  have hnd0 := h0.table.2.1
  have hfs0 : fs.length ≤ ps0.length := nodup_length_le hset.2.1 (fun f hf => by
    obtain ⟨_, _, h1, h2, h3⟩ := forall₂_mem_left' hrel hf
    exact (List.getElem?_eq_some_iff.mp h3).1)
  have hL0 : ps0.length ≤ load W0 heap0 ps0 := by unfold load; omega
  have hLn := iterate_le_iterate hS (Nat.zero_le (2 * fs.length)) (load W0 heap0 ps0)
  simp only [Function.iterate_zero, id] at hLn
  unfold eval.query.world.World.swap_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      Usize => fs.length - q.2.2.2.val)
    (inv := PlacesInv nodes w wid g W0 heap0 ps0 T fs πs (swapK Ra Rb))
  · rintro ⟨W1, heap1, out, i⟩ ⟨hi, hext, hw1, hG, ps1, hps1, h1, hload, js, hjs, hjf⟩
    dsimp only at hi hext hw1 hG hps1 h1 hload hjs hjf ⊢
    unfold eval.query.world.World.swap_places_loop.body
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
      have hπ1 : ps1[(set.items.val[i.val]).val]? = some π := by
        rw [hut]; exact getElem?_of_prefix hps1 hfπ
      refine spec_bind (placeTable_place_spec h1.table hπ1) ?_
      rintro p ⟨hp, -⟩
      have h2i : (stepF g)^[2 * i.val + 2] (load W0 heap0 ps0) ≤
          (stepF g)^[2 * fs.length] (load W0 heap0 ps0) := iterate_le_iterate hS (by omega) _
      have hs1 : stepF g (load W1 heap1 ps1) ≤ (stepF g)^[2 * i.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hS.1 hload
      have hs2 : stepF g ((stepF g)^[2 * i.val + 1] (load W0 heap0 ps0)) =
          (stepF g)^[2 * i.val + 2] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply' (n := 2 * i.val + 1)]
      have hs3 := hS.2 ((stepF g)^[2 * i.val + 1] (load W0 heap0 ps0))
      have hob : stepF g ((stepF g)^[2 * i.val + 1] (load W0 heap0 ps0)) ≤
          (stepF g)^[2 * fs.length] (load W0 heap0 ps0) := hs2 ▸ h2i
      have hk1 := hS.2 (load W1 heap1 ps1)
      have hs4 := stepF_ge g ((stepF g)^[2 * i.val + 1] (load W0 heap0 ps0))
      refine spec_bind (place_step hg hK (ps := ps1) hw1 hwe h1.renamer (heapExtends_path hext ha)
        (heapExtends_path hext hb) hinc hp (by omega)) ?_
      rintro ⟨q, r, heap2⟩ ⟨he2, hw2, hr2, hq, hl2⟩
      dsimp only at he2 hw2 hr2 hq hl2
      have h1' := worldRep_renamer (worldRep_mono he2 h1) hr2
      have hpl1 : ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
      refine spec_bind (world_id_spec hwe hw2 h1' hq (by omega)) ?_
      rintro ⟨i3, W2⟩ ⟨ps2, hps2, hi3, h2, hpad, hpre⟩
      dsimp only at hps2 hi3 h2 hpad hpre
      have hps2l : ps2.length ≤ ps1.length + 1 := by
        rcases hps2 with e | ⟨-, e⟩ <;> subst e <;> simp
      have hW2 := hpad
      obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := hW2
      have hjsl : js.length = i.val := by
        rw [hjf.length_eq, List.length_map, List.length_take]; omega
      have hnot : i3.val ∉ js := by
        intro hm
        obtain ⟨m, y, hjm, hym, hry⟩ := forall₂_mem_left' hjf hm
        have hml : m < i.val := by
          have := (List.getElem?_eq_some_iff.mp hym).1
          simp at this; omega
        obtain ⟨f', π', hfs', hπs', hfπ'⟩ := forall₂_getElem?_both hrel (show m < fs.length by omega)
        have hy : y = rP (swapK Ra Rb) π' := by
          rw [List.getElem?_map, List.getElem?_take_of_lt hml, hπs'] at hym
          exact (Option.some.inj hym).symm
        have e1 : rP (swapK Ra Rb) π' = rP (swapK Ra Rb) π := by
          have a1 := getElem?_of_prefix hpre hry
          rw [hi3, hy] at a1
          exact (Option.some.inj a1).symm
        have e2 : π' = π := by
          rw [← rP_rP hinv π', e1, rP_rP hinv π]
        rw [e2] at hfπ'
        have e3 : f' = f := by
          have hlt0 : f' < ps0.length := (List.getElem?_eq_some_iff.mp hfπ').1
          exact (List.Nodup.getElem?_inj hlt0 hnd0).mp (hfπ'.trans hfπ.symm)
        rw [e3] at hfs'
        have := (List.Nodup.getElem?_inj (show m < fs.length by omega) hset.2.1).mp
          (hfs'.trans hfs.symm)
        omega
      have hjroom : js.length + 2 ≤ Usize.max := by omega
      refine spec_bind (idSet_insert_spec hjs i3 hjroom) ?_
      rintro ⟨b, out1⟩ ⟨-, hout⟩
      simp only [hnot, ↓reduceIte] at hout
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      simp only [hi4, bind_ok]
      show (ok (cont (_, heap2, out1, i4)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hi4' : i4.val = i.val + 1 := by simpa using hi4v
      refine ⟨⟨show i4.val ≤ fs.length by omega, heapExtends_trans hext he2, hw2,
        grown_trans hG (grown_trans (grown_renamer W1 r) (grown_padded hpad)), ps2,
        hps1.trans hpre, h2, ?_, js ++ [i3.val], hout, ?_⟩, ?_⟩
      · rw [hi4']
        show heap2.cells.val.length + kidsSum heap2 heap2.cells.val.length +
              r.memo.entries.val.length + ps2.length ≤ _
        have e' : load { W1 with renamer := r } heap2 ps1 =
            heap2.cells.val.length + kidsSum heap2 heap2.cells.val.length +
              r.memo.entries.val.length + ps1.length := rfl
        rw [show 2 * (i.val + 1) = 2 * i.val + 2 by ring]
        omega
      · rw [hi4', List.take_add_one, hπs]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append (hjf.imp fun _ _ h => getElem?_of_prefix hpre h) (.cons hi3 .nil)
      · show fs.length - i4.val < fs.length - i.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hi' : i.val = fs.length := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, not_lt] at this
        omega
      rw [hi'] at hload hjf
      rw [List.take_of_length_le (by omega)] at hjf
      exact ⟨W1, heap1, out, rfl, hext, hw1, hG, ps1, hps1, h1, hload, js, hjs, hjf⟩
  · exact hI

/-- **`World::swap_places`**: the ids of the places of a set renamed, in order, none dropped; the
world grows (`Grown`) and stays a world of the model with more places, within two `stepF` of the
load a place. -/
theorem swap_places_spec {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb)
    (hinc : Incomparable Ra Rb) {set : eval.query.table.IdSet} {fs : List Nat} {πs : List Place}
    (hset : IdSetRep set fs) (hrel : List.Forall₂ (fun i π => ps[i]? = some π) fs πs)
    (hroom : (stepF g)^[2 * fs.length] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_places W heap s set ⦃ q =>
      HeapExtends heap q.2.2 ∧ WfHeap nodes q.2.2 ∧ Grown W q.2.1 ∧
      ∃ ps', ps <+: ps' ∧ WorldRep nodes q.2.2 q.2.1 w wid ps' T ∧
        load q.2.1 q.2.2 ps' ≤ (stepF g)^[2 * fs.length] (load W heap ps) ∧
        ∃ js, IdSetRep q.1 js ∧
          List.Forall₂ (fun j π => ps'[j]? = some π) js (πs.map (rP (swapK Ra Rb))) ⦄ := by
  unfold eval.query.world.World.swap_places
  refine spec_bind idSet_new_spec ?_
  intro out hout
  refine spec_bind (swap_places_loop_spec hg hK hwe h ha hb hinc hset hrel hroom W heap out 0#usize
    ⟨by simp, heapExtends_refl _, hw, grown_refl W, ps, List.prefix_refl _, h, by simp, [], hout,
      by simp⟩) ?_
  rintro y ⟨W', heap', out', rfl, he, hw', hG, ps', hps', h', hl, js, hjs, hjf⟩
  exact (spec_ok _).mpr ⟨he, hw', hG, ps', hps', h', hl, js, hjs, hjf⟩

/-! ## Records -/

/-- The steps of `swap_record`: one a cell (`ARep.size` those of the rep), two a place. -/
def recSize (a : ARec) : Nat :=
  a.rep.size + a.elems.length + 2 * a.families.length + 2 * a.reads.length

/-- The bound of a call after the bound of the calls before it. -/
theorem iterate_after {f : Nat → Nat} (hf : Grows f) {L x m n k : Nat} (hx : x ≤ f^[n] L)
    (hk : m + n ≤ k) : f^[m] x ≤ f^[k] L :=
  calc f^[m] x ≤ f^[m] (f^[n] L) := iterate_mono hf m hx
    _ = f^[m + n] L := (Function.iterate_add_apply f m n L).symm
    _ ≤ f^[k] L := iterate_le_iterate hf hk L

/-- **`World::swap_parts`**: the three sets of values renamed; only the renamer changes. -/
theorem swap_parts_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {p : eval.query.table.Parts} {q : AParts} (hp : PartsRep nodes heap p q)
    (hroom : (stepF g)^[q.size] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_parts W heap s p ⦃ y =>
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧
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
  rintro ⟨is1, W1, heap1⟩ ⟨he1, hw1, hW1, hr1, hl1, js1, hjs1, hjf1⟩
  dsimp only at he1 hw1 hW1 hr1 hl1 hjs1 hjf1
  obtain ⟨r1, rfl⟩ : ∃ r, W1 = { W with renamer := r } := ⟨_, hW1⟩
  have hR1 := iterate_after hS hl1 (m := is.length)
    (show is.length + ls.length ≤ q.size by omega)
  refine spec_bind (swap_ids_spec (instK nodes) hg hK hwe (ps := ps) hw1 hr1
    (heapExtends_path he1 ha) (heapExtends_path he1 hb) hinc h3
    (h4.imp fun _ _ h => (instK nodes).mono he1 h) (by omega)) ?_
  rintro ⟨is2, W2, heap2⟩ ⟨he2, hw2, hW2, hr2, hl2, js2, hjs2, hjf2⟩
  dsimp only at he2 hw2 hW2 hr2 hl2 hjs2 hjf2
  obtain ⟨r2, rfl⟩ : ∃ r, W2 = { W with renamer := r } := ⟨_, hW2⟩
  have hl2' := hl2.trans (iterate_after hS hl1 (m := is.length) le_rfl)
  have hR2 := iterate_after hS hl2' (m := os.length)
    (show os.length + (is.length + ls.length) ≤ q.size by omega)
  have he12 := heapExtends_trans he1 he2
  refine spec_bind (swap_ids_spec (valK nodes) hg hK hwe (ps := ps) hw2 hr2
    (heapExtends_path he12 ha) (heapExtends_path he12 hb) hinc h5
    (h6.imp fun _ _ h => (valK nodes).mono he12 h) (by omega)) ?_
  rintro ⟨is3, W3, heap3⟩ ⟨he3, hw3, hW3, hr3, hl3, js3, hjs3, hjf3⟩
  dsimp only at he3 hw3 hW3 hr3 hl3 hjs3 hjf3
  obtain ⟨r3, rfl⟩ : ∃ r, W3 = { W with renamer := r } := ⟨_, hW3⟩
  have hl3' := hl3.trans (iterate_after hS hl2' (m := os.length) le_rfl)
  have hl3'' := hl3'.trans (iterate_le_iterate hS
    (show os.length + (is.length + ls.length) ≤ q.size by omega) _)
  refine (spec_ok _).mpr ⟨heapExtends_trans he12 he3, hw3, r3, rfl, hr3, hl3'', ?_⟩
  exact ⟨⟨js1, hjs1, hjf1.imp fun _ _ h => (valK nodes).mono (heapExtends_trans he2 he3) h⟩,
    ⟨js2, hjs2, hjf2.imp fun _ _ h => (instK nodes).mono he3 h⟩, ⟨js3, hjs3, hjf3⟩⟩

/-- **`World::swap_rep`**: the parts of a rep renamed; a rigid value stays. -/
theorem swap_rep_spec {nodes : List ir.program.Node} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hr : RenamerRep nodes heap W.renamer) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb)
    {rp : eval.query.table.Rep} {a : ARep} (hp : RepRep nodes heap rp a)
    (hroom : (stepF g)^[a.size] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_rep W heap s rp ⦃ y =>
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧
      ∃ r, y.2.1 = { W with renamer := r } ∧ RenamerRep nodes y.2.2 r ∧
        load y.2.1 y.2.2 ps ≤ (stepF g)^[a.size] (load W heap ps) ∧
        RepRep nodes y.2.2 y.1 (renRep (swapK Ra Rb) a) ⦄ := by
  unfold eval.query.world.World.swap_rep
  cases rp <;> cases a <;> simp only [RepRep] at hp
  · refine spec_bind (swap_parts_spec hg hK hwe hw hr ha hb hinc hp hroom) ?_
    rintro ⟨p1, W1, heap1⟩ ⟨he, hw1, r, hW, hr1, hl, hp1⟩
    exact (spec_ok _).mpr ⟨he, hw1, r, hW, hr1, hl, hp1⟩
  · exact (spec_ok _).mpr ⟨heapExtends_refl _, hw, W.renamer, rfl, hr, le_rfl, hp⟩
  · obtain ⟨rfl, hp⟩ := hp
    refine spec_bind (swap_parts_spec hg hK hwe hw hr ha hb hinc hp hroom) ?_
    rintro ⟨p1, W1, heap1⟩ ⟨he, hw1, r, hW, hr1, hl, hp1⟩
    exact (spec_ok _).mpr ⟨he, hw1, r, hW, hr1, hl, rfl, hp1⟩

/-- **`World::swap_record`**: a record renamed by a swap (`renRec`); the world grows (`Grown`) and
stays a world of the model with more places, within `recSize` steps of the load. -/
theorem swap_record_spec {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb)
    (hinc : Incomparable Ra Rb) {r : eval.query.table.Record} {a : ARec}
    (hrec : RecordRep nodes heap ps r a)
    (hroom : (stepF g)^[recSize a] (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.swap_record W heap s r ⦃ y =>
      HeapExtends heap y.2.2 ∧ WfHeap nodes y.2.2 ∧ Grown W y.2.1 ∧
      ∃ ps', ps <+: ps' ∧ WorldRep nodes y.2.2 y.2.1 w wid ps' T ∧
        load y.2.1 y.2.2 ps' ≤ (stepF g)^[recSize a] (load W heap ps) ∧
        RecordRep nodes y.2.2 ps' y.1 (renRec (swapK Ra Rb) a) ⦄ := by
  have hS := grows_stepF hg
  obtain ⟨hrp, ⟨ts, h1, h2⟩, ⟨fs, h3, h4⟩, ⟨rs, h5, h6⟩, hgl⟩ := hrec
  have e2 := h2.length_eq
  have e4 := h4.length_eq
  have e6 := h6.length_eq
  have hP : recSize a =
      a.rep.size + a.elems.length + 2 * a.families.length + 2 * a.reads.length := rfl
  have hL0 : load W heap ps ≤ (stepF g)^[0] (load W heap ps) := le_rfl
  have hR0 := iterate_after hS hL0 (m := a.rep.size)
    (show a.rep.size + 0 ≤ recSize a by omega)
  unfold eval.query.world.World.swap_record
  refine spec_bind (swap_rep_spec hg hK hwe (ps := ps) hw h.renamer ha hb hinc hrp (by omega)) ?_
  rintro ⟨rep1, W1, heap1⟩ ⟨he1, hw1, r1, hW1, hr1, hl1, hrp1⟩
  dsimp only at he1 hw1 hW1 hr1 hl1 hrp1
  subst hW1
  have hR1 := iterate_after hS hl1 (m := ts.length)
    (show ts.length + a.rep.size ≤ recSize a by omega)
  refine spec_bind (swap_ids_spec (thunkK nodes) hg hK hwe (ps := ps) hw1 hr1
    (heapExtends_path he1 ha) (heapExtends_path he1 hb) hinc h1
    (h2.imp fun _ _ h => (thunkK nodes).mono he1 h) (by omega)) ?_
  rintro ⟨is1, W2, heap2⟩ ⟨he2, hw2, hW2, hr2, hl2, js1, hjs1, hjf1⟩
  dsimp only at he2 hw2 hW2 hr2 hl2 hjs1 hjf1
  obtain ⟨r2, rfl⟩ : ∃ r, W2 = { W with renamer := r } := ⟨_, hW2⟩
  have hl2' := hl2.trans (iterate_after hS hl1 (m := ts.length) le_rfl)
  have he12 := heapExtends_trans he1 he2
  have h2W := worldRep_renamer (worldRep_mono he12 h) hr2
  have hR2 := iterate_after hS hl2' (m := 2 * fs.length)
    (show 2 * fs.length + (ts.length + a.rep.size) ≤ recSize a by omega)
  refine spec_bind (swap_places_spec hg hK hwe hw2 h2W (heapExtends_path he12 ha)
    (heapExtends_path he12 hb) hinc h3 h4 (le_trans (Nat.add_le_add_right hR2 2) hroom)) ?_
  rintro ⟨is2, W3, heap3⟩ ⟨he3, hw3, hG3, ps3, hps3, h3W, hl3, js2, hjs2, hjf2⟩
  dsimp only at he3 hw3 hG3 hps3 h3W hl3 hjs2 hjf2
  have hl3' := hl3.trans (iterate_after hS hl2' (m := 2 * fs.length) le_rfl)
  have he13 := heapExtends_trans he12 he3
  have hR3 := iterate_after hS hl3' (m := 2 * rs.length)
    (show 2 * rs.length + (2 * fs.length + (ts.length + a.rep.size)) ≤ recSize a by omega)
  refine spec_bind (swap_places_spec hg hK hwe hw3 h3W (heapExtends_path he13 ha)
    (heapExtends_path he13 hb) hinc h5 (h6.imp fun _ _ h => getElem?_of_prefix hps3 h)
    (by omega)) ?_
  rintro ⟨is3, W4, heap4⟩ ⟨he4, hw4, hG4, ps4, hps4, h4W, hl4, js3, hjs3, hjf3⟩
  dsimp only at he4 hw4 hG4 hps4 h4W hl4 hjs3 hjf3
  have hl4' := hl4.trans ((iterate_after hS hl3' (m := 2 * rs.length) le_rfl).trans
    (iterate_le_iterate hS
      (show 2 * rs.length + (2 * fs.length + (ts.length + a.rep.size)) ≤ recSize a by omega) _))
  refine (spec_ok _).mpr ⟨heapExtends_trans he13 he4, hw4,
    grown_trans (grown_renamer W r2) (grown_trans hG3 hG4), ps4, hps3.trans hps4, h4W, hl4', ?_⟩
  exact ⟨repRep_mono (heapExtends_trans (heapExtends_trans he2 he3) he4) hrp1,
    ⟨js1, hjs1, hjf1.imp fun _ _ h => (thunkK nodes).mono (heapExtends_trans he3 he4) h⟩,
    ⟨js2, hjs2, hjf2.imp fun _ _ h => getElem?_of_prefix hps4 h⟩, ⟨js3, hjs3, hjf3⟩, hgl⟩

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

/-- The state of the loop of `materialize` with `k` swaps left: the record of the canonical place
with the swaps from `k` on undone. -/
def MatInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T : List Key)
    (ks : List (Key × Key)) (a0 : ARec)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.Record × Usize) : Prop :=
  q.2.2.2.val ≤ ks.length ∧ HeapExtends heap0 q.2.1 ∧ WfHeap nodes q.2.1 ∧ Grown W0 q.1 ∧
    ∃ ps, ps0 <+: ps ∧ WorldRep nodes q.2.1 q.1 w wid ps T ∧
      load q.1 q.2.1 ps ≤ (stepF g)^[(ks.length - q.2.2.2.val) * recSize a0] (load W0 heap0 ps0) ∧
      RecordRep nodes q.2.1 ps q.2.2.1 (Ren.materialize (ks.drop q.2.2.2.val) a0)

/-- **The loop of `materialize`**: the swaps of the place undone on the record, last swap first. -/
theorem materialize_loop_spec {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T : List Key}
    {id : Usize} {v : alloc.vec.Vec eval.query.canon.Swap} (hv : W0.swaps.val[id.val]? = some v)
    {ks : List (Key × Key)} (hks : SwapsRep heap0 v.val ks)
    (hinc : ∀ s ∈ ks, Incomparable s.1 s.2) {a0 : ARec}
    (hroom : (stepF g)^[ks.length * recSize a0] (load W0 heap0 ps0) + 2 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (r : eval.query.table.Record) (k : Usize)
    (hI : MatInv nodes w wid g W0 heap0 ps0 T ks a0 (W, heap, r, k)) :
    eval.query.world.World.materialize_loop W heap id r k ⦃ y =>
      ∃ W' heap' r', y = tup W' (heap', r') ∧ HeapExtends heap0 heap' ∧ WfHeap nodes heap' ∧
        Grown W0 W' ∧ ∃ ps, ps0 <+: ps ∧ WorldRep nodes heap' W' w wid ps T ∧
        load W' heap' ps ≤ (stepF g)^[ks.length * recSize a0] (load W0 heap0 ps0) ∧
        RecordRep nodes heap' ps r' (Ren.materialize ks a0) ⦄ := by
  have hS := grows_stepF hg
  have hvl : v.val.length = ks.length := hks.length_eq
  unfold eval.query.world.World.materialize_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.Record ×
      Usize => q.2.2.2.val)
    (inv := MatInv nodes w wid g W0 heap0 ps0 T ks a0)
  · rintro ⟨W1, heap1, r1, k1⟩ ⟨hk, hext, hw1, hG, ps1, hps1, h1, hload, hrec⟩
    dsimp only at hk hext hw1 hG hps1 h1 hload hrec ⊢
    unfold eval.query.world.World.materialize_loop.body
    by_cases hpos : k1 > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hpos' : 0 < k1.val := by simpa using hpos
      obtain ⟨k2, hk2, hk2v⟩ := usize_sub_ok (x := k1) (y := 1#usize) (by simp; omega)
      have hk2' : k2.val = k1.val - 1 := by simpa using hk2v
      simp only [hk2, bind_ok]
      have hv1 : W1.swaps.val[id.val]? = some v := by
        obtain ⟨t, c, s, f, wt, a, rr, rfl, -, hs, -⟩ := hG
        exact getElem?_of_prefix hs hv
      rw [vec_index_ok hv1, bind_ok]
      have hkl : k2.val < ks.length := by omega
      obtain ⟨sw, kk, hsw, hkk, hp⟩ := forall₂_getElem?_both hks (show k2.val < v.val.length by omega)
      rw [vec_index_ok hsw, bind_ok]
      have hkk' : kk = ks[k2.val] := by
        rw [List.getElem?_eq_getElem hkl] at hkk
        exact (Option.some.inj hkk).symm
      subst hkk'
      have hc : Incomparable ks[k2.val].1 ks[k2.val].2 := hinc _ (List.getElem_mem hkl)
      have hsz : recSize (Ren.materialize (ks.drop k1.val) a0) = recSize a0 :=
        recSize_materialize _ _
      have hR := iterate_after hS hload (m := recSize a0)
        (show recSize a0 + (ks.length - k1.val) * recSize a0 ≤ ks.length * recSize a0 by
          have : recSize a0 + (ks.length - k1.val) * recSize a0 =
              (ks.length - k1.val + 1) * recSize a0 := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega))
      refine spec_bind (swap_record_spec hg hK hwe hw1 h1 (heapExtends_path hext hp.1)
        (heapExtends_path hext hp.2) hc hrec (by rw [hsz]; omega)) ?_
      rintro ⟨r2, W2, heap2⟩ ⟨he2, hw2, hG2, ps2, hps2, h2, hl2, hrec2⟩
      dsimp only at he2 hw2 hG2 hps2 h2 hl2 hrec2
      refine (spec_ok _).mpr ⟨⟨show k2.val ≤ ks.length by omega, heapExtends_trans hext he2, hw2,
        grown_trans hG hG2, ps2, hps1.trans hps2, h2, ?_, ?_⟩, ?_⟩
      · rw [hsz] at hl2
        refine hl2.trans ((iterate_after hS hload (m := recSize a0) le_rfl).trans ?_)
        rw [hk2']
        apply le_of_eq
        congr 1
        have : ks.length - (k1.val - 1) = ks.length - k1.val + 1 := by omega
        rw [this]
        ring
      · rw [materialize_drop hkl, show k2.val + 1 = k1.val by omega]
        exact hrec2
      · show k2.val < k1.val
        omega
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hk0 : k1.val = 0 := by
        have : ¬ 0 < k1.val := fun h => hpos (by simpa using h)
        omega
      rw [hk0] at hload hrec
      simp only [Nat.sub_zero, List.drop_zero] at hload hrec
      exact ⟨W1, heap1, r1, rfl, hext, hw1, hG, ps1, hps1, h1, hload, hrec⟩
  · exact hI

theorem iterate_three {g : Nat → Nat} (L : Nat) : 8 * L ≤ (stepF g)^[3] L := by
  have a1 := stepF_ge g L
  have a2 := stepF_ge g (stepF g L)
  have a3 := stepF_ge g (stepF g (stepF g L))
  show 8 * L ≤ stepF g (stepF g (stepF g L))
  omega

/-- **`World::materialize`**: the record of a decided place, from the finished record of its
canonical place with its swaps undone, last swap first, is exact for the place
(`Ren.materialize_rep`); the place is finished. -/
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
      HeapExtends heap q.2 ∧ WfHeap nodes q.2 ∧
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
  unfold eval.query.world.World.materialize
  refine spec_bind (placeTable_record_spec h.table hcl) ?_
  intro r hr
  obtain ⟨a0, hra, har⟩ := h.finished c.val π' r hπ' hfc hr
  obtain ⟨hsz, hsz'⟩ := recSize_le hra
  have hL : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  have h3 := iterate_three (g := g) (load W heap ps)
  have hbig : (stepF g)^[3] (load W heap ps) ≤
      (stepF g)^[v.val.length * (4 * load W heap ps) + 3] (load W heap ps) :=
    iterate_le_iterate hS (by omega) _
  refine spec_bind (record_copy_spec hra (by omega)) ?_
  intro r1 hr1
  rw [vec_index_ok hv, bind_ok]
  have hinc : ∀ s ∈ ks, Incomparable s.1 s.2 := fun s hs => by
    obtain ⟨dd, hcl'⟩ := swapsOk_class hok s hs
    exact Ren.incomparable hcl'
  have hkR : ks.length * recSize a0 ≤ v.val.length * (4 * load W heap ps) + 3 := by
    rw [hvl]
    have := Nat.mul_le_mul_left ks.length (show recSize a0 ≤ 4 * load W heap ps by omega)
    omega
  have hloop := iterate_le_iterate hS hkR (load W heap ps)
  have hn : (alloc.vec.Vec.len v).val = ks.length := by
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; exact hvl
  refine spec_bind (materialize_loop_spec hg hK hwe (T := T) (w := w) (wid := wid) (a0 := a0) hv
    hks hinc
    (by omega) W heap r1 (alloc.vec.Vec.len v)
    ⟨by rw [hn], heapExtends_refl _, hw, grown_refl W, ps, List.prefix_refl _, h,
      by rw [hn, Nat.sub_self, Nat.zero_mul]; exact le_rfl,
      by rw [hn, List.drop_length]; exact hr1⟩) ?_
  rintro y ⟨W', heap', r', rfl, he, hw', hG, ps', hps', h', hl', hrec'⟩
  have hidl' : id.val < ps'.length := by have := hps'.length_le; omega
  have hπ1 : ps'[id.val]? = some π := getElem?_of_prefix hps' hπ
  refine spec_bind (placeTable_set_spec h'.table hidl' r') ?_
  rintro t ⟨ht, htp, hti, htr⟩
  have hfl : id.val < W'.finished.val.length := by rw [h'.finishedLen]; exact hidl'
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hfl), bind_ok]
  refine (spec_ok _).mpr ?_
  have hrl : id.val < W'.table.records.val.length := by rw [h'.table.2.2.1]; exact hidl'
  have htid : t.records.val[id.val]? = some r' := by
    rw [htr, List.getElem?_set_self hrl]
  have hfin : (alloc.vec.Vec.set W'.finished id true).val[id.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfl]
  refine ⟨he, hw', ⟨W', t, hG, rfl, htp, hti, ?_⟩, ps', hps', ?_, hl'.trans hloop, hfin⟩
  · exact ⟨r', htr⟩
  · refine ⟨h'.kind, ht, h'.canonLen, h'.swapsLen, ?_, h'.waitingLen, h'.askedLen, h'.undecided,
      h'.canon, ?_, h'.classes, h'.reached, h'.renamer, h'.swapsLe⟩
    · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h'.finishedLen
    · intro i π0 r0 hπ0 hfi hri
      by_cases hi : i = id.val
      · subst hi
        rw [hπ1] at hπ0
        cases hπ0
        rw [htid] at hri
        cases hri
        refine ⟨Ren.materialize ks a0, hrec', ?_⟩
        exact Ren.materialize_rep E.hyp E.openKey ks π hok (by rw [hcan]; exact har)
      · have hfi' : W'.finished.val[i]? = some true := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
          exact hfi
        have hri' : W'.table.records.val[i]? = some r0 := by
          rw [htr, List.getElem?_set_ne (Ne.symm hi)] at hri
          exact hri
        exact h'.finished i π0 r0 hπ0 hfi' hri'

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
The swaps of the place are at most its path (`WorldRep.swapsLe`), so fewer than the load. -/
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
        rintro ⟨W2, heap2⟩ ⟨he2, hw2, -, ps2, hps2, h2, hl2, hf2⟩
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
