module
public import Proofs.Heap.InternLight
public import Proofs.Heap.InternSlots
public import Proofs.Table.Slots

/-! `Heap::intern` of a draft in a well formed heap (`heap_intern_spec`): the id of the cell that is
the draft, an old one when there is one (the heap is then unchanged), or a new cell at the end, in a
heap that stays well formed (`WfHeap`), its sizes too (`HeapSized`, from `intern_slots_spec`).
`Heap::new` is the heap of the empty key (`heap_new_spec`). What the id stands for is what the
draft stands for (`valueRep_iff_view` and the others of `Proofs/Heap/Draft.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link Lemma.Bytes

/-- `intern_inv_spec`, and a heap whose vectors are no longer than its contents need stays so
(`HeapSized.intern`). -/
theorem intern_inv_sized_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (d : eval.heap.Draft) (hw : HeapInv nodes heap)
    (he : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hd : DraftValid heap d)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hr : DraftInRange nodes.length d)
    (hfit : DraftFits d) :
    eval.heap.Heap.intern heap d ⦃ r => InternOk nodes heap d r ∧
      (HeapSized heap → HeapSized r.2) ⦄ := by
  obtain ⟨r, hr1, hok⟩ := spec_imp_exists (intern_inv_spec heap d hw he hroom hd hp hr hfit)
  obtain ⟨r2, hr2, hsz⟩ := spec_imp_exists (intern_slots_spec heap d hw.index hw.few hroom hfit)
  obtain rfl := Result.ok_injective (hr1.symm.trans hr2)
  rw [hr1, spec_ok]
  exact ⟨hok, fun hs => hs.intern hsz⟩

/-- THE MAIN SPEC of `Heap::intern`: the id of a cell that is the draft, in a well formed extension
of the heap with at most one more cell, which is the heap itself when a cell of it is the draft and
otherwise has the new cell at its end. -/
theorem heap_intern_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (d : eval.heap.Draft) (hw : WfHeap nodes heap) (hwe : NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hd : DraftValid heap d)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hr : DraftInRange nodes.length d)
    (hk : KeysFit d) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      (∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = ok d) ∧
      ((∃ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c ∧
        eval.heap.view heap c = ok d) → heap' = heap) ∧
      (heap' = heap ∨ ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) := by
  obtain ⟨r, hr', hok⟩ := spec_imp_exists (intern_inv_spec heap d hw.inv (fun h => (hwe h).2.1) hroom hd hp hr
    (draftFits_of hd hk))
  obtain ⟨hext, hinv, hlen, hcell, hsame, hcase, hlk, hlo⟩ := hok
  obtain ⟨r2, hr2, hsz⟩ := spec_imp_exists (intern_slots_spec heap d hw.inv.index hw.inv.few hroom
    (draftFits_of hd hk))
  have e2 : r2 = r := (Result.ok_injective (hr'.symm.trans hr2)).symm
  subst e2
  have hnew : ∀ (i : Nat) (r' v : eval.heap.Span), r2.2.cells.val[i]? = some (.Keyed r' v) →
      heap.cells.val[i]? = some (.Keyed r' v) := by
    intro i r' v hi
    rcases hcase with e | ⟨c, hcells, hid⟩
    · rw [e] at hi; exact hi
    · rw [hcells] at hi
      by_cases hl : i < heap.cells.val.length
      · rwa [List.getElem?_append_left hl] at hi
      · exfalso
        have hi' : i = heap.cells.val.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this; omega
        subst hi'
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi
        obtain ⟨c', hc', hv⟩ := hcell
        rw [hcells, hid] at hc'
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        have hdv := (view_eq_ok_iff _ _ _).mp hv
        cases d <;> simp only [CellDraft] at hdv
        exact hk
  refine ⟨r2.1, r2.2, by rw [hr'], hext,
    WfHeap.mk (hext.cell hw.pathEnd) hinv (lookupsAgree_extend hw.lookups hext hlk hlo hnew)
      (hw.sized.intern hsz), hlen, hcell, hsame, hcase⟩

/-- A heap that `Heap::intern` extends by the cell of a small draft stays small. -/
theorem cellsSmall_intern {heap heap' : eval.heap.Heap} {id : Usize} {d : eval.heap.Draft}
    (hs : CellsSmall heap) (hd : DraftSmall heap.cells.val.length d)
    (hcell : ∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = ok d)
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) :
    CellsSmall heap' := by
  rcases hcase with rfl | ⟨c, hcells, hid⟩
  · exact hs
  · obtain ⟨c', hc', hv⟩ := hcell
    rw [hcells, hid] at hc'
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hc'
    subst hc'
    exact cellsSmall_push hs hcells hv hd

/-! ## The violation of sources -/

/-- Distinct numbers below `n` are at most `n`. -/
theorem nodup_length_le_of_lt {l : List Nat} {n : Nat} (hnd : l.Nodup) (hl : ∀ j ∈ l, j < n) :
    l.length ≤ n := by
  have hsub : l.Subperm (List.range n) :=
    hnd.subperm (fun j hj => List.mem_range.mpr (hl j hj))
  simpa using hsub.length_le

/-- `Heap::intern` of `Draft::Violation` of distinct ids of cells that stand for sources: the id of a
violation cell of those sources (`SourcesRep`), in a well formed extension of the heap with at most
one more cell, which is the heap itself when a cell of it is a violation of those sources. -/
theorem intern_violation_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (sl : Slice Usize) {ss : List Source} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hs : List.Forall₂ (SourceRep nodes heap) (sl.val.map (·.val)) ss)
    (hnd : (sl.val.map (·.val)).Nodup) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.heap.Heap.intern heap (.Violation sl) = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      SourcesRep nodes heap' id.val ss ∧
      (CellsSmall heap → CellsSmall heap') ∧
      ((∃ i, SourcesRep nodes heap i ss) → heap' = heap) := by
  have hp : ∀ j ∈ draftParts (.Violation sl), j < heap.cells.val.length := by
    have hall : ∀ {a : List Nat} {b : List Source}, List.Forall₂ (SourceRep nodes heap) a b →
        ∀ j ∈ a, j < heap.cells.val.length := by
      intro a b h
      induction h with
      | nil => intro j hj; simp at hj
      | cons h1 _ ih =>
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h1.lt
        · exact ih j hj
    intro j hj
    simp only [draftParts] at hj
    exact hall hs j hj
  obtain ⟨id, heap', hi, hext, hwf, hlen, hcell, hsame, hcase⟩ :=
    heap_intern_spec (nodes := nodes) heap (.Violation sl) hw (fun h => h.elim) hroom trivial hp
      trivial trivial
  refine ⟨id, heap', hi, hext, hwf, hlen, ?_, fun hsm => cellsSmall_intern (d := .Violation sl) hsm
    (show sl.val.length ≤ heap.cells.val.length by
      simpa using nodup_length_le_of_lt hnd (by simpa [draftParts] using hp)) hcell hcase,
    ?_⟩
  · obtain ⟨c, hc, hv⟩ := hcell
    exact (sourcesRep_iff_view hc hv).mpr (hs.imp fun _ _ h => heapExtends_source hext h)
  · rintro ⟨i, hsi⟩
    obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[i]? = some c := ⟨_, List.getElem?_eq_getElem hsi.lt⟩
    obtain ⟨d, hv⟩ := hw.inv.index.view hc
    have hu := hw.inv.uniqBelow (heapExtends_refl heap)
    have hd : SourcesDraftRep nodes heap d ss := (sourcesRep_iff_view hc hv).mp hsi
    have hpd : ∀ j ∈ draftParts d, j < heap.cells.val.length := by
      intro j hj
      rw [← cellParts_view hv] at hj
      have := hw.inv.below i c hc j hj
      have := hsi.lt
      omega
    have e := hu.sources_draft hpd hp hd (show SourcesDraftRep nodes heap (.Violation sl) ss from hs)
    subst e
    exact hsame ⟨i, c, hc, hv⟩

/-! ## `Heap::new` -/

theorem exprRep_nil {i : Nat} {e : Expr} (h : ExprRep [] i e) : False := by
  cases h <;> simp_all

/-- The only operation that can change the argument chunks during an
insertion is placement of the draft. Rehashing and publishing its id
preserve the chunks. -/
theorem intern_args {h : eval.heap.Heap} {d : eval.heap.Draft} {r : Usize × eval.heap.Heap}
    (agree : IndexAgrees h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (call : h.intern d = ok r) :
    r.2 = h ∨ ∃ ix c out, eval.heap.Heap.place {h with index := ix} d = ok (c,out) ∧
      r.2.args = out.args := by
  unfold eval.heap.Heap.intern at call
  obtain ⟨hit,_,call⟩ := (bind_eq_ok ..).mp call
  cases hit with
  | some id => exact Or.inl (congrArg Prod.snd (ok_injective call).symm)
  | none =>
    obtain ⟨n,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨half,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨before,allocated,put⟩ := (bind_eq_ok ..).mp call
    obtain ⟨ix,eq⟩ : ∃ ix, before = {h with index := ix} := by
      split at allocated
      · obtain ⟨w,okGrow,slots,eq,_⟩ := spec_imp_exists (grow_with_slots_spec h agree room)
        exact ⟨_,(ok_injective (allocated.symm.trans okGrow)).trans eq⟩
      · exact ⟨h.index,(ok_injective allocated).symm⟩
    subst before
    unfold eval.heap.Heap.insert_new eval.heap.Heap.publish at put
    obtain ⟨⟨c,out⟩,place,put⟩ := (bind_eq_ok ..).mp put
    refine Or.inr ⟨ix,c,out,place,?_⟩
    simp only [uncurry] at put
    obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp put
    obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp put
    obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp put
    obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp put
    obtain ⟨_,_,put⟩ := (bind_eq_ok ..).mp put
    obtain ⟨⟨_,_⟩,_,put⟩ := (bind_eq_ok ..).mp put
    rw [← ok_injective put]

/-- `Heap::new` is the heap of the empty key alone, well formed for every table of the program. -/
theorem heap_new_spec : ∃ heap : eval.heap.Heap, eval.heap.Heap.new = ok heap ∧
    heap.cells.val = [.PathEnd] ∧ PathRep heap 0 [] ∧
    heap.args.val = [] ∧ heap.index.slots.val.length = 16 ∧
    ∀ nodes : List ir.program.Node, WfHeap nodes heap := by
  unfold eval.heap.Heap.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok]
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨kt2, hkt2, -, -, hkts⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  obtain rfl := Result.ok_injective (hkt.symm.trans hkt2)
  rw [hkt, bind_ok]
  unfold eval.heap.Heap.initial
  generalize he0 : ({ cells := alloc.vec.Vec.new eval.heap.Cell,
                       ids := alloc.vec.Vec.new (alloc.vec.Vec Usize),
                       words := alloc.vec.Vec.new (alloc.vec.Vec U32),
                       dims := alloc.vec.Vec.new (alloc.vec.Vec (Usize × I64)),
                       rows := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Row),
                       args := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Arg),
                       enclosings := alloc.vec.Vec.new (alloc.vec.Vec eval.heap.Enclosing),
                       types := alloc.vec.Vec.new ir.syntax.Ty, index := { slots := sl },
                       lookups := alloc.vec.Vec.new eval.keyed.KeyedIndex,
                       lookup_of := kt } :
    eval.heap.Heap) = e0
  have hc0 : e0.cells.val = [] := by rw [← he0]; rfl
  have hinv0 : HeapInv [] e0 := by
    have none : ∀ (i : Nat) (c : eval.heap.Cell), e0.cells.val[i]? = some c → False := by
      intro i c h; rw [hc0] at h; simp at h
    have hlt0 : ∀ i : Nat, i < e0.cells.val.length → False := by
      intro i h; rw [hc0] at h; simp at h
    refine ⟨fun i c h => (none i c h).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i _ _ a _ => (hlt0 i a.lt).elim,
      fun i _ _ a _ => (hlt0 i a.lt).elim, fun i c h => (none i c h).elim, fun i c h => (none i c h).elim,
      ⟨?_, ?_, ?_, fun i c h => (none i c h).elim⟩, ?_, fun i _ c _ h => (none i c h).elim⟩
    · rw [hc0, ← he0]; show 0 < sl.val.length; rw [hslv]; simp
    · intro k x hk
      rw [← he0] at hk
      have hk' : sl.val[k]? = some x := hk
      rw [hslv, List.getElem?_replicate] at hk'
      split at hk' <;> simp at hk'
      subst hk'
      simp
    · intro k k' x hk _ hx0
      rw [← he0] at hk
      have hk' : sl.val[k]? = some x := hk
      rw [hslv, List.getElem?_replicate] at hk'
      split at hk' <;> simp at hk'
      subst hk'
      simp at hx0
    · rw [← he0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alloc.vec.Vec.new]
  have hs0 : HeapSized e0 := by
    have hn : ∀ {α : Type} (cells : List eval.heap.Cell) (lens : eval.heap.Cell → List Nat),
        ChunksSized (alloc.vec.Vec.new (alloc.vec.Vec α)).val cells lens := by
      intro α cells lens w hw
      simp [alloc.vec.Vec.new] at hw
    rw [← he0]
    refine ⟨?_, ?_, fun L hL => by simp [alloc.vec.Vec.new] at hL, hn _ _, hn _ _, hn _ _, hn _ _,
      hn _ _, hn _ _⟩
    · show sl.val.length ≤ _
      rw [hslv]; simp
    · show kt.slots.val.length ≤ _
      rw [hkts]; omega
  obtain ⟨r, hr, hok⟩ := spec_imp_exists (intern_inv_sized_spec (nodes := []) e0 .PathEnd hinv0
    (fun _ _ _ _ a _ => (exprRep_nil a).elim) (by rw [hc0]; have := chunk_le_max; simp; omega)
    trivial (by simp [draftParts]) trivial trivial)
  obtain ⟨⟨-, hinv, -, ⟨c, hc, hv⟩, -, hcase, hlk, hlo⟩, hsz⟩ := hok
  have hs1 := hsz hs0
  have hcells : r.2.cells.val = [.PathEnd] := by
    rcases hcase with e | ⟨c', hcells, hid⟩
    · rw [e, hc0] at hc; simp at hc
    · rw [hcells, hc0] at hc ⊢
      rw [hid, hc0] at hc
      simp only [List.nil_append, List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      have hd := (view_eq_ok_iff _ _ _).mp hv
      cases c' <;> simp only [CellDraft] at hd
      rfl
  have space : e0.cells.val.length + 2 ≤ Usize.max := by rw [hc0]; scalar_tac
  have empty : r.2.args = e0.args := by
    rcases intern_args hinv0.index space hr with same | ⟨ix,cell,out,place,eq⟩
    · rw [same]
    simp only [eval.heap.Heap.place,ok.injEq,Prod.mk.injEq] at place
    rw [eq,← place.2]
  have slots : e0.index.slots.val.length = 16 := by
    rw [← he0]
    change sl.val.length = 16
    rw [hslv]
    simp
  have sized : r.2.index.slots.val.length = 16 := by
    obtain ⟨q,call,_,growth,_⟩ := spec_imp_exists
      (intern_slots_spec e0 .PathEnd hinv0.index hinv0.few space trivial)
    obtain rfl := ok_injective (call.symm.trans hr)
    rcases growth with same | ⟨_,keep⟩ | ⟨large,_⟩
    · rw [same,slots]
    · rw [keep,slots]
    · simp [hc0,slots] at large
  refine ⟨r.2, by rw [hr, bind_ok]; obtain ⟨_, _⟩ := r; rfl, hcells,
    PathRep.nil (by rw [hcells]; rfl), by rw [empty,← he0]; rfl, sized, fun nodes => ?_⟩
  have h0 : ∀ i c, r.2.cells.val[i]? = some c → i = 0 ∧ c = .PathEnd := by
    intro i c h
    rw [hcells] at h
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_singleton, Nat.lt_one_iff] at this
    subst this
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  have hl : r.2.cells.val.length = 1 := by rw [hcells]; rfl
  have hla : LookupsAgree r.2 := by
    refine lookupsAgree_empty (by rw [hlk, ← he0]; rfl) (by rw [hlo, ← he0]; exact hkte)
      (by rw [hlo, ← he0]; exact hktw) fun i r v h => ?_
    obtain ⟨-, e⟩ := h0 i _ h
    cases e
  refine ⟨by rw [hcells]; rfl, fun i c h j hj => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_,
    fun i j _ a b => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_, fun i j _ a b => ?_,
    fun i j _ a b => ?_, fun i j _ a b => ?_, fun i c h => ?_, fun i c h => ?_, hinv.index,
    hinv.few,
    fun i j ci cj hi hj _ => by rw [(h0 i ci hi).1, (h0 j cj hj).1], hla, hs1⟩
  · obtain ⟨-, rfl⟩ := h0 i c h
    simp [cellParts] at hj
  all_goals first
    | (have := a.lt; have := b.lt; omega)
    | (obtain ⟨-, rfl⟩ := h0 i c h; trivial)

end Lemma.Link.HeapSpec
