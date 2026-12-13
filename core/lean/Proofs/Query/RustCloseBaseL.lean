module
public import Proofs.Query.RustCloseRecordL
public import Proofs.Query.RustCloseNodeOf
public import Proofs.Query.RoomCountRenCount
public import Proofs.Query.RustCloseInv

/-! Route B, layer 6 (rd-run-20): **the heap of `close` in the ledger**. `close` interns keys
(`path_of`, `zero_to_one`, `path_push`); in the ledger every new cell is an object of the universe
(`U.obj`) or an object charged against the table of roots met (`U.robj T`, rd-run-22), so each
call takes the keys it may intern as such objects (`KeysCover`), and gives a step of the world of
the run (`MStepL`) that changes only the heap. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

/-- **The keys of the prefixes of `k` are objects of the universe or charged against the table
`T`**, but the empty key (the cell `0` of every well formed heap). -/
def KeysCover (U : Univ) (T : List Key) (k : Key) : Prop :=
  ∀ k', k' <+: k → k' ≠ [] → SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.robj T

/-- **The objects of every root of the table `T` are charged against it** (`rootObjs`: the
prefixes of the root, those of its key with positions `0` made `1`, the instance at it), rd-run-21,
against the table rd-run-22. -/
def TabCover (U : Univ) (w : World) (T : List Key) : Prop :=
  ∀ R ∈ T, RoomCount.rootObjs w R ⊆ U.robj T

/-- A cover against a table whose objects charged are charged against another. -/
theorem KeysCover.mono {U : Univ} {T T' : List Key} {k : Key} (h : KeysCover U T k)
    (hs : U.robj T ⊆ U.robj T') : KeysCover U T' k :=
  fun k' hk hne => (h k' hk hne).imp id fun h' => hs h'

/-- Nothing but the empty key is a prefix of the empty key. -/
theorem keysCover_nil {U : Univ} {T : List Key} : KeysCover U T [] := by
  intro k hk hne
  exact absurd (List.eq_nil_of_prefix_nil hk) hne

/-- **The keys of a covered root and of its key with positions `0` made `1`** are covered. -/
theorem keysCover_root {U : Univ} {w : World} {T : List Key} {R : Key}
    (h : RoomCount.rootObjs w R ⊆ U.robj T) :
    KeysCover U T R ∧ KeysCover U T (Demand.zeroToOne R) := by
  obtain ⟨h1, h2, -⟩ := RoomCount.rootObjs_cover (w := w) R
  exact ⟨fun k hk _ => Or.inr (h (h1 k hk)), fun k hk _ => Or.inr (h (h2 k hk))⟩

/-- **The innermost root of a canonical place under a covered table is covered**: the roots of a
canonical place are first met in the table (`done_fixed`). -/
theorem done_cover {U : Univ} {w : World} {T : List Key} (hG : GoodMet w T)
    (hT : TabCover U w T) {ρ π' : Place} (h : Done w T ρ π') (n : Nat)
    (hn : RootAt π'.frame.instance.path n) :
    KeysCover U T (π'.frame.instance.path.take n) ∧
      KeysCover U T (Demand.zeroToOne (π'.frame.instance.path.take n)) := by
  obtain ⟨s, hfx, hr⟩ := done_fixed hG h
  exact keysCover_root (hT _ (List.mem_of_find?_eq_some (hfx n hn (hr n hn))))

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {wid : Bool} {G : List Key → Prop}

theorem closeCells {account W h ps T} (state : MWorldL nodes Λ ctx w wid G W h ps T account) :
    h.cells.val.length ≤ 2^55 := by
  obtain ⟨⟨rs,ob,eg,ledger,-⟩,-⟩ := state.physical.led
  exact cells_budget state.ok.plan
    (ledger_cells ledger.ledger state.wf (Dr := Λ.Dr) {state.ok.fits with})

/-- **A larger heap, its new cells objects of the universe, is a step of the world of the run.** -/
theorem mstepL_heap {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (he : HeapExtends heap heap')
    (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    (hL : ∀ rs ob, LedgerInv nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB W heap ps T rs ob →
      ∃ ob', LedgerInv nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB W heap' ps T rs ob') :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T := by
  obtain ⟨rs, ob, eg, hl, hgh⟩ := hM.led
  obtain ⟨ob', hl'⟩ := hL rs ob hl.ledger
  have hS : WS nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB w wid T rs W heap ps W heap' ps :=
    ⟨⟨he, hw', rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _, worldRep_mono he hl.rep⟩,
      fun _ h => Or.inl h, fun _ _ h => h, ⟨⟨ob', worldLedger_heap hl he hl'⟩,trivial⟩, hcs', .refl, .refl ..⟩
  exact mstepL_of_WS hM hgh hS

/-- **New prefixes of a key of the universe** are a step of the world of the run. -/
theorem mstepL_prefixes {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap') {k : Key}
    (hn : NewPrefixes heap heap' k) (hU : KeysCover Λ.U T k) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T :=
  mstepL_heap hM he hw' hcs' fun _ _ hl => by
    obtain ⟨ks, -, hl'⟩ := ledger_newPrefixesR hl hw' he hn (fun k' hk' hno => by
      by_cases h0 : k' = []
      · subst h0
        exact absurd (PathRep.nil hM.wf.1) (hno 0)
      · exact hU k' hk' h0)
    exact ⟨_, hl'⟩

/-- **New objects of the universe or charged against the table** are a step of the world of the
run. -/
theorem mstepL_newObjsR {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    {X : SObj → Prop} (hn : NewObjs nodes X heap heap')
    (hX : ∀ o, X o → o ∈ Λ.U.obj ∨ o ∈ Λ.U.robj T) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T :=
  mstepL_heap hM he hw' hcs' fun _ _ hl => by
    obtain ⟨os, hnd, hXo, hheld, hnew, hc⟩ := hn
    exact ⟨_, ledger_growR hl he hnd (fun o ho => hX o (hXo o ho)) hheld hnew hc⟩

/-- **New objects of the universe** are a step of the world of the run. -/
theorem mstepL_newObjs {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    {X : SObj → Prop} (hn : NewObjs nodes X heap heap') (hX : ∀ o, X o → o ∈ Λ.U.obj) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T :=
  mstepL_newObjsR hM he hw' hcs' hn fun o ho => Or.inl (hX o ho)

/-- **A step of the world of the run, then a larger heap of the universe**, is a step. -/
theorem MStepL.heap {W W1 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 : List Place} {T T1 : List Key}
    (h : MStepL nodes Λ ctx w wid G W heap ps T W1 heap1 ps1 T1)
    (h2 : MStepL nodes Λ ctx w wid G W1 heap1 ps1 T1 W1 heap2 ps1 T1) :
    MStepL nodes Λ ctx w wid G W heap ps T W1 heap2 ps1 T1 :=
  h.trans h2

/-! ## Interning held keys (rd-run-24)

The keys `supplies` interns at a canonical place are held by the heap once `compute` finished the
place (`GivenHeld`, a clause of `FamInv`). Interning a held key adds no cell: the heap is
hash-consed, so a new cell would stand for a key the heap already holds. -/

/-- The prefixes of a key the heap holds are held. -/
theorem keyHeld_prefix {heap : eval.heap.Heap} {i : Nat} {k : Key} (hp : PathRep heap i k)
    {k' : Key} (hk : k' <+: k) : ∃ j, PathRep heap j k' := by
  obtain ⟨t, rfl⟩ := hk
  obtain ⟨q, hq⟩ := Encode.pathRep_prefixes hp k'.length (by simp)
  exact ⟨q, by simpa using hq⟩

/-- **Interning the prefixes of a held key adds no cells**: each new cell would stand for a prefix
of the key, which the heap before holds at a cell below its length, and a well formed heap has one
cell per key. -/
theorem newPrefixes_held_len {heap heap' : eval.heap.Heap} (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {k : Key} (hn : NewPrefixes heap heap' k)
    (hk : ∃ i, PathRep heap i k) : heap'.cells.val.length = heap.cells.val.length := by
  have hle := he.1.length_le
  by_contra hne
  have hlt : heap.cells.val.length < heap'.cells.val.length := by omega
  obtain ⟨k', hk', hq⟩ := hn heap.cells.val.length _ (le_refl _)
    (List.getElem?_eq_getElem hlt)
  obtain ⟨i, hi⟩ := hk
  obtain ⟨j, hj⟩ := keyHeld_prefix hi hk'
  have e := (wfHeap_iff.mp hw').2.1.path _ _ _ hq (heapExtends_path he hj)
  have := hj.lt
  omega

/-- **Interning held objects adds no cells**: the new objects are objects the heap before did not
hold, so there are none. -/
theorem newObjs_held_len {X : SObj → Prop} {heap heap' : eval.heap.Heap}
    (hn : NewObjs nodes X heap heap') (hX : ∀ o, X o → ∃ i, ObjRep nodes heap i o) :
    heap'.cells.val.length = heap.cells.val.length := by
  obtain ⟨os, -, hXo, -, hnew, hc⟩ := hn
  cases os with
  | nil => simpa using hc
  | cons o os =>
    obtain ⟨i, hi⟩ := hX o (hXo o List.mem_cons_self)
    exact absurd hi (hnew o List.mem_cons_self i)

/-- **A larger heap with no new cell** is a step of the world of the run. -/
theorem mstepL_noCells {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    (hlen : heap'.cells.val.length = heap.cells.val.length) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap' ps T :=
  mstepL_newObjsR hM he hw' hcs' (X := fun _ => False)
    ⟨[], List.nodup_nil, by simp, by simp, by simp, by simp [hlen]⟩ (fun _ h => h.elim)

/-- **`path_of`** of a key of the universe, in the ledger: its path, in a step of the world that
changes only the heap. -/
theorem path_of_specL {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (segs : Slice eval.heap.Seg)
    (k : Key) (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) (hU : KeysCover Λ.U T k) :
    eval.query.canon.path_of heap segs ⦃ r => PathRep r.2 r.1.val k ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
  refine spec_mono (QueryWorld.spec_and (path_of_new_spec heap hM.wf segs k hs hroom)
    (path_of_small_spec heap hM.wf segs k hs hroom)) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp, -, -, hn⟩, -, -, -, -, hsm⟩
  exact ⟨hp, mstepL_prefixes hM he hw' (hsm hM.small) hn hU⟩

/-- **`path_of`** of a key the heap holds, in the ledger: its path, in a step of the world that adds
no cell (rd-run-25: at node `0` of a closure `visit_given` interns the path of the instance of the
place itself). -/
theorem path_of_heldL {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (segs : Slice eval.heap.Seg)
    (k : Key) (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) (hH : ∃ i, PathRep heap i k) :
    eval.query.canon.path_of heap segs ⦃ r => PathRep r.2 r.1.val k ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
  refine spec_mono (QueryWorld.spec_and (path_of_new_spec heap hM.wf segs k hs hroom)
    (path_of_small_spec heap hM.wf segs k hs hroom)) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp, -, -, hn⟩, -, -, -, -, hsm⟩
  exact ⟨hp, mstepL_noCells hM he hw' (hsm hM.small) (newPrefixes_held_len hw' he hn hH)⟩

/-- **`zero_to_one`** of a path whose key with positions `0` made `1` is of the universe, in the
ledger: its path, in a step of the world that changes only the heap. -/
theorem zero_to_one_specL {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (path : Usize) (k : Key)
    (hp : PathRep heap path.val k) (hroom : heap.cells.val.length + k.length < Usize.max)
    (hU : KeysCover Λ.U T (Demand.zeroToOne k)) :
    eval.query.canon.zero_to_one heap path ⦃ r => PathRep r.2 r.1.val (Demand.zeroToOne k) ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
  refine spec_mono (QueryWorld.spec_and (zero_to_one_new_spec heap hM.wf path k hp hroom)
    (zero_to_one_small_spec heap hM.wf path k hp hroom)) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp', -, -, hn⟩, -, -, -, -, hsm⟩
  rw [map_zeroToOne] at hp' hn
  exact ⟨hp', mstepL_prefixes hM he hw' (hsm hM.small) hn hU⟩

/-- **`zero_to_one`** of a path whose key with positions `0` made `1` the heap holds, in the
ledger: its path, in a step of the world that adds no cell. -/
theorem zero_to_one_heldL {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (path : Usize) (k : Key)
    (hp : PathRep heap path.val k) (hroom : heap.cells.val.length + k.length < Usize.max)
    (hH : ∃ i, PathRep heap i (Demand.zeroToOne k)) :
    eval.query.canon.zero_to_one heap path ⦃ r => PathRep r.2 r.1.val (Demand.zeroToOne k) ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
  refine spec_mono (QueryWorld.spec_and (zero_to_one_new_spec heap hM.wf path k hp hroom)
    (zero_to_one_small_spec heap hM.wf path k hp hroom)) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp', -, -, hn⟩, -, -, -, -, hsm⟩
  rw [map_zeroToOne] at hp' hn
  exact ⟨hp', mstepL_noCells hM he hw' (hsm hM.small) (newPrefixes_held_len hw' he hn hH)⟩

end Lemma.Link.QueryClose
