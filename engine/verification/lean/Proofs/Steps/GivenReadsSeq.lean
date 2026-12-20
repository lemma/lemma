module
public import Proofs.Steps.GivenReadsItems

/-! a sequence of readings, each at the heap that the readings before it leave: the
state after `k` of them (`SoundSt`: what the readings are; `CompSt`: what a derivation says of
them), and one step of each. A range reads two ends in turn and a list reads its items in turn. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The cells of the items, each as `w` counts it. -/
def seqCells (w : ReqVal → Nat) (xs : List ReqVal) : Nat := (xs.map w).sum

theorem seqCells_take_succ {w : ReqVal → Nat} {xs : List ReqVal} {k : Nat} {x : ReqVal}
    (hx : xs[k]? = some x) : seqCells w (xs.take (k + 1)) = seqCells w (xs.take k) + w x := by
  simp [seqCells, List.take_add_one, hx]

theorem seqCells_take_le (w : ReqVal → Nat) (xs : List ReqVal) (k : Nat) :
    seqCells w (xs.take k) ≤ seqCells w xs := by
  conv => rhs; rw [← List.take_append_drop k xs]
  simp only [seqCells, List.map_append, List.sum_append]
  omega

theorem sum_take_succ {bs : List Nat} {k b : Nat} (hb : bs[k]? = some b) :
    (bs.take (k + 1)).sum = (bs.take k).sum + b := by
  simp [List.take_add_one, hb]

theorem sum_take_le (bs : List Nat) (k : Nat) : (bs.take k).sum ≤ bs.sum := by
  conv => rhs; rw [← List.take_append_drop k bs]
  simp only [List.sum_append]
  omega

/-- The readings of the items: each, at any heap that extends the heap, is well formed with small
cells and has room for the cells of the item (`w`), as `ReadsSupAtF` says, with the places that it
may read (`bs`). -/
def SeqCall (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (w : ReqVal → Nat) (bs : List Nat)
    (F : Usize → eval.heap.Heap → Result (eval.outcome.Stepped × eval.heap.Heap))
    (ids : List Usize) (xs : List ReqVal) : Prop :=
  ∀ (k : Nat) (u : Usize) (x : ReqVal) (hk : eval.heap.Heap), ids[k]? = some u → xs[k]? = some x →
    ReqValRep ctx.request.values.val heap u.val x → HeapExtends heap hk →
    WfHeap ctx.program.exprs.nodes.val hk → CellsSmall hk → ReadRoom hk (w x) →
    ∃ b, bs[k]? = some b ∧ ReadsSupAtF ctx hk c es Φ I l Tm (.elem E) x (w x) b (F u hk)

/-- The ids of the items stand for the items. -/
def SeqReq (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (ids : List Usize)
    (xs : List ReqVal) : Prop :=
  ∀ (k : Nat) (u : Usize) (x : ReqVal), ids[k]? = some u → xs[k]? = some x →
    ReqValRep ctx.request.values.val heap u.val x

/-- After `k` readings: what the Rust holds stands for the readings of the first `k` items. -/
def SoundSt (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (w : ReqVal → Nat) (bs : List Nat)
    (xs : List ReqVal) (k : Nat)
    (hk : eval.heap.Heap) (reads : List eval.outcome.Place)
    (os : List eval.outcome.Outcome) : Prop :=
  HeapExtends heap hk ∧ WfHeap ctx.program.exprs.nodes.val hk ∧ CellsSmall hk ∧
  hk.cells.val.length ≤ heap.cells.val.length + seqCells w (xs.take k) ∧
  reads.length ≤ (bs.take k).sum ∧
  ∃ rs' os', List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val hk) reads rs' ∧
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val hk) os os' ∧
    ReadsItems c (Memo.ofEntries es) Φ I l Tm E (xs.take k) rs' os'

/-- What a reading that needs a place gives: the heap, and the place. -/
def NeedSt (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : ReqVal → Nat) (xs : List ReqVal)
    (heap1 : eval.heap.Heap) (q : eval.outcome.Place) : Prop :=
  HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
    CellsSmall heap1 ∧ heap1.cells.val.length ≤ heap.cells.val.length + seqCells w xs ∧
    ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap1 q πq

theorem seq_step_sound {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} {E : Elem}
    {F : Usize → eval.heap.Heap → Result (eval.outcome.Stepped × eval.heap.Heap)}
    {ids : List Usize} {xs : List ReqVal} {w : ReqVal → Nat} {bs : List Nat}
    (hcall : SeqCall ctx heap c es Φ I l Tm E w bs F ids xs) (hreq : SeqReq ctx heap ids xs)
    (htot : heap.cells.val.length + seqCells w xs + 64 ≤ Usize.max)
    {k : Nat} {u : Usize} {x : ReqVal} (hu : ids[k]? = some u) (hx : xs[k]? = some x)
    {hk : eval.heap.Heap} {reads : List eval.outcome.Place} {os : List eval.outcome.Outcome}
    (hst : SoundSt ctx heap c es Φ I l Tm E w bs xs k hk reads os)
    {s : eval.outcome.Stepped} {heap1 : eval.heap.Heap} (hrun : F u hk = .ok (s, heap1)) :
    match s with
    | .Need q _ => NeedSt ctx heap w xs heap1 q
    | .Done r o =>
      SoundSt ctx heap c es Φ I l Tm E w bs xs (k + 1) heap1 (reads ++ r.val) (os ++ [o]) := by
  obtain ⟨hext, hwf, hcs, hlen, hrl, rs', os', hrs, hos, hitems⟩ := hst
  have hc1 := seqCells_take_succ (w := w) hx
  have hle := seqCells_take_le w xs (k + 1)
  obtain ⟨b, hb, hRS⟩ := hcall k u x hk hu hx (hreq k u x hu hx) hext hwf hcs
    (by unfold ReadRoom; omega)
  have hb1 := sum_take_succ hb
  obtain ⟨h1, h2, h3, h4, hmatch⟩ := hRS.1 s heap1 hrun
  cases s with
  | Need q _ => exact ⟨(HeapSpec.heapExtends_trans hext h1), h2, h3, by omega, hmatch⟩
  | Done r o =>
    obtain ⟨hrb, ⟨r', o', hd⟩, hall⟩ := hmatch
    have hsup := hall r' o' hd
    refine ⟨(HeapSpec.heapExtends_trans hext h1), h2, h3, by omega,
      by rw [List.length_append]; omega, rs' ++ r', os' ++ [o'], ?_, ?_, ?_⟩
    · exact List.rel_append (Lists.placesMono h1 hrs) hd.1
    · exact List.rel_append (hos.imp fun _ _ h => Lemma.Link.HeapSpec.heapExtends_outcome h1 h)
        (.cons hd.2 .nil)
    · have : xs.take (k + 1) = xs.take k ++ [x] := by rw [List.take_add_one, hx]; rfl
      rw [this]
      exact gvr_items_snoc hitems hsup


/-- After `k` readings, as a derivation `rl`, `ol` of the items says: every place read is in the
memo, and the Rust holds the places and the outcomes of the first `k` items. -/
def CompSt (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (es : List Entry)
    (w : ReqVal → Nat) (bs : List Nat) (xs : List ReqVal)
    (rl : List (List Place)) (ol : List Outcome) (k : Nat) (hk : eval.heap.Heap)
    (reads : List eval.outcome.Place) (os : List eval.outcome.Outcome) : Prop :=
  HeapExtends heap hk ∧ WfHeap ctx.program.exprs.nodes.val hk ∧ CellsSmall hk ∧
  hk.cells.val.length ≤ heap.cells.val.length + seqCells w (xs.take k) ∧
  reads.length ≤ (bs.take k).sum ∧
  (∀ r ∈ (rl.take k).flatten, Memo.ofEntries es r ≠ none) ∧
  List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val hk) reads (rl.take k).flatten ∧
  List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val hk) os (ol.take k)

theorem seq_step_complete {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} {E : Elem}
    {F : Usize → eval.heap.Heap → Result (eval.outcome.Stepped × eval.heap.Heap)}
    {ids : List Usize} {xs : List ReqVal} {w : ReqVal → Nat} {bs : List Nat}
    (hcall : SeqCall ctx heap c es Φ I l Tm E w bs F ids xs) (hreq : SeqReq ctx heap ids xs)
    (htot : heap.cells.val.length + seqCells w xs + 64 ≤ Usize.max)
    {M' : Memo} {rl : List (List Place)} {ol : List Outcome}
    (hM : ∀ x v, Memo.ofEntries es x = some v → M' x = some v)
    (hdb : ∀ o ∈ ol, o.DimBounded)
    (hper : ∀ (k : Nat) (x : ReqVal), xs[k]? = some x → ∃ r o, rl[k]? = some r ∧ ol[k]? = some o ∧
      ReadsSup c M' Φ I l Tm (.elem E) x r o)
    {k : Nat} {u : Usize} {x : ReqVal} (hu : ids[k]? = some u) (hx : xs[k]? = some x)
    {hk : eval.heap.Heap} {reads : List eval.outcome.Place} {os : List eval.outcome.Outcome}
    (hst : CompSt ctx heap es w bs xs rl ol k hk reads os) :
    ∃ rk ko, rl[k]? = some rk ∧ ol[k]? = some ko ∧
      ((∀ r ∈ rk, Memo.ofEntries es r ≠ none) →
        ∃ (r : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (heap1 : eval.heap.Heap),
          F u hk = .ok (.Done r o, heap1) ∧
          CompSt ctx heap es w bs xs rl ol (k + 1) heap1 (reads ++ r.val) (os ++ [o])) ∧
      ((¬ ∀ r ∈ rk, Memo.ofEntries es r ≠ none) →
        ∃ (q : eval.outcome.Place) (k : Usize) (heap1 : eval.heap.Heap), F u hk = .ok (.Need q k, heap1) ∧
          NeedSt ctx heap w xs heap1 q ∧ ∃ πq pre post,
            PlaceRep ctx.program.exprs.nodes.val heap1 q πq ∧ rk = pre ++ πq :: post ∧
            Memo.ofEntries es πq = none ∧ ∀ r ∈ pre, Memo.ofEntries es r ≠ none) := by
  obtain ⟨hext, hwf, hcs, hlen, hrl, hmem, hrs, hos⟩ := hst
  obtain ⟨rk, ko, hrk, hko, hsup⟩ := hper k x hx
  have hc1 := seqCells_take_succ (w := w) hx
  have hle := seqCells_take_le w xs (k + 1)
  obtain ⟨b, hb, hRS⟩ := hcall k u x hk hu hx (hreq k u x hu hx) hext hwf hcs
    (by unfold ReadRoom; omega)
  have hb1 := sum_take_succ hb
  obtain ⟨hd1, hd2⟩ := hRS.2 M' rk ko hM hsup (hdb _ (List.mem_of_getElem? hko))
  refine ⟨rk, ko, hrk, hko, ?_, ?_⟩
  · intro hall
    obtain ⟨r, o, heap1, hrun, hdone⟩ := hd1 hall
    obtain ⟨h1, h2, h3, h4, hrb, -⟩ := hRS.1 _ heap1 hrun
    have hT : rl.take (k + 1) = rl.take k ++ [rk] := by rw [List.take_add_one, hrk]; rfl
    have hT' : ol.take (k + 1) = ol.take k ++ [ko] := by rw [List.take_add_one, hko]; rfl
    refine ⟨r, o, heap1, hrun, (HeapSpec.heapExtends_trans hext h1), h2, h3, by omega,
      by rw [List.length_append]; omega, ?_, ?_, ?_⟩
    · rw [hT, List.flatten_append]
      intro r' hr'
      rcases List.mem_append.mp hr' with h | h
      · exact hmem r' h
      · simpa using hall r' (by simpa using h)
    · rw [hT, List.flatten_append]
      exact List.rel_append (Lists.placesMono h1 hrs) (by simpa using hdone.1)
    · rw [hT']
      exact List.rel_append (hos.imp fun _ _ h => Lemma.Link.HeapSpec.heapExtends_outcome h1 h) (.cons hdone.2 .nil)
  · intro hnot
    obtain ⟨q, kq, heap1, πq, hrun, hq, pre, post, hrkp, hnone, hpre⟩ := hd2 hnot
    obtain ⟨h1, h2, h3, h4, -⟩ := hRS.1 _ heap1 hrun
    exact ⟨q, kq, heap1, hrun, ⟨(HeapSpec.heapExtends_trans hext h1), h2, h3, by omega, ⟨πq, hq⟩⟩, πq, pre, post, hq, hrkp,
      hnone, hpre⟩

end Lemma.Link
