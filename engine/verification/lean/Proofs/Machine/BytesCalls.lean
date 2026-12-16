module
public import Proofs.Machine.BytesScanStates
public import Proofs.Machine.Top
public import Proofs.Machine.BytesStep

/-! The calls of the loops of `eval`, `sweep` and `total`.

The theorems of `BytesTotal`, `BytesPlaced` and `BytesScanStates` bound every state of a loop from
what holds where the loop is called: the heap it starts from is within `CallCells`, the memo is an
answer in which the place of `placed_from` is placed and has an entry (`PlacedAt`), the places that
a loop pushes on a queue are places of the answer of reference, the places a scan starts from are
places of pending cells of its heap, and the places that a value gives as a swept value are places
of the answer of reference. This file proves each of them at each call: from the state of the loop
of the caller (`Loop0Inv`, `Loop1Inv`, `PlacedInv`) and what the functions called before return (the
posts of their specs: `RunPostK`, `RunPost`, `ElemPost`, `SweptPost`, `ScanPost`, `PlacedFromPost`,
`SweepPlacePost`, each shown to be the post of its spec). So the statements of every state of
`eval`, `sweep` and `total` (`RunStatesFit`, `TotalStatesFit`) quantify over the calls that the code
makes, not over premises. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-! ## Posts of the functions called -/

/-- The post of `add_element_places_spec`, from the heap `heap`, the answer `es0`, the place `π0`
and the places `ps0` it starts with. -/
abbrev ElemPost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap : eval.heap.Heap) (es0 : List Entry) (π0 : Place) (ps0 : List Place)
    (r : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.machine.PlaceSet) : Prop :=
  ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.1 ∧
    (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧ (∀ x ∈ el, ElemOf π0 x) ∧
    r.1.cells.val.length ≤ heap.cells.val.length +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es.length - es0.length) +
      (supSum c es - supSum c es0) + 3 * el.length) ∧
    AnswerEnv ctx r.1 c L r.2.1 es ∧ KeptRep ctx.program.exprs.nodes.val r.1 r.2.2.1 es ∧
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
    (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
    ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2.2.2 ps ∧
      ps.Nodup ∧ ∀ π, π ∈ ps ↔ π ∈ ps0 ∨ ElemStep es π0 π

/-- `ElemPost` is the post of `add_element_places_spec`. -/
theorem elemPost_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {c : Ctx} {L : Limits} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {places : eval.machine.PlaceSet} {p : eval.outcome.Place} {ps0 : List Place}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (hPC : PlaceCostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40)
    (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es0.length) +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + 3 * E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (henv : AnswerEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0) (he0 : HasEntry es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap kept es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π) :
    eval.machine.add_element_places ctx heap memo kept places p ⦃ r =>
      ElemPost ctx c L E heap es0 π0 ps0 r ⦄ :=
  add_element_places_spec hS hC hdet hE hEall hEP hDB hNum hHas
    (RunRates.native_valid hCost hPC hSh hSupE) hB (by change _ + 2 ^ 45 ≤ Usize.max; simp only [RunRates.native]; omega) henv
    hsub hcl hπ0 he0 hk hp hps hnd hps0E

/-- The post of `swept_by_value_spec`, from the heap `heap` and the value `w`. -/
abbrev SweptPost (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry) (heap : eval.heap.Heap)
    (w : Value) (r : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + E.length ∧
    WfHeap ctx.program.exprs.nodes.val r.2 ∧ CellsSmall r.2 ∧
    ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) r.1.val ps ∧
      ps.Nodup ∧ ∀ π, π ∈ ps ↔ FoundBy c w π

/-- `SweptPost` is the post of `swept_by_value_spec`. -/
theorem sweptPost_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {E : List Entry} {x : Usize} {w : Value}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    (hdef : ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D)
    (hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π)
    (hroom : heap.cells.val.length + E.length + 1 < Usize.max) :
    eval.machine.swept_by_value ctx heap x ⦃ r => SweptPost ctx c E heap w r ⦄ :=
  swept_by_value_spec hwf hrep hcs hx hdef hfound hroom

/-- The post of `scan_value_spec`, from the heap `heap` and the value `w` at `x`. -/
abbrev ScanPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (x : Usize) (w : Value)
    (r : eval.machine.Scan) : Prop :=
  (∃ ps, PlaceSetRep nodes heap r.places ps ∧ ps.Nodup ∧
    ∀ π, π ∈ ps ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) ∧
  r.instances.val.Nodup ∧
  ∀ j, j ∈ r.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y

/-- `ScanPost` is the post of `scan_value_spec`. -/
theorem scanPost_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hN : heap.cells.val.length < Usize.max) {x : Usize} {w : Value}
    (hx : ValueRep nodes heap x.val w) :
    eval.machine.scan_value heap x ⦃ r => ScanPost nodes heap x w r ⦄ :=
  scan_value_spec heap hn hw hN hx

/-- The post of `placed_from_spec`, from the heap `heap`, the answer `es0` and the place `π0`. -/
abbrev PlacedFromPost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap : eval.heap.Heap) (es0 : List Entry) (π0 : Place)
    (r : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap × eval.outcome.Memo ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) : Prop :=
  ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.2.1 ∧
    (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧ (∀ x ∈ el, ElemOf π0 x) ∧
    r.2.1.cells.val.length ≤ heap.cells.val.length +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es.length - es0.length) +
      (supSum c es - supSum c es0) + 3 * el.length + 2 * E.length) ∧
    AnswerEnv ctx r.2.1 c L r.2.2.1 es ∧ KeptRep ctx.program.exprs.nodes.val r.2.1 r.2.2.2 es ∧
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    ClaimedPlaced c es ∧ HasEntry es π0 ∧
    (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
    ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.1.val ps ∧
      ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧ ∀ π, π ∈ ps ↔ PlacedStep c es π0 π

/-- `PlacedFromPost` is the post of `placed_from_spec`. -/
theorem placedFromPost_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {c : Ctx} {L : Limits} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {p : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (hPC : PlaceCostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40)
    (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es0.length) +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + 5 * E.length + 2 ^ 43 + 2 ^ 45 ≤ Usize.max)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    (henv : AnswerEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap kept es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) :
    eval.machine.placed_from ctx heap memo kept p ⦃ r => PlacedFromPost ctx c L E heap es0 π0 r ⦄ :=
  placed_from_spec hS hC hdet hE hEall hEP hDB hNum hHas
    (RunRates.native_valid hCost hPC hSh hSupE) hB (by change _ + 2 ^ 45 ≤ Usize.max; simp only [RunRates.native]; omega) hTF henv hsub
    hcl hπ0 hk hp

/-- The post of `sweep_place_spec`, from the heap `heap`, the answer `es0` and the place `π0`. -/
abbrev SweepPlacePost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap : eval.heap.Heap) (es0 : List Entry) (π0 : Place)
    (r : alloc.vec.Vec eval.outcome.Place × eval.heap.Heap × eval.outcome.Memo) : Prop :=
  ∃ es, RunDone c E es0 es π0 ∧ HeapExtends heap r.2.1 ∧
    r.2.1.cells.val.length ≤ heap.cells.val.length +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es.length - es0.length) + (supSum c es - supSum c es0) +
        E.length ∧
    AnswerEnv ctx r.2.1 c L r.2.2 es ∧
    ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) r.1.val ps ∧
      ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧
      ∀ π, π ∈ ps ↔ ∃ w, Memo.ofEntries es π0 = some (.val w) ∧ FoundBy c w π

/-- `SweepPlacePost` is the post of `sweep_place_spec`. -/
theorem sweepPlacePost_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {c : Ctx} {L : Limits} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {p : eval.outcome.Place} (hdet : Determinism c)
    (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (hPC : PlaceCostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40)
    (hB : E.length < Usize.max) (hE30 : E.length ≤ 2 ^ 30)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * E.length +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (hsv : SweptValSpec ctx c E)
    (hid : ∀ es', RunDone c E es0 es' π0 → ∀ w, Memo.ofEntries es' π0 = some (.val w) →
      InstDefinedIn c w)
    (henv : AnswerEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hswept : Swept c (Memo.ofEntries es0) π0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) :
    eval.machine.sweep_place ctx heap memo p ⦃ r => SweepPlacePost ctx c L E heap es0 π0 r ⦄ :=
  sweep_place_spec hS hC hdet hE hEall hEL hDB hNum hHas (RunRates.native_valid hCost hPC hSh hSupE)
    hB hE30 (by
      have := Nat.mul_le_mul_left RunRates.native.entry (Nat.sub_le E.length es0.length)
      simp only [RunRates.native] at this ⊢
      omega) hsv hid
    henv hsub hswept hp

/-! ## Facts at the calls -/

/-- A memo stands for one answer. -/
theorem answerEnv_es {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es es' : List Entry} (h : AnswerEnv ctx heap c L memo es)
    (h' : AnswerEnv ctx heap c L memo es') : es = es' :=
  memoRep_fun h.2.2.2.2.2.1 h'.2.2.2.2.2.1

/-- A heap within `CallCells` stays within it with the cost of the entries that are added. -/
theorem callCells_grow {c : Ctx} {E es0 es : List Entry} {a n0 n : Nat}
    (h0 : CallCells c E es0 a n0) (hext : ∃ new, es = es0 ++ new)
    (h : n ≤ n0 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es.length - es0.length) +
      (supSum c es - supSum c es0)) : CallCells c E es a n := by
  have hS := supSum_ext (c := c) hext
  obtain ⟨new, rfl⟩ := hext
  have hl : (es0 ++ new).length = es0.length + new.length := List.length_append
  have hK : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * ((es0 ++ new).length - es0.length) +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es0.length =
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es0 ++ new).length := by
    rw [← Nat.mul_add]; congr 1; omega
  unfold CallCells at h0 ⊢
  omega

/-- A heap within `CallCells` stays within it, with `k` more, when at most `k` times the entries of
the answer of reference are added. -/
theorem callCells_add {c : Ctx} {E es : List Entry} {a k n0 n : Nat}
    (h0 : CallCells c E es a n0) (h : n ≤ n0 + k * E.length) : CallCells c E es (a + k) n := by
  unfold CallCells at h0 ⊢
  have hm := Nat.add_mul a k E.length
  omega

/-- What a run of the machine (`run_place_keeping`) returns, with the answer of its memo: what it
made (`RunDone`), and a heap within `CallCells` if it started within it. -/
theorem runPostK_next {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E es0 es : List Entry}
    {heap0 : eval.heap.Heap} {π0 : Place} {keep : Bool}
    {kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {r : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    (h : RunPostK ctx c L E heap0 es0 π0 keep kept0 r) (henv : AnswerEnv ctx r.1 c L r.2.1 es) :
    RunDone c E es0 es π0 ∧ HeapExtends heap0 r.1 ∧
      KeptOk ctx.program.exprs.nodes.val r.1 keep kept0 r.2.2 es ∧
      ∀ a, CallCells c E es0 a heap0.cells.val.length → CallCells c E es a r.1.cells.val.length := by
  obtain ⟨es', hext, hlen, henv', hdone, hkept⟩ := h
  obtain rfl := answerEnv_es henv henv'
  exact ⟨hdone, hext, hkept, fun a h0 => callCells_grow h0 hdone.2.1 hlen⟩

/-- What a run of the machine (`run_place`) returns, with the answer of its memo. -/
theorem runPost_next {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E es0 es : List Entry}
    {heap0 : eval.heap.Heap} {π0 : Place} {r : eval.heap.Heap × eval.outcome.Memo}
    (h : RunPost ctx c L E heap0 es0 π0 r) (henv : AnswerEnv ctx r.1 c L r.2 es) :
    RunDone c E es0 es π0 ∧ HeapExtends heap0 r.1 ∧
      ∀ a, CallCells c E es0 a heap0.cells.val.length → CallCells c E es a r.1.cells.val.length := by
  obtain ⟨es', hext, hlen, henv', hdone⟩ := h
  obtain rfl := answerEnv_es henv henv'
  exact ⟨hdone, hext, fun a h0 => callCells_grow h0 hdone.2.1 hlen⟩

/-- `PlacedAt` holds for an answer that extends one for which it holds. -/
theorem PlacedAt.ext {c : Ctx} {E es es' : List Entry} {π0 : Place} (h : PlacedAt c E es π0)
    (hA : IsAnswer c es') (hext : ∃ new, es' = es ++ new)
    (hsub : ∀ e ∈ es', ∃ e' ∈ E, e'.place = e.place) : PlacedAt c E es' π0 := by
  obtain ⟨new, rfl⟩ := hext
  obtain ⟨e, he, hep⟩ := h.2.2.2
  exact ⟨hA, hsub, h.2.2.1.append, e, List.mem_append_left _ he, hep⟩

/-- After the run from a placed place, the memo is an answer in which it is placed and has an
entry. -/
theorem placedAt_of_run {c : Ctx} {E es0 es : List Entry} {π0 : Place}
    (hπ0 : PlacedIn c es0 π0) (hd : RunDone c E es0 es π0) : PlacedAt c E es π0 := by
  obtain ⟨new, rfl⟩ := hd.2.1
  exact ⟨hd.1, hd.2.2.1, hπ0.append, hd.2.2.2.1⟩

/-- The places of the rule of a place by an answer are those by a longer answer. -/
theorem rulePlaces_ext {es es' : List Entry} {π0 π : Place} (hext : ∃ new, es' = es ++ new)
    (h : RulePlaces es π0 π) : RulePlaces es' π0 π := by
  obtain ⟨new, rfl⟩ := hext
  rcases h with ⟨e, he, h1, h2⟩ | h
  · exact Or.inl ⟨e, List.mem_append_left _ he, h1, h2⟩
  · exact Or.inr h

/-- A place of the queue of a state of the loop of `run_total`, where it calls `placed_from` with
the answer of the memo: the answer is of places of the answer of reference, the place is placed in
it, the reads kept stand for its reads, and the heap is within `CallCells` with `a = 3`. -/
theorem placedInv_call {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hE : IsAnswer c E) (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : PlacedInv ctx c L E heap0 psR st) {p : eval.outcome.Place} {π0 : Place}
    (hp : p ∈ st.2.2.2.1.val) (hpr : PlaceRep ctx.program.exprs.nodes.val st.1 p π0)
    {es : List Entry} (henv : AnswerEnv ctx st.1 c L st.2.1 es) :
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ PlacedIn c es π0 ∧
      KeptRep ctx.program.exprs.nodes.val st.1 st.2.2.1 es ∧
      CallCells c E es 3 st.1.cells.val.length := by
  obtain ⟨es', henv', -, hcc⟩ := placedInv_callCells hE h0 h
  obtain rfl := answerEnv_es henv henv'
  obtain ⟨-, es'', qL, -, -, -, -, -, -, -, henv'', hkept, hsub, -, hq, -, -, hpl, -⟩ := h
  obtain rfl := answerEnv_es henv henv''
  obtain ⟨π, hπ, hr⟩ := Lemma.Bytes.forall₂_mem_left hq hp
  obtain rfl := placeFun hpr hr
  exact ⟨hsub, hpl _ hπ, hkept, hcc⟩

/-- A place of the queue of a state of the loop of `run` over the swept places, where it calls
`sweep_place` with the answer of the memo: the answer is of places of the answer of reference, the
place is swept by it, and the heap is within `CallCells` with `a = 0`. -/
theorem loop1Inv_call {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π) (hEl : E.length ≤ longest)
    (hSupE : supSum c E ≤ 2 ^ 40) (hpsR : psR.length ≤ 2 ^ 32)
    (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : Loop1Inv ctx c L E heap0 psR st) {p : eval.outcome.Place} {π0 : Place}
    (hp : p ∈ st.2.2.1.val) (hpr : PlaceRep ctx.program.exprs.nodes.val st.1 p π0)
    {es : List Entry} (henv : AnswerEnv ctx st.1 c L st.2.1 es) :
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ Swept c (Memo.ofEntries es) π0 ∧
      CallCells c E es 0 st.1.cells.val.length := by
  obtain ⟨-, -, -, -, es', henv', -, hcc⟩ :=
    loop1Inv_bytes hdet hE hEL hEl hSupE hpsR h0 h
  obtain rfl := answerEnv_es henv henv'
  obtain ⟨-, es'', qL, -, -, -, henv'', hsub, -, hq, -, -, hsw, -⟩ := h
  obtain rfl := answerEnv_es henv henv''
  obtain ⟨π, hπ, hr⟩ := Lemma.Bytes.forall₂_mem_left hq hp
  obtain rfl := placeFun hpr hr
  exact ⟨hsub, hsw _ hπ, hcc⟩

/-- Distinct places of the pending elements of a value are at most the cells of its heap. -/
theorem pending_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {ps : List Place} (hnd : ps.Nodup)
    (h : ∀ π ∈ ps, ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) :
    ps.length ≤ heap.cells.val.length := by
  obtain ⟨cell, hcell, -⟩ := scan_valueRep_cell hx
  obtain ⟨pl, hpl, hmem⟩ := parts_places_rep hx hcell
  exact pending_places_length_le hpl ps hnd (fun π hπ => (hmem π).mpr (h π hπ))

/-! ## The scan of a value -/

/-- Every state of every loop of the scan of a value of a heap (`scan_value`) fits in bytes: the
loops of the absorb of the value into the scan it starts with (whose set of places is empty), and,
from the scan that this absorb gives (whose places are those of the pending elements of the value,
`ScanPost`), the walk and the loops of the absorb of each value it reaches. -/
def ScanStatesAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) : Prop :=
  ∀ (x : Usize) (w : Value), ValueRep nodes heap x.val w →
    (∀ (scan : eval.machine.Scan) (ts : Slice Usize) (S : List Usize)
      (q : eval.machine.Scan × Usize), InstsOk scan heap.cells.val.length →
      Absorb0Inv nodes heap scan true ts [] S q → ScanFits q.1) ∧
    (∀ (scan : eval.machine.Scan) (rows : Slice eval.heap.Row) (S : List Usize)
      (q : eval.machine.Scan × Usize), PlaceSetRep nodes heap scan.places [] →
      SeenOk scan heap.cells.val.length S → Absorb1Inv heap.cells.val.length scan rows q →
      ScanFits q.1) ∧
    ∀ (scan0 : eval.machine.Scan) (ps : List Place), PlaceSetRep nodes heap scan0.places ps →
      ps.Nodup → (∀ π ∈ ps, ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
        w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) →
      (∀ s, ScanValueInv nodes heap x scan0 s → ScanFits s) ∧
      (∀ (scan : eval.machine.Scan) (ts : Slice Usize) (S : List Usize)
        (q : eval.machine.Scan × Usize), InstsOk scan heap.cells.val.length →
        Absorb0Inv nodes heap scan false ts ps S q → ScanFits q.1) ∧
      (∀ (scan : eval.machine.Scan) (rows : Slice eval.heap.Row) (S : List Usize)
        (q : eval.machine.Scan × Usize), scan.places = scan0.places →
        SeenOk scan heap.cells.val.length S → Absorb1Inv heap.cells.val.length scan rows q →
        ScanFits q.1)

/-- The scan of a value of a heap of at most `2^55` cells fits in bytes in every state. -/
theorem scanStatesAt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hN : heap.cells.val.length ≤ 2 ^ 55) : ScanStatesAt nodes heap := by
  intro x w hx
  refine ⟨fun scan ts S q hI hq => absorb0_bytes hN hI (by simp) hq,
    fun scan rows S q hP hS hq => absorb1_bytes hN hS hP (by simp) hq,
    fun scan0 ps hP hnd hpend => ?_⟩
  have hps := pending_length_le hx hnd hpend
  refine ⟨fun s hs => scanValue_bytes hN hP hps hs,
    fun scan ts S q hI hq => absorb0_bytes hN hI hps hq,
    fun scan rows S q hpl hS hq => ?_⟩
  rw [← hpl] at hP
  exact absorb1_bytes hN hS hP hps hq

/-! ## The places that a value gives as a swept value -/

/-- Every state of every loop of `swept_by_value` on the value `w` at `x` of the heap `heap` fits in
bytes: the scan of the value, the loop over the instances that the scan found (from the scan that
`scan_value` returns, `ScanPost`) and the loop over the members of each (from a state of that loop,
with places that the value gives as a swept value). -/
def SweptByFit (ctx : eval.context.Ctx) (c : Ctx) (heap : eval.heap.Heap) (x : Usize)
    (w : Value) : Prop :=
  ScanStatesAt ctx.program.exprs.nodes.val heap ∧
  ∀ (scan : eval.machine.Scan) (ps0 : List Place),
    PlaceSetRep ctx.program.exprs.nodes.val heap scan.places ps0 →
    (∀ π, π ∈ ps0 ↔ ∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
      w = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) →
    (∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y) →
    ∀ q, SweptByInv ctx heap c.prog scan.instances ps0 q → PlaceSetFits q.2.1 ∧ HeapBytes q.1 ∧
      ∀ (inst : Usize) (J : Instance) (D : Definition) (ps1 : List Place)
        (q' : eval.heap.Heap × eval.machine.PlaceSet × Usize), inst ∈ scan.instances.val →
        c.prog.definitions[J.definition]? = some D → (∀ π ∈ ps1, FoundBy c w π) →
        MembersInv ctx.program.exprs.nodes.val q.1 inst J D ps1 q' →
        PlaceSetFits q'.2.1 ∧ HeapBytes q'.1

/-- An instance that the scan of a value finds, in a heap that extends that of the scan, is inside
the value. -/
theorem inside_of_scan {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {x : Usize}
    {w : Value} (hx : ValueRep nodes heap x.val w) {scan : eval.machine.Scan}
    (himemI : ∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y)
    (hext : HeapExtends heap heap') {inst : Usize} (hi : inst ∈ scan.instances.val) {J : Instance}
    (hJ : InstanceRep nodes heap' inst.val J) : Inside w (.inst J) := by
  obtain ⟨y, hr, hj⟩ := (himemI inst).mp hi
  obtain ⟨w', hv, -⟩ := reach_inside hx hr
  obtain ⟨J', hJ', -⟩ := insts_rep hv hj
  obtain rfl := instanceFun (instanceMono hext hJ') J hJ
  exact reach_inst_inside hx hr hj hJ'

/-- `swept_by_value` on a value whose places as a swept value are places of the answer of reference,
in a heap within `CallCells` (`a` up to `62`), fits in bytes in every state. -/
theorem sweptByFit {ctx : eval.context.Ctx} {c : Ctx} {E es : List Entry} {heap : eval.heap.Heap}
    {x : Usize} {w : Value} (hE : IsAnswer c E) (hEl : E.length ≤ longest)
    (hSupE : supSum c E ≤ 2 ^ 40) (hA : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place)
    (hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π)
    (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w) {a : Nat} (ha : a ≤ 62)
    (h0 : CallCells c E es a heap.cells.val.length) : SweptByFit ctx c heap x w := by
  refine ⟨scanStatesAt (callCells_le hE hEl hSupE hA hsub (by omega) h0),
    fun scan ps0 hP hmem himemI q hq => ?_⟩
  have hps0 : ∀ π ∈ ps0, FoundBy c w π := fun π hπ => Or.inl ((hmem π).mp hπ)
  have hext : HeapExtends heap q.1 := hq.2.1
  obtain ⟨hfit, hn, hw, hcs⟩ := sweptBy_bytes hEl hfound hx himemI hps0 hq
  obtain ⟨hb, hc⟩ := callCells_step hE hEl hSupE hA hsub (by omega) h0 hw hcs hn rfl
  refine ⟨hfit, hb, fun inst J D ps1 q' hi hD hps1 hq' => ?_⟩
  have hJ' := inside_of_scan hx himemI (HeapSpec.heapExtends_trans hext hq'.2.1) hi hq'.2.2.2.2.1
  obtain ⟨hfit', hn', hw', hcs'⟩ := members_bytes hEl hfound hJ' hD hps1 hq'
  exact ⟨hfit', (callCells_step hE hEl hSupE hA hsub (by omega) hc hw' hcs' hn' rfl).1⟩

/-! ## The runs of the machine -/

/-- Every state of a run of the machine (`run_place_keeping`) from `π0`, with the heap, the answer
of the memo and the reads kept it starts with, fits in bytes, and so do the states of the call of
`step` there (`StepStatesFit` on its heap, for the memo of the call). -/
abbrev RunFrom (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap : eval.heap.Heap) (es : List Entry) (π0 : Place) (keep : Bool)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) : Prop :=
  ∀ st, RunInv ctx c L E heap es π0 keep kept st → RunFits keep st ∧
    ∀ memo es', StepEnv ctx st.1 c L memo es' → StepStatesFit ctx st.1 c

/-- A state of `run_place_keeping` that fits in bytes: the call of `step` there (`StepEnv` on its
heap) has the states of `StepStatesFit`, since its heap fits (`RunFits`, `stepStatesBytes`). -/
theorem runFits_steps {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {keep : Bool}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack} (h : RunFits keep st) :
    RunFits keep st ∧ ∀ memo es', StepEnv ctx st.1 c L memo es' → StepStatesFit ctx st.1 c :=
  ⟨h, fun memo es' hE => stepStatesBytes ctx st.1 c L memo es' hE h.1⟩

/-! ## The calls of `placed_from` -/

/-- Every state of every loop of `add_value_places` from `π0`, on the heap `heap` and the memo of
the answer `es` that `add_element_places` returns, fits in bytes: `swept_by_value` on the value of
`π0` (`SweptByFit`); then, on the heap that it returns (`SweptPost`), the loop that adds the places
it found, the scan of the value, the loop over the instances that the scan found (`ScanPost`), the
loop over the tables of units of each, from a state of that loop, and the loop over the rows of each
table, from a state of the loop over the tables. The places each loop starts with are places that
`placed_from` gives from `π0`. -/
def ValuePlacesFit (ctx : eval.context.Ctx) (c : Ctx) (E es : List Entry) (π0 : Place)
    (heap : eval.heap.Heap) : Prop :=
  ∀ (x : Usize) (w : Value), Memo.ofEntries es π0 = some (.val w) →
    ValueRep ctx.program.exprs.nodes.val heap x.val w →
    SweptByFit ctx c heap x w ∧
    ∀ r4, SweptPost ctx c E heap w r4 →
      (∀ (ps0 qs : List Place) (q : eval.machine.PlaceSet × Usize),
        (∀ π ∈ ps0, PlacedStep c es π0 π) → (∀ π ∈ qs, FoundBy c w π) →
        ReadsInv ctx.program.exprs.nodes.val r4.2 ps0 qs q → PlaceSetFits q.1) ∧
      ScanStatesAt ctx.program.exprs.nodes.val r4.2 ∧
      ∀ (scan : eval.machine.Scan) (ps0 : List Place),
        (∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach r4.2 x y ∧ j ∈ heldInstsOf r4.2 y) →
        (∀ π ∈ ps0, PlacedStep c es π0 π) →
        ∀ q, InstancesInv ctx r4.2 c.prog scan ps0 q → PlaceSetFits q.2.1 ∧ HeapBytes q.1 ∧
          ∀ (inst : Usize) (J : Instance) (D : Definition) (ps1 : List Place)
            (q' : eval.heap.Heap × eval.machine.PlaceSet × Usize), inst ∈ scan.instances.val →
            c.prog.definitions[J.definition]? = some D → (∀ π ∈ ps1, PlacedStep c es π0 π) →
            TablesInv ctx q.1 inst J D ps1 q' → PlaceSetFits q'.2.1 ∧ HeapBytes q'.1 ∧
              ∀ (T : Table) (ps2 : List Place) (q'' : eval.heap.Heap × eval.machine.PlaceSet × Usize),
                T ∈ D.tables → (∀ π ∈ ps2, PlacedStep c es π0 π) →
                RowsInv ctx q'.1 inst J T ps2 q'' → PlaceSetFits q''.2.1 ∧ HeapBytes q''.1

/-- Every state of every loop of a call of `placed_from` from `π0`, with the heap, the memo of the
answer `es` and the reads kept where it is called, fits in bytes: the run from `π0`; then, with the
answer `es1` of the memo that the run returns (`RunPostK`), in which `π0` is placed and has an entry
(`PlacedAt`), the loops of `rule_places` over the reads of its entry and over the parts of its
expression; the run from the list of its list operator, and with the answer that it returns
(`PlacedAt` again), the loop over the elements of the list; and with the answer that
`add_element_places` returns (`ElemPost`, `PlacedAt` again), the loops of `add_value_places`. -/
def PlacedFromFit (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap : eval.heap.Heap) (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (es : List Entry) (π0 : Place) : Prop :=
  RunFrom ctx c L E heap es π0 true kept ∧
  ∀ r1 es1, RunPostK ctx c L E heap es π0 true kept r1 → AnswerEnv ctx r1.1 c L r1.2.1 es1 →
    PlacedAt c E es1 π0 ∧
    (∀ (qs : List Place) (q : eval.machine.PlaceSet × Usize),
      (∃ e ∈ es1, e.place = π0 ∧ qs = e.reads) →
      ReadsInv ctx.program.exprs.nodes.val r1.1 [] qs q → PlaceSetFits q.1) ∧
    (∀ (ps0 : List Place) (q : eval.machine.PlaceSet × Usize), (∀ π ∈ ps0, RulePlaces es1 π0 π) →
      PartsInv ctx.program.exprs.nodes.val r1.1 π0.frame ps0 π0.expr.framedParts q →
      PlaceSetFits q.1) ∧
    (∀ l B, π0.expr.bodyOp? = some (l, B) →
      RunFrom ctx c L E r1.1 es1 ⟨π0.frame, l⟩ true r1.2.2 ∧
      ∀ r2 es2, RunPostK ctx c L E r1.1 es1 ⟨π0.frame, l⟩ true r1.2.2 r2 →
        AnswerEnv ctx r2.1 c L r2.2.1 es2 →
        PlacedAt c E es2 π0 ∧
        ∀ (v : Value) (ts : List Thunk) (ps0 : List Place)
          (q : eval.heap.Heap × eval.machine.PlaceSet × Usize),
          Memo.ofEntries es2 ⟨π0.frame, l⟩ = some (.val v) → v.asList? = some ts →
          (∀ π ∈ ps0, RulePlaces es1 π0 π) →
          ElemInv ctx.program.exprs.nodes.val r2.1 π0.frame π0.expr B ts ps0 q →
          PlaceSetFits q.2.1 ∧ HeapBytes q.1) ∧
    (∀ ps1 r3 es3, (∀ π, π ∈ ps1 ↔ RulePlaces es1 π0 π) →
      ElemPost ctx c L E r1.1 es1 π0 ps1 r3 → AnswerEnv ctx r3.1 c L r3.2.1 es3 →
      PlacedAt c E es3 π0 ∧ ValuePlacesFit ctx c E es3 π0 r3.1)

section Placed

variable {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
  (hdet : Determinism c) (hE : IsAnswer c E) (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
  (hR : ∀ e ∈ E, e.reads.length ≤ Lemma.Bytes.readsCap)
  (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40)

include hdet hE hEP hEl hSupE

/-- `add_value_places` from a place of `PlacedAt` with a heap within `CallCells` (`a` up to `52`)
fits in bytes in every state. -/
theorem valuePlacesFit {es : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    (hat : PlacedAt c E es π0) {a : Nat} (ha : a ≤ 52)
    (h0 : CallCells c E es a heap.cells.val.length) : ValuePlacesFit ctx c E es π0 heap := by
  intro x w hw hx
  have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π := fun π h =>
    hat.place hdet hE hEP (Or.inr ⟨w, hw, Or.inl h⟩)
  refine ⟨sweptByFit hE hEl hSupE hat.1 hat.2.1 hfound hx (by omega) h0, fun r4 h4 => ?_⟩
  obtain ⟨hext4, hlen4, -, -, -⟩ := h4
  have h4c : CallCells c E es (a + 1) r4.2.cells.val.length := callCells_add h0 (by omega)
  have hx4 := repMono hext4 hx
  refine ⟨fun ps0 qs q hps0 hqs hq => sweptLoop_total_bytes hdet hE hEP hEl hat hps0 hw hqs hq,
    scanStatesAt (callCells_le hE hEl hSupE hat.1 hat.2.1 (by omega) h4c),
    fun scan ps0 himemI hps0 q hq => ?_⟩
  obtain ⟨hbq, hcq⟩ := instancesLoop_total_heap hdet hE hEP hEl hSupE hat hps0 hw hx4 himemI
    (by omega) h4c hq
  refine ⟨instancesLoop_total_bytes hdet hE hEP hEl hat hps0 hw hx4 himemI hq, hbq,
    fun inst J D ps1 q' hi hD hps1 hq' => ?_⟩
  have hJ : Inside w (.inst J) := inside_of_scan hx4 himemI
    (HeapSpec.heapExtends_trans hq.2.1 hq'.2.1) hi hq'.2.2.2.2.1
  obtain ⟨hbq', hcq'⟩ := tablesLoop_total_heap hdet hE hEP hEl hSupE hat hps1 hw hJ hD
    (by omega) hcq hq'
  refine ⟨tablesLoop_total_bytes hdet hE hEP hEl hat hps1 hw hJ hD hq', hbq',
    fun T ps2 q'' hT hps2 hq'' => ⟨rowsLoop_total_bytes hdet hE hEP hEl hat hps2 hw hJ hD hT hq'',
      (rowsLoop_total_heap hdet hE hEP hEl hSupE hat hps2 hw hJ hD hT (by omega) hcq' hq'').1⟩⟩

include hR in
/-- Every call of `placed_from` from a place placed in the answer of the memo, of places of the
answer of reference, with the reads kept, from a heap within `CallCells` with `a = 3`, fits in bytes
in every state of every loop. -/
theorem placedFromFit {heap : eval.heap.Heap}
    {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)} {es : List Entry} {π0 : Place}
    (hπ0 : PlacedIn c es π0) (h0 : CallCells c E es 3 heap.cells.val.length) :
    PlacedFromFit ctx c L E heap kept es π0 := by
  refine ⟨fun st h => runFits_steps (runInv_bytes hdet hE hR hEl hSupE (by omega) h0 h),
    fun r1 es1 hr1 henv1 => ?_⟩
  obtain ⟨hd1, -, -, hc1⟩ := runPostK_next hr1 henv1
  have hat1 := placedAt_of_run hπ0 hd1
  have h1 : CallCells c E es1 3 r1.1.cells.val.length := hc1 3 h0
  refine ⟨hat1, fun qs q hqs hq => readsLoop_total_bytes hdet hE hEP hEl hat1 (by simp) hqs hq,
    fun ps0 q hps0 hq => partsLoop_total_bytes hdet hE hEP hEl hat1
      (fun π hπ => hat1.rule (hps0 π hπ)) hq,
    fun l B hb => ⟨fun st h => runFits_steps (runInv_bytes hdet hE hR hEl hSupE (by omega) h1 h),
      fun r2 es2 hr2 henv2 => ?_⟩,
    fun ps1 r3 es3 hps1 h3 henv3 => ?_⟩
  · obtain ⟨hd2, -, -, hc2⟩ := runPostK_next hr2 henv2
    have hat2 := hat1.ext hd2.1 hd2.2.1 hd2.2.2.1
    refine ⟨hat2, fun v ts ps0 q hv hts hps0 hq => ?_⟩
    have hps0' : ∀ π ∈ ps0, PlacedStep c es2 π0 π := fun π hπ =>
      hat2.rule (rulePlaces_ext hd2.2.1 (hps0 π hπ))
    exact ⟨elementLoop_total_bytes hdet hE hEP hEl hat2 hps0' hb hv hts hq,
      (elementLoop_total_heap hdet hE hEP hEl hSupE hat2 hps0' hb hv hts (by omega) (hc2 3 h1)
        henv2.2.2.2.2.2.2.2.2.1 hq).1⟩
  · obtain ⟨es', hext, -, ⟨el, helnd, helE, -, hlen⟩, henv', -, hsub', -⟩ := h3
    obtain rfl := answerEnv_es henv3 henv'
    have hat3 := hat1.ext henv3.2.2.2.2.2.2.1 hext hsub'
    have hel : el.length ≤ E.length := nodup_places_length_le helnd helE
    have h3c : CallCells c E es3 6 r3.1.cells.val.length := by
      have hg := callCells_grow (n := r3.1.cells.val.length - 3 * el.length) h1 hext (by omega)
      have := callCells_add (k := 3) hg (n := r3.1.cells.val.length) (by omega)
      simpa using this
    exact ⟨hat3, valuePlacesFit hdet hE hEP hEl hSupE hat3 (by omega) h3c⟩

end Placed

/-! ## Every state of `total` -/

/-- Every state of every loop of a run of `total` from the roots `roots` (the places `psR`), for the
answer of reference `E`, fits in bytes: the copy of the roots on the queue; every state of the loop
over the queue (`PlacedFits`); at each such state, every call of `placed_from` from a place of the
queue with the answer of the memo (`PlacedFromFit`), and the push on the queue of the places that it
returns (`PlacedFromPost`). -/
def TotalStatesFit (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap1 : eval.heap.Heap) (roots : alloc.vec.Vec eval.outcome.Place) (psR : List Place) :
    Prop :=
  (∀ q, RootsInv roots q → VecFits q.1.val.length placeBytes) ∧
  ∀ st, PlacedInv ctx c L E heap1 psR st → PlacedFits st ∧
    ∀ (p : eval.outcome.Place) (π0 : Place) (es : List Entry), p ∈ st.2.2.2.1.val →
      PlaceRep ctx.program.exprs.nodes.val st.1 p π0 → AnswerEnv ctx st.1 c L st.2.1 es →
      PlacedFromFit ctx c L E st.1 st.2.2.1 es π0 ∧
      ∀ r, PlacedFromPost ctx c L E st.1 es π0 r → ∀ q, PushInv st.2.2.2.1 r.1 0#usize q →
        VecFits q.1.val.length placeBytes

/-- `total` of an accepted request of a plan: every state of every loop of it fits in bytes
(`TotalStatesFit`), for the roots of the request (`start_roots`) and the answer of reference
(`reference_total`). -/
theorem total_states_bytes (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c)
    (hwf : WfCtx ctx heap) (hinit : InitialHeap heap) (hrepr : c.Representable)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap)
      (psR : List Place), TotalLaw c (c.prog.bound c.ann L.rows) E ∧
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      TotalStatesFit ctx c L E heap1 roots psR := by
  obtain ⟨E, hEl, -, -, -, -, -, -⟩ := reference_total (hdet c) hrepr hset
  obtain ⟨roots, heap1, psR, hrp, -, -, -, hlen1, -, hpsR, hF, -⟩ :=
    start_roots hrep hwf hinit hrepr hset
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hR := Lemma.Bytes.readsLen_of_plan hrepr hset hEl.1 hEl.placedIn
  have hrl : roots.val.length ≤ 2 ^ 32 := by rw [hF.length_eq]; exact hpsR.le
  refine ⟨E, roots, heap1, psR, hEl, hrp, hF, fun q hq => rootsInv_bytes hrl hq, fun st h =>
    ⟨placedInv_bytes (hdet c) hrepr hset hEl.1 hEl.placedIn hE (by omega) hlen1 h,
      fun p π0 es hp hpr henv => ?_⟩⟩
  obtain ⟨-, hπ0, -, h0⟩ := placedInv_call hEl.1 (by omega) h hp hpr henv
  refine ⟨placedFromFit (hdet c) hEl.1 hEl.cover hR hE hSupE hπ0 h0,
    fun r hr q hq => placedInv_push_bytes hEl.1 hE hpsR.le h ?_ hq⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ps, hps, hnd, hpsE, -⟩ := hr
  rw [hps.length_eq]
  exact places_le hEl.1 hnd hpsE

/-! ## Every state of `eval` and `sweep` -/

/-- Every state of every loop of a run of `eval` (`sweep = false`) or `sweep` (`sweep = true`) from
the roots `roots` (the places `psR`), for the answer of reference `E`, fits in bytes: every state of
the loop over the roots, and at each the run from a root with the answer of the memo; for `sweep`,
every state of the loop over the queue, and at each, from a place of the queue with the answer of
the memo, the run of `sweep_place`, `swept_by_value` on the value that the run gives the place (with
the heap and the answer of the memo that it returns, `RunPost`), and the push on the queue of the
places that `sweep_place` returns (`SweepPlacePost`). -/
def RunStatesFit (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap1 : eval.heap.Heap) (roots : alloc.vec.Vec eval.outcome.Place) (psR : List Place)
    (sweep : Bool) : Prop :=
  (∀ q, Loop0Inv ctx c L E heap1 (alloc.vec.Vec.deref roots) psR q →
    (HeapBytes q.1 ∧
      (VecFits q.2.1.entries.val.length entryBytes ∧ VecFits q.2.1.slots.val.length slotBytes) ∧
      VecFits q.2.2.1.val.length placeBytes) ∧
    ∀ (es : List Entry) (π0 : Place) (kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)),
      AnswerEnv ctx q.1 c L q.2.1 es → RunFrom ctx c L E q.1 es π0 false kept0) ∧
  (sweep = true → ∀ st, Loop1Inv ctx c L E heap1 psR st →
    (HeapBytes st.1 ∧
      (VecFits st.2.1.entries.val.length entryBytes ∧ VecFits st.2.1.slots.val.length slotBytes) ∧
      VecFits st.2.2.1.val.length placeBytes ∧
      (VecFits st.2.2.2.1.entries.val.length keyEntryBytes ∧
        VecFits st.2.2.2.1.slots.val.length slotBytes)) ∧
    ∀ (p : eval.outcome.Place) (π0 : Place) (es : List Entry), p ∈ st.2.2.1.val →
      PlaceRep ctx.program.exprs.nodes.val st.1 p π0 → AnswerEnv ctx st.1 c L st.2.1 es →
      (∀ kept0, RunFrom ctx c L E st.1 es π0 false kept0) ∧
      (∀ r es1, RunPost ctx c L E st.1 es π0 r → AnswerEnv ctx r.1 c L r.2 es1 →
        ∀ (x : Usize) (w : Value), Memo.ofEntries es1 π0 = some (.val w) →
          ValueRep ctx.program.exprs.nodes.val r.1 x.val w → SweptByFit ctx c r.1 x w) ∧
      ∀ r, SweepPlacePost ctx c L E st.1 es π0 r → ∀ q, PushInv st.2.2.1 r.1 0#usize q →
        VecFits q.1.val.length placeBytes)

/-- `eval` and `sweep` of an accepted request of a plan: every state of every loop of them fits in
bytes (`RunStatesFit`), for the roots of the request (`start_roots`) and the answer of reference
(`reference`). -/
theorem run_states_bytes (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c)
    (hwf : WfCtx ctx heap) (hinit : InitialHeap heap) (hrepr : c.Representable)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap)
      (psR : List Place), SweepLaw c (c.prog.bound c.ann L.rows) E ∧
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      RunStatesFit ctx c L E heap1 roots psR false ∧ RunStatesFit ctx c L E heap1 roots psR true := by
  obtain ⟨E, hEl, -, -, -, -, -, -⟩ := reference (hdet c) hrepr hset
  obtain ⟨roots, heap1, psR, hrp, -, -, -, hlen1, -, hpsR, hF, -⟩ :=
    start_roots hrep hwf hinit hrepr hset
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hR := Lemma.Bytes.readsLen_of_plan hrepr hset hEl.1 hEl.placedIn
  have hfits : ∀ sweep, RunStatesFit ctx c L E heap1 roots psR sweep := by
    intro sweep
    refine ⟨fun q h => ?_, fun _ st h => ?_⟩
    · obtain ⟨hb, hm, hq, es', henv', -, hc⟩ := loop0Inv_bytes hEl.1 hE hSupE hpsR.le (by omega) h
      refine ⟨⟨hb, hm, hq⟩, fun es π0 kept0 henv s hs => ?_⟩
      obtain rfl := answerEnv_es henv henv'
      exact runFits_steps (runInv_bytes (hdet c) hEl.1 hR hE hSupE (by omega) hc hs)
    · obtain ⟨hb, hm, hq, hp, -⟩ :=
        loop1Inv_bytes (hdet c) hEl.1 hEl.2.1 hE hSupE hpsR.le (by omega) h
      refine ⟨⟨hb, hm, hq, hp⟩, fun p π0 es hp' hpr henv => ?_⟩
      obtain ⟨hsub, hsw, h0⟩ :=
        loop1Inv_call (hdet c) hEl.1 hEl.2.1 hE hSupE hpsR.le (by omega) h hp' hpr henv
      refine ⟨fun kept0 s hs => runFits_steps (runInv_bytes (hdet c) hEl.1 hR hE hSupE (by omega) h0 hs),
        fun r es1 hr henv1 x w hw hx => ?_, fun r hr q hq => ?_⟩
      · obtain ⟨hd, -, hc⟩ := runPost_next hr henv1
        have hA1 : IsAnswer c es1 := hd.1
        have hsw1 : Swept c (Memo.ofEntries es1) π0 := by
          obtain ⟨new, hnew⟩ := hd.2.1
          refine Swept.mono ?_ hsw
          rw [hnew]
          exact ofEntries_le_append es new
        have hlesE := ofEntries_le_ref (hdet c) hA1 hEl.1 hd.2.2.1
        have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π := fun π hπ =>
          hEl.2.1 π (Swept.mono hlesE (swept_of_found hsw1 hw hπ))
        exact sweptByFit hEl.1 hE hSupE hA1 hd.2.2.1 hfound hx (by omega) (hc 0 h0)
      · refine loop1Inv_push_bytes (hdet c) hEl.1 hEl.2.1 hE hpsR.le h ?_ hq
        obtain ⟨-, -, -, -, -, ps, hps, hnd, hpsE, -⟩ := hr
        rw [hps.length_eq]
        exact places_le hEl.1 hnd hpsE
  exact ⟨E, roots, heap1, psR, hEl, hrp, hF, hfits false, hfits true⟩

/-- Every state of every loop of `total`, for every accepted request of a plan
(`TotalStatesFit`). -/
def TotalStatesBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → Setup c c.ann L →
    ∃ (E : List Entry) (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap)
      (psR : List Place), TotalLaw c (c.prog.bound c.ann L.rows) E ∧
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      TotalStatesFit ctx c L E heap1 roots psR

/-- Every state of every loop of `eval` and `sweep`, for every accepted request of a plan
(`RunStatesFit`). -/
def RunStatesBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → Setup c c.ann L →
    ∃ (E : List Entry) (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap)
      (psR : List Place), SweepLaw c (c.prog.bound c.ann L.rows) E ∧
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      RunStatesFit ctx c L E heap1 roots psR false ∧ RunStatesFit ctx c L E heap1 roots psR true

theorem totalStatesBytes (hdet : ∀ c, Determinism c) : TotalStatesBytes :=
  fun _ _ _ _ hrep hwf hinit hrepr hset => total_states_bytes hdet hrep hwf hinit hrepr hset

theorem runStatesBytes (hdet : ∀ c, Determinism c) : RunStatesBytes :=
  fun _ _ _ _ hrep hwf hinit hrepr hset => run_states_bytes hdet hrep hwf hinit hrepr hset

end Lemma.Machine
