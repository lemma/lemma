module
public import Proofs.Bytes.CellRanges
public import Proofs.Machine.Reps
public import Proofs.Steps.ListsDown
public import Proofs.Bytes.MemoSlots

/-! What the rule of a place starts from is kept when the heap grows: the
representation of the request, the context, and the memo (`StepEnv`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir

theorem reqFactorFun {heap : eval.heap.Heap} {f : eval.request.ReqFactor}
    {a b : Key × Nat × Nat × Int} (h : ReqFactorRep heap f a) (h' : ReqFactorRep heap f b) : a = b := by
  obtain ⟨hp, hm, hu, he⟩ := h
  obtain ⟨hp', hm', hu', he'⟩ := h'
  exact Prod.ext (pathFun hp _ hp') (Prod.ext (natRep_fun hm hm')
    (Prod.ext (natRep_fun hu hu') (intRep_fun he he')))

theorem reqValFun {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals heap i x) : ∀ y, ReqValRep vals heap i y → x = y := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ∀ y, ReqValRep vals heap i y → x = y)
    (motive_2 := fun a b _ => ∀ b', List.Forall₂ (ReqValRep vals heap) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'; rfl
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r q h hv hq y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' hv' hq' => rw [h] at h'; cases h'; rw [← hq, ← hq']
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i v ps h hp' y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' hp'' => rw [h] at h'; cases h'; rw [← hp', ← hp'']
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r v n fs h hv hq hf y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' hv' hq' hf' =>
      rw [h] at h'; cases h'
      rw [← hq, ← hq', forall₂_fun (R := ReqFactorRep heap) (fun _ _ _ hx hy => reqFactorFun hx hy) hf hf']
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i r u n h hv hq y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' hv' hq' => rw [h] at h'; cases h'; rw [← hq, ← hq']
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i a b x y h hx hy ihx ihy z hz
    cases hz with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' hx' hy' => rw [h] at h'; cases h'; rw [ihx _ hx', ihy _ hy']
    | list h' => rw [h] at h'; cases h'
    | rows h' => rw [h] at h'; cases h'
  · intro i v items h hi ih y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' hi' => rw [h] at h'; cases h'; rw [ih _ hi']
    | rows h' => rw [h] at h'; cases h'
  · intro i n nl h hn y hy
    cases hy with
    | bool h' => rw [h] at h'; cases h'
    | num h' => rw [h] at h'; cases h'
    | text h' => rw [h] at h'; cases h'
    | amount h' => rw [h] at h'; cases h'
    | ratio h' => rw [h] at h'; cases h'
    | range h' => rw [h] at h'; cases h'
    | list h' => rw [h] at h'; cases h'
    | rows h' hn' => rw [h] at h'; cases h'; rw [natRep_fun hn hn']
  · intro b h'; cases h'; rfl
  · intro a b l1 l2 h1 h2 ih1 ih2 b' h'
    cases h' with
    | cons h1' h2' => rw [ih1 _ h1', ih2 _ h2']

/-- The request stands for the same keys when cells are added to the heap. -/
theorem requestRep_mono {heap heap' : eval.heap.Heap} (hext : HeapExtends heap heap')
    (hw : PartsBelow heap)
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (hr : RequestRep heap rq f)
    (hrq : WfRequest heap rq) : RequestRep heap' rq f := by
  refine ⟨fun e he => ?_, fun k x => ⟨fun hf => ?_, fun hex => ?_⟩, hr.2.2⟩
  · obtain ⟨k, x, h1, h2⟩ := hr.1 e he
    exact ⟨k, x, pathMono hext h1, heapExtends_reqVal hext h2⟩
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := (hr.2.1 k x).mp hf
    refine ⟨i, e, hi, pathMono hext h1, ?_, heapExtends_reqVal hext h3⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (pathDown hext hw hpath (hrq.2 e' (List.mem_of_getElem? he')).1)
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := hex
    have hein : e ∈ rq.entries.val := List.mem_of_getElem? hi
    obtain ⟨k0, x0, hk0, hx0⟩ := hr.1 e hein
    have hkk : k0 = k := pathFun (pathMono hext hk0) _ h1
    subst hkk
    have hxx : x0 = x := reqValFun (heapExtends_reqVal hext hx0) _ h3
    subst hxx
    refine (hr.2.1 k0 x0).mpr ⟨i, e, hi, hk0, ?_, hx0⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (pathMono hext hpath)

theorem wfRequest_mono {heap heap' : eval.heap.Heap} (hext : HeapExtends heap heap')
    {rq : eval.request.Request} (h : WfRequest heap rq) : WfRequest heap' rq :=
  ⟨h.1, fun e he => ⟨lt_of_lt_of_le (h.2 e he).1 hext.length_le, (h.2 e he).2⟩⟩

/-- The context stands for the same context when cells are added to the heap. -/
theorem ctxRep_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    (hext : HeapExtends heap heap') (hw : WfCtx ctx heap) (h : CtxRep ctx heap c) :
    CtxRep ctx heap' c :=
  ⟨h.1, h.2.1, requestRep_mono hext hw.2.2.1.2.1 h.2.2 hw.2.2.2.1⟩

theorem wfCtx_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap')
    (hw' : WfHeap ctx.program.exprs.nodes.val heap') (hw : WfCtx ctx heap) :
    WfCtx ctx heap' :=
  ⟨hw.1, hw.2.1, hw', wfRequest_mono hext hw.2.2.2.1, hw.2.2.2.2⟩

theorem memoRep_mono' {c : Ctx} {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {m : eval.outcome.Memo} {es : List Entry}
    (h : MemoRep c nodes heap m es) : MemoRep c nodes heap' m es :=
  heapExtends_memo hext h

open Lemma.Bytes QuerySearch

/-- The placed machine uses the same loop in both layouts. The short
layout uses the actual lengths of the backing vectors at each call. -/
class RunLayout (c : Ctx) where
  isolated : Bool

instance (priority := low) RunLayout.native (c : Ctx) : RunLayout c := ⟨false⟩

abbrev RunLayout.request (c : Ctx) : RunLayout c := ⟨true⟩

/-- The active stack and the placed queue can each reserve the entry
allowance. This transient limit counts them both. -/
abbrev RunLayout.reserve (c : Ctx) [layout : RunLayout c] : Nat :=
  if layout.isolated then Usize.max - AddressWidth.w32.roomLimit / (Room.bCell / 2) else 2 ^ 45

theorem RunLayout.minimum (c : Ctx) [layout : RunLayout c] : 3 * 2 ^ 30 + 64 ≤ RunLayout.reserve c := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  change 3 * 2 ^ 30 + 64 ≤ if layout.isolated then Usize.max - 11184810 else 2 ^ 45
  split <;> omega

/-- A concrete step at the cursor-zero call obtained by replay. -/
def PlacedStepWrites (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) : Prop :=
  ∀ {heap memo es p π s h E}, StepEnv ctx heap c L memo es → IsAnswer c es → IsAnswer c E →
    (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) →
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → (∃ e ∈ E, e.place = π) →
    StepSide c (Memo.ofEntries es) π → PlaceRep ctx.program.exprs.nodes.val heap p π →
    HeapRanges heap → eval.steps.step ctx heap memo p 0#usize = ok (s,h) →
    HeapExtends heap h → WfHeap ctx.program.exprs.nodes.val h → CellsSmall h →
    h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit → HeapRanges h

/-- Only three operations can add heap cells while traversing the placed queue. -/
structure PlacedWrites (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) : Prop where
  room : ∀ {h}, WfHeap ctx.program.exprs.nodes.val h → HeapRanges h →
    h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit → HeapStepRoom h
  step : PlacedStepWrites ctx c L
  elements : ∀ {heap places f op b v n h result},
    WfHeap ctx.program.exprs.nodes.val heap → HeapRanges heap →
    eval.machine.add_element_places_loop heap places f op b v n 0#usize = ok (h,result) →
    h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit → HeapRanges h
  value : ∀ {heap memo places p h result},
    WfHeap ctx.program.exprs.nodes.val heap → HeapRanges heap →
    eval.machine.add_value_places ctx heap memo places p = ok (h,result) →
    h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit → HeapRanges h

abbrev RunLayout.input (ctx : eval.context.Ctx) (c : Ctx) [layout : RunLayout c] (L : Limits) : Prop :=
  if layout.isolated then
    StepInput c ∧ Room.Lmax c.prog c.ann L.rows * (1 + Room.κ c.prog) < Usize.max ∧
      PlacedWrites ctx c L
  else c.Representable

abbrev RunLayout.room (c : Ctx) [layout : RunLayout c] (h : eval.heap.Heap) : Prop :=
  if layout.isolated then HeapStepRoom h ∧ HeapRanges h else HeapRoom h

theorem RunLayout.room_of {ctx : eval.context.Ctx} {c : Ctx} [layout : RunLayout c] {L : Limits}
    {prior h : eval.heap.Heap} (input : RunLayout.input ctx c L) (before : RunLayout.room c prior)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (len : h.cells.val.length + RunLayout.reserve c ≤ Usize.max)
    (writes : PlacedWrites ctx c L → HeapRanges prior →
      h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit → HeapRanges h) :
    RunLayout.room c h := by
  unfold RunLayout.room at before ⊢
  unfold RunLayout.input at input
  unfold RunLayout.reserve at len
  split <;> rename_i eq
  · rw [ite_eq_left eq] at input len before
    have used : h.cells.val.length * (Room.bCell / 2) ≤ AddressWidth.w32.roomLimit := by
      simp only [AddressWidth.roomLimit, AddressWidth.bits, Room.bCell] at len ⊢
      omega
    have ranges := writes input.2.2 before.2 used
    exact ⟨input.2.2.room wf ranges used, ranges⟩
  · rw [ite_eq_right eq] at len
    exact len

/-- What a rule of the machine starts from: `StepEnv`, with the memo of the Rust for an answer `es`
of `c`, whose index has between twice and four times as many slots as entries, and at least 16
(`MemoDoubled`: the memo of the machine only pushes). The machine runs every rule from the memo of
an answer. -/
def AnswerEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) [RunLayout c] (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ RunLayout.input ctx c L ∧ c.δ = δRust ∧ Setup c c.ann L ∧
    MemoRep c ctx.program.exprs.nodes.val heap memo es ∧ IsAnswer c es ∧ RunLayout.room c heap ∧
    CellsSmall heap ∧ Lemma.Bytes.MemoDoubled memo

/-- The memo of an answer is a memo that a rule starts from. -/
theorem AnswerEnv.step {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} [RunLayout c] {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : AnswerEnv ctx heap c L memo es) :
    StepEnv ctx heap c L memo es := by
  have input := h.2.2.1
  have room := h.2.2.2.2.2.2.2.1
  unfold RunLayout.input at input
  unfold RunLayout.room at room
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, memoEntriesRep_of_memoRep h.2.2.2.2.2.1,
    memoOk_of_answer h.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.1⟩
  · split at input
    · exact input.1
    · exact .of_representable input
  · split at room
    · exact room.1
    · exact Or.inl room

/-- The index of the memo of an answer is `MemoDoubled`. -/
theorem AnswerEnv.doubled {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} [RunLayout c] {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : AnswerEnv ctx heap c L memo es) :
    Lemma.Bytes.MemoDoubled memo :=
  h.2.2.2.2.2.2.2.2.2

end Lemma.Machine
