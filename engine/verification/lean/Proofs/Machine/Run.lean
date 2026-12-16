module
public import Proofs.Machine.StepUse
public import Proofs.Machine.Stacks

/-! `run_place`. The loop keeps the state of `Abs` (the stack against the
reference answer `E`), and the heap, memo and stack of the Rust that stand for it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The stack of the Rust stands for the stack of `Abs`, the top first, and each item has a cursor
that its place may be stepped with in the heap and the memo. -/
def StackInv (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (stack : eval.stacks.PlaceStack) (ps : List Place) (B : Nat) : Prop :=
  StackOk stack B ∧
    List.Forall₂ (fun it π => PlaceRep ctx.program.exprs.nodes.val heap it.place π)
      (stackOf stack).reverse ps ∧
    ∀ it ∈ stackOf stack, CursorFrom ctx c L it.place heap memo it.cursor

/-- A cursor stays one that the place may be stepped with when the heap grows and the memo gets
entries. -/
theorem cursorFrom_mono {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {place : eval.outcome.Place}
    {heap heap' : eval.heap.Heap} {memo memo' : eval.outcome.Memo} {k : Usize}
    (h : CursorFrom ctx c L place heap memo k) (hext : HeapExtends heap heap')
    (hm : memo.entries.val <+: memo'.entries.val) : CursorFrom ctx c L place heap' memo' k := by
  cases h with
  | start => exact .start heap' memo'
  | need h0 henv hrep hst hext1 hm1 =>
    exact .need h0 henv hrep hst (HeapSpec.heapExtends_trans hext1 hext) (hm1.trans hm)

/-- The reads that the machine keeps beside the memo stand for the reads of the entries `es`: those
of each entry, in the order of the entries. -/
def KeptRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) (es : List Entry) : Prop :=
  List.Forall₂ (fun (rs : alloc.vec.Vec eval.outcome.Place) (e : Entry) =>
    List.Forall₂ (PlaceRep nodes heap) rs.val e.reads) kept.val es

/-- The reads kept: when the machine keeps them, those of the entries; otherwise as they were. -/
def KeptOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (keep : Bool)
    (kept0 kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) (es : List Entry) : Prop :=
  (keep = true → KeptRep nodes heap kept es) ∧ (keep = false → kept = kept0)

/-- The reads kept stand for theirs in a heap that extends the heap. -/
theorem keptRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {es : List Entry} (h : KeptRep nodes heap kept es) : KeptRep nodes heap' kept es :=
  h.imp (fun _ _ hr => placesMono hext hr)

theorem keptOk_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {keep : Bool}
    {kept0 kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {es : List Entry} (h : KeptOk nodes heap keep kept0 kept es) :
    KeptOk nodes heap' keep kept0 kept es :=
  ⟨fun hk => keptRep_mono hext (h.1 hk), h.2⟩

/-- What a run of the machine from a place has made: an answer that extends the entries before, in
places of the reference answer, with an entry for the place, in which every new entry is the place or
read by a later one. -/
def RunDone (c : Ctx) (E es0 es : List Entry) (π0 : Place) : Prop :=
  IsAnswer c es ∧ (∃ new, es = es0 ++ new) ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    HasEntry es π0 ∧ ∀ i e, es[i]? = some e → es0.length ≤ i → e.place = π0 ∨ ReadLater es i

open Classical in
/-- The rule adds at most `16 + 4 * longest` cells for each entry (a rule reads at most `longest`
distinct places, and its list has at most `longest` elements), and 16 for each place that it needs. -/
def CostOk (c : Ctx) (E : List Entry) : Prop :=
  ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → ∀ e ∈ es,
    16 + 4 * max e.reads.dedup.length e.outcome.listLen ≤ 16 + 4 * longest

open Classical in
/-- The bound that `CostOk` had for `longest = 2^30 - 1`, which every `longest` up to that keeps. -/
theorem CostOk.le_old {c : Ctx} {E : List Entry} (h : CostOk c E) :
    ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → ∀ e ∈ es,
      16 + 4 * max e.reads.dedup.length e.outcome.listLen ≤ 2 ^ 32 + 2 ^ 24 := by
  intro es hes hsub e he
  have := h es hes hsub e he
  unfold longest at this
  omega

/-- A place of an answer costs at most `2^29` cells to read the value that the request supplies or
to make the arguments, positions and factors of an application or a unit (`suppliedCost`,
`shapeCost`; a place is a `given` or an application or a unit, so one of the two is 0): it is
charged for the place when its rule is done, and once for each time it needs another place (that
is, once for the entry and once for the push of the entry, at most `2 * 2^29` for each entry). -/
def PlaceCostOk (c : Ctx) (E : List Entry) : Prop :=
  ∀ e ∈ E, suppliedCost c e.place + shapeCost e.place ≤ 2 ^ 29

/-- The bound that `PlaceCostOk` had: `2^30`. -/
theorem PlaceCostOk.le_old {c : Ctx} {E : List Entry} (h : PlaceCostOk c E) :
    ∀ e ∈ E, suppliedCost c e.place + shapeCost e.place ≤ 2 ^ 30 := by
  intro e he
  have := h e he
  omega

/-- The cells that the places of entries cost to read the values that the request supplies, together:
the sum of `suppliedCost` over the entries. -/
noncomputable def supSum (c : Ctx) (es : List Entry) : Nat :=
  (es.map fun e => suppliedCost c e.place).sum

theorem supSum_append (c : Ctx) (es es' : List Entry) :
    supSum c (es ++ es') = supSum c es + supSum c es' := by
  simp [supSum, List.map_append, List.sum_append]

theorem supSum_snoc (c : Ctx) (es : List Entry) (e : Entry) :
    supSum c (es ++ [e]) = supSum c es + suppliedCost c e.place := by
  simp [supSum, List.map_append, List.sum_append]

/-- A place of an answer costs at most `2 * largest` cells for its shape (`shapeCost`). -/
def ShapeCostOk (E : List Entry) : Prop :=
  ∀ e ∈ E, shapeCost e.place ≤ 2 * largest

/-- The supplied values that the entries of an answer within the answer of reference read add up
to at most what those of the answer of reference read: the places are distinct places of it. -/
theorem supSum_le_ref {c : Ctx} {E es : List Entry}
    (hes : (es.map (·.place)).Nodup) (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) :
    supSum c es ≤ supSum c E := by
  have h1 : supSum c es = ((es.map (·.place)).map fun π => suppliedCost c π).sum := by
    simp [supSum, List.map_map, Function.comp_def]
  have h2 : supSum c E = ((E.map (·.place)).map fun π => suppliedCost c π).sum := by
    simp [supSum, List.map_map, Function.comp_def]
  rw [h1, h2]
  have hs : (es.map (·.place)) ⊆ (E.map (·.place)) := by
    intro π hπ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
    obtain ⟨e', he', hp⟩ := hsub e he
    exact List.mem_map.mpr ⟨e', he', hp⟩
  obtain ⟨K', hp, hsb⟩ := hes.subperm hs
  rw [← (hp.map _).sum_eq]
  exact (hsb.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- A subanswer inherits the expanded request budget of its reference answer. -/
theorem supSum_le_of_ref {c : Ctx} {E es : List Entry} (hA : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) {cells : Nat}
    (hSupE : supSum c E ≤ cells) :
    supSum c es ≤ cells :=
  le_trans (supSum_le_ref hA.1 hsub) hSupE

/-- The supplied values of an answer that extends another add up to theirs and those of the new
entries. -/
theorem supSum_ext {c : Ctx} {es es' : List Entry} (h : ∃ new, es' = es ++ new) :
    supSum c es ≤ supSum c es' := by
  obtain ⟨new, rfl⟩ := h
  rw [supSum_append]
  omega

/-- The supplied value of each place of an answer is at most `2^29` cells (`PlaceCostOk`), so the
supplied values of `n` entries add up to at most `2^29 * n`. -/
theorem supSum_le_mul {c : Ctx} {E es : List Entry} (hPC : PlaceCostOk c E)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) :
    supSum c es ≤ 2 ^ 29 * es.length := by
  unfold supSum
  induction es with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih (fun e he => hsub e (List.mem_cons_of_mem _ he))
    obtain ⟨e', he', hp⟩ := hsub x List.mem_cons_self
    have h2 := hPC e' he'
    rw [hp] at h2
    omega

/-- What the cost of the places of a plan needs (a statement of `Representable`, see the report of
the package): for every accepted request, every answer of the program in which each entry is for a
swept place or read by a later one has `PlaceCostOk` (the request and the program are of the size
that `Representable` says). -/
def PlaceCostBound : Prop :=
  ∀ (c : Ctx) (L : Limits), c.Representable → Setup c c.ann L → ∀ E : List Entry, IsAnswer c E →
    (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) → PlaceCostOk c E

/-- Cells per completed entry, per live dependency and for all supplied values. -/
structure RunRates where
  entry : Nat
  push : Nat
  supplied : Nat

def RunRates.native : RunRates :=
  ⟨2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28, 16 + 2 ^ 29 + 2 ^ 21, 2 ^ 40⟩

open Classical in
/-- On completion the entry absorbs the charge for its stack slot. The supplied
value is charged separately, once per distinct finished place. -/
structure RunRates.Valid (r : RunRates) (c : Ctx) (E : List Entry) : Prop where
  need : ∀ e ∈ E, 16 + suppliedCost c e.place + shapeCost e.place ≤ r.push
  done : ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) →
    ∀ e ∈ es, r.push + 16 + 4 * max e.reads.dedup.length e.outcome.listLen +
      shapeCost e.place ≤ r.entry
  values : supSum c E ≤ r.supplied

theorem RunRates.native_valid {c : Ctx} {E : List Entry}
    (cost : CostOk c E) (place : PlaceCostOk c E) (shape : ShapeCostOk E)
    (values : supSum c E ≤ 2 ^ 40) : RunRates.native.Valid c E := by
  refine ⟨?_, ?_, values⟩
  · intro e he
    have := place e he
    simp only [native]
    omega
  · intro es ans sub e he
    obtain ⟨f, hf, eq⟩ := sub e he
    have hs := shape f hf
    rw [eq] at hs
    have hc := cost es ans sub e he
    unfold largest at hs
    unfold longest at hc
    simp only [native]
    omega

/-- The state of the loop of `run_place`. -/
def RunInv (ctx : eval.context.Ctx) (c : Ctx) [RunLayout c] (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place) (keep : Bool)
    (kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack) (rates : RunRates := .native) : Prop :=
  ∃ (es : List Entry) (ps : List Place) (is : List Nat), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length ≤
      heap0.cells.val.length + rates.entry * (es.length - es0.length) +
        (supSum c es - supSum c es0) + rates.push * ps.length ∧
    AnswerEnv ctx st.1 c L st.2.1 es ∧ Abs c E es0 es π0 ps is ∧
    StackInv ctx c L st.1 st.2.1 st.2.2.2 ps E.length ∧
    KeptOk ctx.program.exprs.nodes.val st.1 keep kept0 st.2.2.1 es

/-- What the loop ends with, the reads kept included. -/
def RunPostK (ctx : eval.context.Ctx) (c : Ctx) [RunLayout c] (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place) (keep : Bool)
    (kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (r : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (rates : RunRates := .native) : Prop :=
  ∃ es, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + rates.entry * (es.length - es0.length) +
      (supSum c es - supSum c es0) ∧
    AnswerEnv ctx r.1 c L r.2.1 es ∧ RunDone c E es0 es π0 ∧
    KeptOk ctx.program.exprs.nodes.val r.1 keep kept0 r.2.2 es

/-- What the loop ends with. -/
def RunPost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place)
    (r : eval.heap.Heap × eval.outcome.Memo) (rates : RunRates := .native) : Prop :=
  ∃ es, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + rates.entry * (es.length - es0.length) +
      (supSum c es - supSum c es0) ∧
    AnswerEnv ctx r.1 c L r.2 es ∧ RunDone c E es0 es π0

/-- The measure of the loop: the entries not yet made, and then the room on the stack. -/
def RunMeasure (E : List Entry)
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack) : Nat :=
  (E.length - st.2.1.entries.val.length) * (E.length + 1) + (E.length - st.2.2.2.top.val)

theorem stackInv_pop {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {stack : eval.stacks.PlaceStack} {B : Nat} {p' : Place}
    {ps' : List Place} (h : StackInv ctx c L heap memo stack (p' :: ps') B)
    {r : eval.stacks.Pending × eval.stacks.PlaceStack}
    (hr1 : r.2.items = stack.items) (hr2 : r.2.top.val + 1 = stack.top.val)
    (hr3 : stackOf stack = stackOf r.2 ++ [r.1]) :
    PlaceRep ctx.program.exprs.nodes.val heap r.1.place p' ∧
      CursorFrom ctx c L r.1.place heap memo r.1.cursor ∧ StackInv ctx c L heap memo r.2 ps' B := by
  obtain ⟨hok, hrep, hcur⟩ := h
  rw [hr3] at hcur
  rw [hr3, List.reverse_append, List.reverse_singleton, List.singleton_append] at hrep
  have := List.forall₂_cons.mp hrep
  refine ⟨this.1, hcur _ (List.mem_append_right _ (List.mem_singleton_self _)), ⟨?_, this.2,
    fun it hit => hcur it (List.mem_append_left _ hit)⟩⟩
  unfold StackOk at hok ⊢
  rw [hr1]
  omega

/-- The stack is kept when the heap grows and the memo gets entries. -/
theorem stackInv_mono {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {heap heap' : eval.heap.Heap}
    {memo memo' : eval.outcome.Memo} {stack : eval.stacks.PlaceStack} {ps : List Place} {B : Nat}
    (h : StackInv ctx c L heap memo stack ps B) (hext : HeapExtends heap heap')
    (hm : memo.entries.val <+: memo'.entries.val) : StackInv ctx c L heap' memo' stack ps B :=
  ⟨h.1, h.2.1.imp (fun _ _ hr => placeMono hext hr),
    fun it hit => cursorFrom_mono (h.2.2 it hit) hext hm⟩

theorem stackInv_push2 {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {s s1 s2 : eval.stacks.PlaceStack} {B : Nat} {ps : List Place}
    {p q : eval.stacks.Pending} {p' q' : Place} (h : StackInv ctx c L heap memo s ps B)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p.place p')
    (hpc : CursorFrom ctx c L p.place heap memo p.cursor)
    (hq : PlaceRep ctx.program.exprs.nodes.val heap q.place q')
    (hqc : CursorFrom ctx c L q.place heap memo q.cursor) (h1 : stackOf s1 = stackOf s ++ [p])
    (hs2 : StackOk s2 B) (h2 : stackOf s2 = stackOf s1 ++ [q]) :
    StackInv ctx c L heap memo s2 (q' :: p' :: ps) B := by
  refine ⟨hs2, ?_, ?_⟩
  · rw [h2, h1, List.append_assoc, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    exact List.Forall₂.cons hq (List.Forall₂.cons hp h.2.1)
  · rw [h2, h1]
    intro it hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with (hit | rfl) | rfl
    · exact h.2.2 it hit
    · exact hpc
    · exact hqc

end Lemma.Machine
