module
public import Proofs.Machine.Named
public import Proofs.Machine.Stacks

/-! `run_place`. The loop keeps the state of `Abs` (the stack against the
reference answer `E`), and the heap, memo and stack of the Rust that stand for it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The stack of the Rust stands for the stack of `Abs`, the top first, and each item has a cursor
that its place may be stepped with in the heap and the memo, with what is found of the paths. -/
def StackInv (model : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (named : eval.paths.NamedPaths) (stack : eval.stacks.PlaceStack)
    (ps : List Place) (B : Nat) : Prop :=
  StackOk stack B ∧
    List.Forall₂ (fun it π => PlaceRep ctx.program.exprs.nodes.val heap it.place π)
      (stackOf stack).reverse ps ∧
    ∀ it ∈ stackOf stack, model.Cursor ctx c it.place heap memo named it.cursor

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

/-- Cells per completed entry, per live dependency and for all supplied values. -/
structure RunRates where
  entry : Nat
  push : Nat
  supplied : Nat

open Classical in
/-- On completion the entry absorbs the charge for its stack slot. The supplied
value is charged separately, once per distinct finished place. -/
structure RunRates.Valid (r : RunRates) (c : Ctx) (E : List Entry) : Prop where
  need : ∀ e ∈ E, 18 + suppliedCost c e.place + shapeCost e.place ≤ r.push
  done : ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) →
    ∀ e ∈ es, r.push + 18 + 4 * max e.reads.dedup.length e.outcome.listLen +
      shapeCost e.place ≤ r.entry
  values : supSum c E ≤ r.supplied

/-- The work of a run against the answer of reference `E`, at most `W`: the entries, the rows of
a list or a table times the parts of a key, and the places that a rule reads with the cost of a
supplied value. A check of the machine that stops is of a quantity within these. -/
structure WorkFor (c : Ctx) (E : List Entry) (W : Nat) : Prop where
  len : E.length ≤ W
  rows : ∀ e ∈ E, e.outcome.listLen * (c.prog.maxKey + 1) ≤ W
  reads : ∀ e ∈ E, e.reads.length + suppliedCost c e.place ≤ W
  requestIndex : c.requestIndex ≤ W
  program : planWork c.prog c.ann ≤ W

/-- The machine stops for the indices, and the work is more than a 64th of them. -/
def Stopped (W : Nat) (s : eval.storage.Stop) : Prop := s = .Index ∧ stepRoom < W

/-- What the machine holds besides the heap, the memo and the stack is kept by a run, but for what
is found of the paths, which grows, and the reads kept. -/
def TrailKept (model : NamedModel) (t0 t : eval.machine.Trail) : Prop :=
  t.keep = t0.keep ∧ t.key = t0.key ∧ model.Ext t0.named t.named

/-- The state of the loop of `run_place`. -/
def RunInv (model : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place) (trail0 : eval.machine.Trail)
    (rates : RunRates)
    (st : eval.heap.Heap × eval.outcome.Memo × eval.machine.Trail × eval.stacks.PlaceStack) :
    Prop :=
  ∃ (es : List Entry) (ps : List Place) (is : List Nat), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length + model.size trail0.named ≤
      heap0.cells.val.length + model.size st.2.2.1.named +
        rates.entry * (es.length - es0.length) + (supSum c es - supSum c es0) +
        rates.push * ps.length ∧
    AnswerEnv ctx st.1 c st.2.1 es ∧ Abs c E es0 es π0 ps is ∧
    StackInv model ctx c st.1 st.2.1 st.2.2.1.named st.2.2.2 ps E.length ∧
    KeptOk ctx.program.exprs.nodes.val st.1 trail0.keep trail0.reads st.2.2.1.reads es ∧
    TrailKept model trail0 st.2.2.1 ∧
    model.Inv ctx c st.1 (Memo.ofEntries es) st.2.2.1.named

/-- What the loop ends with. -/
def RunPost (model : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place) (trail0 : eval.machine.Trail)
    (rates : RunRates) (r : eval.heap.Heap × eval.outcome.Memo × eval.machine.Trail) : Prop :=
  ∃ es, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length + model.size trail0.named ≤
      heap0.cells.val.length + model.size r.2.2.named +
        rates.entry * (es.length - es0.length) + (supSum c es - supSum c es0) ∧
    AnswerEnv ctx r.1 c r.2.1 es ∧ RunDone c E es0 es π0 ∧
    KeptOk ctx.program.exprs.nodes.val r.1 trail0.keep trail0.reads r.2.2.reads es ∧
    TrailKept model trail0 r.2.2 ∧ model.Inv ctx c r.1 (Memo.ofEntries es) r.2.2.named

/-- The measure of the loop: the entries not yet made, and then the room on the stack. -/
def RunMeasure (E : List Entry)
    (st : eval.heap.Heap × eval.outcome.Memo × eval.machine.Trail × eval.stacks.PlaceStack) : Nat :=
  (E.length - st.2.1.entries.val.length) * (E.length + 1) + (E.length - st.2.2.2.top.val)

theorem stackInv_pop {model : NamedModel} {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {named : eval.paths.NamedPaths} {stack : eval.stacks.PlaceStack}
    {B : Nat} {p' : Place}
    {ps' : List Place} (h : StackInv model ctx c heap memo named stack (p' :: ps') B)
    {r : eval.stacks.Pending × eval.stacks.PlaceStack}
    (hr1 : r.2.items = stack.items) (hr2 : r.2.top.val + 1 = stack.top.val)
    (hr3 : stackOf stack = stackOf r.2 ++ [r.1]) :
    PlaceRep ctx.program.exprs.nodes.val heap r.1.place p' ∧
      model.Cursor ctx c r.1.place heap memo named r.1.cursor ∧
      StackInv model ctx c heap memo named r.2 ps' B := by
  obtain ⟨hok, hrep, hcur⟩ := h
  rw [hr3] at hcur
  rw [hr3, List.reverse_append, List.reverse_singleton, List.singleton_append] at hrep
  have := List.forall₂_cons.mp hrep
  refine ⟨this.1, hcur _ (List.mem_append_right _ (List.mem_singleton_self _)), ⟨?_, this.2,
    fun it hit => hcur it (List.mem_append_left _ hit)⟩⟩
  unfold StackOk at hok ⊢
  rw [hr1]
  omega

/-- The stack is kept when the heap grows, the memo gets entries and more is found. -/
theorem stackInv_mono {model : NamedModel} {ctx : eval.context.Ctx} {c : Ctx}
    {heap heap' : eval.heap.Heap} {memo memo' : eval.outcome.Memo}
    {named named' : eval.paths.NamedPaths} {stack : eval.stacks.PlaceStack} {ps : List Place}
    {B : Nat} (h : StackInv model ctx c heap memo named stack ps B) (hext : HeapExtends heap heap')
    (hm : memo.entries.val <+: memo'.entries.val) (hn : model.Ext named named') :
    StackInv model ctx c heap' memo' named' stack ps B :=
  ⟨h.1, h.2.1.imp (fun _ _ hr => Lemma.Link.HeapSpec.heapExtends_place hext hr),
    fun it hit => model.cursor_mono (h.2.2 it hit) hext hm hn⟩

theorem stackInv_push2 {model : NamedModel} {ctx : eval.context.Ctx} {c : Ctx}
    {heap : eval.heap.Heap} {memo : eval.outcome.Memo} {named : eval.paths.NamedPaths}
    {s s1 s2 : eval.stacks.PlaceStack} {B : Nat} {ps : List Place}
    {p q : eval.stacks.Pending} {p' q' : Place}
    (h : StackInv model ctx c heap memo named s ps B)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p.place p')
    (hpc : model.Cursor ctx c p.place heap memo named p.cursor)
    (hq : PlaceRep ctx.program.exprs.nodes.val heap q.place q')
    (hqc : model.Cursor ctx c q.place heap memo named q.cursor)
    (h1 : stackOf s1 = stackOf s ++ [p])
    (hs2 : StackOk s2 B) (h2 : stackOf s2 = stackOf s1 ++ [q]) :
    StackInv model ctx c heap memo named s2 (q' :: p' :: ps) B := by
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
