module
public import Proofs.Machine.StepUse
public import Proofs.Machine.Stacks

/-! Package M (the machine): `run_place`. The loop keeps the state of `Abs` (the stack against the
reference answer `E`), and the heap, memo and stack of the Rust that stand for it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The stack of the Rust stands for the stack of `Abs`, the top first. -/
def StackInv (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (stack : eval.stacks.PlaceStack) (ps : List Place) (B : Nat) : Prop :=
  StackOk stack B ∧ List.Forall₂ (PlaceRep nodes cells) (stackOf stack).reverse ps

/-- What a run of the machine from a place has made: an answer that extends the entries before, in
places of the reference answer, with an entry for the place, in which every new entry is the place or
read by a later one. -/
def RunDone (c : Ctx) (E es0 es : List Entry) (π0 : Place) : Prop :=
  IsAnswer c es ∧ (∃ new, es = es0 ++ new) ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    HasEntry es π0 ∧ ∀ i e, es[i]? = some e → es0.length ≤ i → e.place = π0 ∨ ReadLater es i

/-- The sources that the `index` places of the entries make: each is a pair of rows. The
entry of an answer `es` has the pairs of its place with the outcomes that `es` gives to the places it
reads. -/
noncomputable def pairsSum (es : List Entry) : Nat :=
  (es.map fun e => pairsMade (Memo.ofEntries es) e.reads e.place e.outcome).sum

/-- `pairsMade` looks at the memo only at the places that the rule reads. -/
theorem pairsMade_congr {M M' : Memo} {rs : List Place} (h : ∀ r ∈ rs, M r = M' r) (π : Place)
    (o : Outcome) : pairsMade M rs π o = pairsMade M' rs π o := by
  unfold pairsMade
  split
  · congr 1
    apply List.filter_congr
    intro s _
    have hiff : (∀ r ∈ rs, ∀ t ∈ ((M r).map Outcome.sources).getD [], s ≠ t) ↔
        (∀ r ∈ rs, ∀ t ∈ ((M' r).map Outcome.sources).getD [], s ≠ t) := by
      constructor
      · intro hh r hr
        rw [← h r hr]
        exact hh r hr
      · intro hh r hr
        rw [h r hr]
        exact hh r hr
    exact decide_eq_decide.mpr (and_congr Iff.rfl hiff)
  · rfl

/-- In an answer, the outcomes that an extension gives to the places an entry reads are the
outcomes that the answer gave. -/
theorem ofEntries_reads_ext {c : Ctx} {a b : List Entry} (h : IsAnswer c (a ++ b)) {i : Nat}
    {e : Entry} (hi : a[i]? = some e) : ∀ r ∈ e.reads, Memo.ofEntries (a ++ b) r = Memo.ofEntries a r := by
  intro r hr
  have hia : i < a.length := (List.getElem?_eq_some_iff.mp hi).1
  have hab : (a ++ b)[i]? = some e := by rw [List.getElem?_append_left hia]; exact hi
  obtain ⟨x, hx⟩ := (h.2 i e hab).defd r hr
  have htake : (a ++ b).take i = a.take i := List.take_append_of_le_length hia.le
  rw [htake] at hx
  rw [Memo.ofEntries_prefix (es := a ++ b) (i := i) (by rw [htake]; exact hx), Memo.ofEntries_prefix hx]

theorem pairsSum_append {c : Ctx} (a b : List Entry) (h : IsAnswer c (a ++ b)) :
    pairsSum (a ++ b) = pairsSum a +
      (b.map fun e => pairsMade (Memo.ofEntries (a ++ b)) e.reads e.place e.outcome).sum := by
  unfold pairsSum
  rw [List.map_append, List.sum_append]
  congr 1
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact pairsMade_congr (ofEntries_reads_ext h hi) _ _

theorem pairsSum_snoc {c : Ctx} (a : List Entry) (e : Entry) (h : IsAnswer c (a ++ [e])) :
    pairsSum (a ++ [e]) = pairsSum a + pairsMade (Memo.ofEntries a) e.reads e.place e.outcome := by
  rw [pairsSum_append a [e] h]
  have hi : (a ++ [e])[a.length]? = some e := by simp
  have hd := (h.2 a.length e hi).defd
  have hc : ∀ r ∈ e.reads, Memo.ofEntries (a ++ [e]) r = Memo.ofEntries a r := by
    intro r hr
    obtain ⟨x, hx⟩ := hd r hr
    have hx' : Memo.ofEntries (a ++ [e]) r = some x := Memo.ofEntries_prefix hx
    rw [List.take_left] at hx
    rw [hx', hx]
  simp [pairsMade_congr hc]

theorem pairsSum_le_of_ext {c : Ctx} {es0 es : List Entry} (hA : IsAnswer c es)
    (h : ∃ new, es = es0 ++ new) : pairsSum es0 ≤ pairsSum es := by
  obtain ⟨new, rfl⟩ := h
  rw [pairsSum_append es0 new hA]
  omega

open Classical in
/-- The pairs that the `index` places of an answer make are at most `2^41` (the pairs of a plan are
bounded by `2^40` by `TooLarge`, and an answer has an entry for a place once): each pair costs 2 cells,
so the pairs add at most `2^42` to the heap, once for an answer. Not proven here: it is the
premise of the machine that the bound of the pairs (a later package) gives. -/
def PairsOk (c : Ctx) (E : List Entry) : Prop :=
  ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → pairsSum es ≤ 2 ^ 41

/-- What the bound of the pairs of a plan gives (a later package): for every accepted request, every
answer of the program in which each entry is for a swept place or read by a later one has
`PairsOk`. -/
def PairsBound : Prop :=
  ∀ (c : Ctx) (L : Limits), Setup c c.ann L → ∀ E : List Entry, IsAnswer c E →
    (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) → PairsOk c E

open Classical in
/-- The rule adds at most `2^32 + 2^24` cells for each entry (a rule reads at most `|E| + 2^21`
distinct places, and its list has at most `2^30` elements), and 16 for each place that it needs. -/
def CostOk (c : Ctx) (E : List Entry) : Prop :=
  ∀ es : List Entry, IsAnswer c es → (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) → ∀ e ∈ es,
    16 + 4 * max e.reads.dedup.length e.outcome.listLen ≤ 2 ^ 32 + 2 ^ 24

/-- A place of an answer costs at most `2^30` cells to read the value that the request supplies and to
make the arguments, positions and factors of an application or a unit (`suppliedCost`, `shapeCost`):
it is charged for the place when its rule is done, and once for each time it needs another place
(that is, once for the entry and once for the push of the entry, at most `2 * 2^30` for each entry). -/
def PlaceCostOk (c : Ctx) (E : List Entry) : Prop :=
  ∀ e ∈ E, suppliedCost c e.place + shapeCost e.place ≤ 2 ^ 30

/-- What the cost of the places of a plan needs (a statement of `Representable`, see the report of
the package): for every accepted request, every answer of the program in which each entry is for a
swept place or read by a later one has `PlaceCostOk` (the request and the program are of the size
that `Representable` says). -/
def PlaceCostBound : Prop :=
  ∀ (c : Ctx) (L : Limits), c.Representable → Setup c c.ann L → ∀ E : List Entry, IsAnswer c E →
    (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) → PlaceCostOk c E

/-- The state of the loop of `run_place`: the heap has grown by the cost of the new entries and
`16 + 2^30` for each place on the stack (a place is pushed once, and has an entry when it leaves). An
entry costs at most `2^32 + 2^24` for the reads and the list of its rule, `2^30` for the place when its
rule is done (`PlaceCostOk`), and `16 + 2^30` for the need of its parent that pushed it. -/
def RunInv (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place)
    (st : eval.heap.Heap × eval.outcome.Memo × eval.stacks.PlaceStack) : Prop :=
  ∃ (es : List Entry) (ps : List Place) (is : List Nat), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length ≤
      heap0.cells.val.length + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * (es.length - es0.length) + (16 + 2 ^ 30) * ps.length +
      2 * (pairsSum es - pairsSum es0) ∧
    StepEnv ctx st.1 c L st.2.1 es ∧ Abs c E es0 es π0 ps is ∧
    StackInv ctx.program.exprs.nodes.val st.1.cells.val st.2.2 ps E.length

/-- What the loop ends with. -/
def RunPost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (es0 : List Entry) (π0 : Place)
    (r : eval.heap.Heap × eval.outcome.Memo) : Prop :=
  ∃ es, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * (es.length - es0.length) +
      2 * (pairsSum es - pairsSum es0) ∧
    StepEnv ctx r.1 c L r.2 es ∧ RunDone c E es0 es π0

/-- The measure of the loop: the entries not yet made, and then the room on the stack. -/
def RunMeasure (E : List Entry)
    (st : eval.heap.Heap × eval.outcome.Memo × eval.stacks.PlaceStack) : Nat :=
  (E.length - st.2.1.entries.val.length) * (E.length + 1) + (E.length - st.2.2.top.val)

theorem stackInv_pop {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {stack : eval.stacks.PlaceStack} {B : Nat} {p' : Place} {ps' : List Place}
    (h : StackInv nodes cells stack (p' :: ps') B) {r : eval.outcome.Place × eval.stacks.PlaceStack}
    (hr1 : r.2.items = stack.items) (hr2 : r.2.top.val + 1 = stack.top.val)
    (hr3 : stackOf stack = stackOf r.2 ++ [r.1]) :
    PlaceRep nodes cells r.1 p' ∧ StackInv nodes cells r.2 ps' B := by
  obtain ⟨hok, hrep⟩ := h
  rw [hr3, List.reverse_append, List.reverse_singleton, List.singleton_append] at hrep
  have := List.forall₂_cons.mp hrep
  refine ⟨this.1, ⟨?_, this.2⟩⟩
  unfold StackOk at hok ⊢
  rw [hr1]
  omega

theorem stackInv_push2 {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {s s1 s2 : eval.stacks.PlaceStack} {B : Nat} {ps : List Place} {p q : eval.outcome.Place}
    {p' q' : Place} (h : StackInv nodes cells s ps B) (hp : PlaceRep nodes cells p p')
    (hq : PlaceRep nodes cells q q') (h1 : stackOf s1 = stackOf s ++ [p])
    (hs2 : StackOk s2 B) (h2 : stackOf s2 = stackOf s1 ++ [q]) :
    StackInv nodes cells s2 (q' :: p' :: ps) B := by
  refine ⟨hs2, ?_⟩
  rw [h2, h1, List.append_assoc, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  exact List.Forall₂.cons hq (List.Forall₂.cons hp h.2)

end Lemma.Machine
