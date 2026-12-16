module
public import Specification.Ir.Room
public import Proofs.Query.RustCanon
public import Specification.Link.Objects
public import Proofs.QueryDemandOrderClass

/-! The room of `query` and `must`: an absolute invariant of the world, the
ledger (`LedgerInv`), with a static bound `S` on the measure of the world (`wlR`).

The cells of the heap fall in three kinds, and the ledger counts each by its own rule:
- the cells of the runs of the abstract step and the rules of `compute`, charged by count: each run at a place `π` makes at most `Univ.dr π ≤ Dr π`
  cells (`UnivFits.step`), and there are at most `Univ.mult π` runs at `π` (`rs`, `runCount`);
- the cells of the renamer: at most `Bren` per entry of its memo (`cell_ledger_spec`), and the memo
  keys stand for distinct members of a finite set of objects of the model (`Univ.memo`, `MemoRel`:
  a pair of roots and what a cell stands for, one cell per object in a well formed heap);
- the cells of hash-consed objects (canonical paths, global walks, supplied values, size reads of
  supplied amounts): one per object made (`SObj`, what the cell stands for), the objects distinct
  members of a finite set (`Univ.obj`).
The universes are sets of objects of the model, not of cells, so one universe serves every heap of
a run, and the static bound counts them without the heap.
The places of the table and the roots reached are distinct members of finite sets too; the roots
met are counted against the run's table (`LedgerInv.roots`). Nothing composes numerically: a spec takes `LedgerInv` and `S + c ≤ Usize.max` and gives
`LedgerInv` back. The sizes of the sets are the static count (`UnivFits`), whose terms
sum to the heap bound of `Program.queryRoom`. A swapped path contains at most one replacement
root. Each memo entry uses at most `1 + 2 * Kq` cells. The remaining `Hren * Kq` cells fund the
raw route prefixes across both closures. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.RoomLedger

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Link.HeapSpec

/-! ## The static bound -/

section Static

variable (P : Program) (A : Annotations) (N : Nat)

/-- The longest key the canonical places meet: `Kb` of the most binders around an application
(`bmax`) and the most rows on a key (`rhoMax`); a key below a root has the positions of the binders
after its applications. -/
noncomputable def Kq : Nat := Kb P (bmax P A N) (rhoMax P A N)

/-- The cells per entry of the renamer's memo (`cell_ledger_spec` with `|Ra|, |Rb|, Kpath ≤ Kq`):
the cell renamed and, for a key, the parts of the key renamed. -/
noncomputable def Bren : Nat := 1 + 2 * Kq P A N

/-- A swap constructs a key
with at most one replacement root. The remaining key-length allowance per memo entry
in the planner funds the joint set of positive-base route prefixes. -/
noncomputable def routeRoom : Nat := Hren P A N * Kq P A N

/-- The joint allowance for root, walk, given and raw route objects. -/
noncomputable def objectRoom : Nat := Hpath P A N + Hglob P A N + routeRoom P A N

/-- The cells of the heap: the machine's heap (`H0`), the steps (`Hq0`), the supplied values
(`Hsup`), the size reads of the supplied amounts (`Hureq`), the canonical paths (`Hpath`), the
renamer (`Hren` entries of `Bren` cells), the global walks (`Hglob`) and the raw routes (`routeRoom`). This is the bound `B` of the
abstract step (`AbstractStepSpec`). -/
noncomputable def Hcells : Nat :=
  H0 P A N + Hq0 P A N + Hsup P + Hureq P A N + Hpath P A N + Hren P A N * Bren P A N +
    Hglob P A N + routeRoom P A N

/-- **The static bound of the measure of the world** (`wlR`): the cells, the entries of the memo
(`Hren`), the places (`Pid`), the roots met and the roots reached (`Sw` each). -/
noncomputable def S (heap : Nat := Hcells P A N) (cells : Nat := reqCap) : Nat :=
  heap + Hren P A N + Pid P A N cells + 2 + Sw P A N + Sw P A N

end Static

/-! ## The measure of the world -/

/-- The keys of a table of the Rust, as numbers, in the order of its entries. -/
def tableKeys (t : eval.table.KeyTable) : List (Nat × Nat × Nat) :=
  t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)

/-- **The measure of a world in the ledger**: the cells, the entries of the renamer's memo, the
places, the roots met and the roots reached (`wl` of `RustMustGet.lean` without the cells that the
cells hold: no room of the query reads that sum once the walks of the renamer take their room from
`CellsSmall`, `kidsFit_of_small`). -/
def wlR (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) :
    Nat :=
  heap.cells.val.length + W.renamer.memo.entries.val.length + ps.length + 2 + T.length +
    W.reached.entries.val.length

/-- **The object of a key of the renamer's memo** `(a, b, i)`: the unordered pair of the roots of
the paths `a ≤ b` and the object of the cell `i`. The order `a ≤ b` is that of the cells, not of the
model, so the pair is unordered (`Sym2`). -/
def MemoRel (nodes : List ir.program.Node) (heap : eval.heap.Heap) (x : Nat × Nat × Nat)
    (o : Sym2 Key × SObj) : Prop :=
  x.1 ≤ x.2.1 ∧ ∃ Ra Rb, PathRep heap x.1 Ra ∧ PathRep heap x.2.1 Rb ∧ o.1 = s(Ra, Rb) ∧
    ObjRep nodes heap x.2.2 o.2

/-- **The object of a key of the table `reached`** `(a, 0, 0)`: the root of the path `a`. -/
def ReachRel (heap : eval.heap.Heap) (x : Nat × Nat × Nat) (R : Key) : Prop :=
  PathRep heap x.1 R ∧ x.2.1 = 0 ∧ x.2.2 = 0

/-! ## The ledger -/

/-- **The runs of the abstract step charged so far**: the place of each run and the cells it has made, one entry per run, so a place run again
has one entry per run. -/
abbrev Runs : Type := List (Place × Nat)

/-- The cells the runs made. -/
def runCells (rs : Runs) : Nat := (rs.map Prod.snd).sum

/-- **The universes of the ledger**, sets of objects of the Lean model, the same for every heap of
a run: the hash-consed objects (`obj`), the places whose step may run (`runs`) with the cells one
run at each may make (`dr`) and the runs at each (`mult`), the objects of the keys of the renamer's
memo (`memo`: a pair of roots and the object of a cell renamed), the places of the table (`places`),
the roots of the table `reached` charged against the table of roots met (`reached T`, at most
`rmax` for each table). A key of a table of the Rust, a number of cells, is
counted by the object it stands for (`MemoRel`, `ReachRel`), which a well formed heap gives once.
The runs are charged by count (option A): every run at `π` adds at most `dr π` cells, and
there are at most `mult π` runs at `π`. The roots met are counted against the run's table itself
(`LedgerInv.roots`), not a universe fixed in advance. -/
structure Univ where
  obj : Finset SObj
  runs : Finset Place
  /-- A site can spend its charge once its representative is fixed.
  Later tables retain every such reservation. -/
  runAt : List Key → Place → Prop := fun _ _ => True
  runMono : ∀ t u, t <+: u → ∀ p, runAt t p → runAt u p := by
    intro _ _ _ _ h
    exact h
  dr : Place → Nat
  mult : Place → Nat
  /-- Object covers use the slice selected by atMemo. -/
  memo : Finset (Sym2 Key × SObj)
  memoAt : List Key → Finset (Sym2 Key × SObj) := fun _ => memo
  memoMono : ∀ t u, t <+: u → memoAt t ⊆ memoAt u := by
    intro _ _ _
    exact Finset.Subset.rfl
  places : Finset Place
  /-- Reservations which remain valid on every compatible extension. -/
  slots : List Key → Finset Place := fun _ => places
  slotsMono : ∀ t u, t <+: u → slots t ⊆ slots u := by
    intro _ _ _
    exact Finset.Subset.rfl
  /-- **The roots of the table `reached` charged against the table of roots met `T`**
 : those the run reaches from `T`, the roots of `T` and the roots met next
  (`root_reached` inserts a root before `class_root` puts it in the table). They are counted per
  table (`LedgerInv.reachedCard`), as the objects of `robj` are: the roots reached depend on the
  order the run meets the roots, so no set fixed before the run is within `Sw`. -/
  reached : List Key → Finset Key
  /-- The roots reached charged against a table are charged against every table that extends it. -/
  reachedMono : ∀ T T', T <+: T' → reached T ⊆ reached T' := by
    intro _ _ _
    exact Finset.Subset.refl _
  /-- The bound on the roots reached charged against each table the run holds
  (`LedgerInv.reachedCard`), at most `Sw` (`UnivFits.reached`). -/
  rmax : Nat
  /-- The objects reading the request may intern (`Sreq`, as a set), counted by the
  cells that hold them, not per run (a `given` interns them, once each, whatever the
  number of runs). Empty unless given. -/
  req : Finset SObj := ∅
  /-- The fixed positive-base route prefixes covered across both closures. -/
  rawRoutes : Finset SObj := ∅
  /-- **The objects charged against the table of roots met `T`**: those of the roots
  the run meets from `T` (`rootObjs` of the roots of `T` and of the roots met next) and of the
  global walks under `T`. They are counted against the table the world holds, not fixed before the
  run (`LedgerInv.robj`), as the roots met are (`LedgerInv.roots`). Empty unless given. -/
  robj : List Key → Finset SObj := fun _ => ∅
  /-- The objects charged against a table are charged against every table that extends it. -/
  robjMono : ∀ T T', T <+: T' → robj T ⊆ robj T' := by
    intro _ _ _
    exact Finset.Subset.refl _

/-- The part of the static catalogue payable on this history. -/
noncomputable def Univ.activeRuns (U : Univ) (t : List Key) : Finset Place :=
  U.runs.filter (U.runAt t)

theorem Univ.activeRuns_mono (U : Univ) {t u : List Key} (pre : t <+: u) :
    U.activeRuns t ⊆ U.activeRuns u := by
  intro p h
  obtain ⟨mem,paid⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨mem,U.runMono _ _ pre p paid⟩

/-- The suffix after the last row root consists of applications and their
binder positions. Only prefixes that contain a zero can change. -/
noncomputable def normObjs (s : Finset Place) : Finset SObj :=
  (s.filter fun p => p.expr.IsGiven).biUnion fun p =>
    let k := p.frame.instance.path
    ((k.inits.filter fun q => decide (Segment.position 0 ∈ q ∧
      ∀ n, Demand.RootAt k n → n < q.length)).map fun q => SObj.key (Demand.zeroToOne q)).toFinset

theorem normObjs_mono {s t : Finset Place} (sub : s ⊆ t) : normObjs s ⊆ normObjs t :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset_filter _ sub)

/-- Normalized application paths share the object ledger with root paths.
Their capacity is deducted from the ordinary occurrence sum. -/
noncomputable def Univ.paidObjs (U : Univ) (t : List Key) : Finset SObj :=
  U.robj t ∪ normObjs (U.activeRuns t)

theorem Univ.paidMono (U : Univ) {t u : List Key} (pre : t <+: u) :
    U.paidObjs t ⊆ U.paidObjs u :=
  Finset.union_subset_union (U.robjMono t u pre) (normObjs_mono (U.activeRuns_mono pre))

/-- Use the current reservations for the physical vector. The run, object
and memo charges are independent of this choice. -/
def Univ.current (U : Univ) (t : List Key) : Univ := { U with places := U.slots t }

/-- The memo available to a forward or inverse swap at this table. -/
def Univ.atMemo (U : Univ) (t : List Key) : Univ := { U with memo := U.memoAt t }

def SlotBound (P : Program) (A : Annotations) (N : Nat) (U : Univ) : Prop :=
  ∀ t, (U.slots t).card ≤ Pid P A N

/-- The objects of the request not counted in `G` (`G` counts the objects of the universe that
other functions made first). -/
noncomputable def reqOut (U : Univ) (G : List SObj) : List SObj :=
  U.req.toList.filter fun o => decide (o ∉ G)

/-- **The ledger of a world** `W` with its heap `heap`, places `ps` and roots met `T`, from the heap
`heap1` that `query` or `must` starts with: `rs` the runs of the abstract step, each with the cells
it made (at most `U.dr` of its place, at most `U.mult` runs per place), `G` the hash-consed objects
made, each held by a cell. The cells are at most those of `heap1`, those of the runs, `Bren` per memo
entry, one per object of `G` and one per object of the request (`U.req`, objects of the universe)
not in `G` that the heap holds; every counted thing is a distinct
member of its universe, a key of a table by the object it stands for; the roots met are at most
`Sw`. -/
structure LedgerInv (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heap1 : eval.heap.Heap) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (rs : Runs)
    (G : List SObj) : Prop where
  cells : heap.cells.val.length ≤ heap1.cells.val.length + runCells rs +
    W.renamer.memo.entries.val.length * Bren P A N + G.length + held nodes heap (reqOut U G)
  reqSub : ∀ o ∈ U.req, o ∈ U.obj
  obj : ∀ o ∈ G, o ∈ U.obj ∨ o ∈ U.paidObjs T
  robj : (U.robj T).card ≤ objectRoom P A N
  objNodup : G.Nodup
  objHeld : ∀ o ∈ G, ∃ i, ObjRep nodes heap i o
  runs : ∀ x ∈ rs, x.1 ∈ U.activeRuns T ∧ x.2 ≤ U.dr x.1
  runCount : ∀ π, (rs.map Prod.fst).count π ≤ U.mult π
  memo : ∀ x ∈ tableKeys W.renamer.memo, ∃ o ∈ U.memoAt T, MemoRel nodes heap x o
  memoNodup : (tableKeys W.renamer.memo).Nodup
  places : ∀ π ∈ ps, π ∈ U.places
  psNodup : ps.Nodup
  roots : T.length ≤ Sw P A N
  reached : ∀ x ∈ tableKeys W.reached, ∃ R ∈ U.reached T, ReachRel heap x R
  reachedNodup : (tableKeys W.reached).Nodup
  reachedCard : (U.reached T).card ≤ U.rmax

/-- **The static count of the universes** (a pure count against the entries of
`Program.queryRoom`): the machine's heap, the runs weighted by `Dr` (one run's cells at a place)
times their number at the place, the cells of one run at a place at most `Dr` of it, and the sizes
of the sets. -/
structure StaticFits (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (Dr : Place → Nat) (heap1 : eval.heap.Heap) : Prop where
  base : heap1.cells.val.length ≤ H0 P A N
  runs : ∀ T, (∑ π ∈ U.activeRuns T, U.mult π * Dr π) + (normObjs (U.activeRuns T)).card ≤ Hq0 P A N
  step : ∀ π ∈ U.runs, U.dr π ≤ Dr π
  obj : U.obj.card ≤ Hsup P + Hureq P A N
  memo : ∀ t, (U.memoAt t).card ≤ Hren P A N
  reached : U.rmax ≤ Sw P A N

/-- A fixed place universe is one way to pay the physical IDs. The other
components of the load depend only on the static budgets. -/
structure UnivFits (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (Dr : Place → Nat) (heap1 : eval.heap.Heap) : Prop
    extends StaticFits P A N U Dr heap1 where
  places : U.places.card ≤ Pid P A N

theorem StaticFits.current {P A N U Dr base} (fits : StaticFits P A N U Dr base)
    (bound : SlotBound P A N U) (t : List Key) : UnivFits P A N (U.current t) Dr base :=
  ⟨{fits with},bound t⟩

/-! ## One cell for one object -/

section Inj

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- Two cells of a well formed heap that stand for one object are one cell. -/
theorem objRep_inj (hw : WfHeap nodes heap) {i i' : Nat} {o : SObj} (h : ObjRep nodes heap i o)
    (h' : ObjRep nodes heap i' o) : i = i' := by
  have hi := (wfHeap_iff.mp hw).2.1
  cases o with
  | key k => exact hi.path _ _ _ h h'
  | val v => exact hi.value _ _ _ h h'
  | thunk t => exact hi.thunk _ _ _ h h'
  | inst I => exact hi.inst _ _ _ h h'
  | frame Φ => exact hi.frame _ _ _ h h'
  | subj s => exact hi.subject _ _ _ h h'
  | src s => exact hi.source _ _ _ h h'
  | srcs ss => exact hi.sources _ _ _ h h'

/-- Two keys of the memo with one object are one key. -/
theorem memoRel_inj (hw : WfHeap nodes heap) {x x' : Nat × Nat × Nat} {o : Sym2 Key × SObj}
    (h : MemoRel nodes heap x o) (h' : MemoRel nodes heap x' o) : x = x' := by
  obtain ⟨a, b, j⟩ := x
  obtain ⟨a', b', j'⟩ := x'
  obtain ⟨hab, Ra, Rb, ha, hb, hp, hj⟩ := h
  obtain ⟨hab', Ra', Rb', ha', hb', hp', hj'⟩ := h'
  have hpi := (wfHeap_iff.mp hw).2.1.path
  have ej : j = j' := objRep_inj hw hj hj'
  rw [hp] at hp'
  rcases Sym2.eq_iff.mp hp' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1 e2
    have := hpi _ _ _ ha ha'
    have := hpi _ _ _ hb hb'
    simp_all
  · subst e1 e2
    have e3 := hpi _ _ _ ha hb'
    have e4 := hpi _ _ _ hb ha'
    dsimp only at hab hab' e3 e4
    have : a = b := by omega
    simp_all

/-- Two keys of the table `reached` with one root are one key. -/
theorem reachRel_inj (hw : WfHeap nodes heap) {x x' : Nat × Nat × Nat} {R : Key}
    (h : ReachRel heap x R) (h' : ReachRel heap x' R) : x = x' := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := x'
  obtain ⟨ha, hb, hc⟩ := h
  obtain ⟨ha', hb', hc'⟩ := h'
  have := (wfHeap_iff.mp hw).2.1.path _ _ _ ha ha'
  dsimp only at this hb hc hb' hc'
  rw [this, hb, hc, hb', hc']

end Inj

/-! ## The ledger bounds the measure -/

/-- A list of distinct members of a finite set is no longer than the set. -/
theorem length_le_card {α : Type} {l : List α} {s : Finset α} (hn : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ s) : l.length ≤ s.card := by
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card fun x hx => hs x (List.mem_toFinset.mp hx)

/-- The objects of the request the heap holds are at most the objects of the request. -/
theorem ledger_held_le (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : List SObj) :
    held nodes heap S ≤ S.length :=
  List.countP_le_length

/-- **`G` and the held objects of the request not in `G` are at most the objects of the universe
and those charged against the table** (`X`, `U.robj T`): both are of them, and no object is in
both. -/
theorem objs_req_le {nodes : List ir.program.Node} {heap : eval.heap.Heap} {U : Univ}
    {G : List SObj} {X : Finset SObj} (hn : G.Nodup) (hG : ∀ o ∈ G, o ∈ U.obj ∨ o ∈ X)
    (hR : ∀ o ∈ U.req, o ∈ U.obj) :
    G.length + held nodes heap (reqOut U G) ≤ U.obj.card + X.card := by
  have h1 := ledger_held_le nodes heap (reqOut U G)
  have h2 : (reqOut U G).length ≤ (U.req.filter fun o => o ∉ G).card := by
    unfold reqOut
    refine length_le_card ((Finset.nodup_toList U.req).filter _) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hx1, by simpa using hx2⟩
  have hdisj : Disjoint G.toFinset (U.req.filter fun o => o ∉ G) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (List.mem_toFinset.mp ha)
  have hsub : G.toFinset ∪ (U.req.filter fun o => o ∉ G) ⊆ U.obj ∪ X := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union.mpr (hG a (List.mem_toFinset.mp ha))
    · exact Finset.mem_union_left _ (hR a (Finset.mem_filter.mp ha).1)
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hn] at h3
  omega

/-- A list of distinct things, each standing for a member of a finite set and no two for one, is
no longer than the set. -/
theorem length_le_card_rel {α β : Type} {l : List α} {s : Finset β} {R : α → β → Prop}
    (hn : l.Nodup) (hs : ∀ x ∈ l, ∃ y ∈ s, R x y)
    (hinj : ∀ x ∈ l, ∀ x' ∈ l, ∀ y, R x y → R x' y → x = x') : l.length ≤ s.card := by
  let f : {x // x ∈ l} → β := fun x => (hs x.1 x.2).choose
  have hf : ∀ x : {x // x ∈ l}, f x ∈ s ∧ R x.1 (f x) := fun x => (hs x.1 x.2).choose_spec
  have hnd : (l.attach.map f).Nodup := List.Nodup.map (fun x y hxy => Subtype.ext
    (hinj x.1 x.2 y.1 y.2 (f x) (hf x).2 (hxy ▸ (hf y).2))) (List.nodup_attach.mpr hn)
  have := length_le_card hnd (fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact (hf x).1)
  simpa using this

/-- The cells of the runs are at most the weights of the universe of runs: each run is at a place
of the universe and made at most `dr` of it, which is at most `Dr` of it, and a place has at most
`mult` runs. -/
theorem runs_le {T : List Key} {U : Univ} {Dr : Place → Nat} {rs : Runs}
    (hr : ∀ x ∈ rs, x.1 ∈ U.activeRuns T ∧ x.2 ≤ U.dr x.1)
    (hc : ∀ π, (rs.map Prod.fst).count π ≤ U.mult π)
    (hs : ∀ π ∈ U.runs, U.dr π ≤ Dr π) :
    runCells rs ≤ ∑ π ∈ U.activeRuns T, U.mult π * Dr π := by
  have h1 : runCells rs ≤ ((rs.map Prod.fst).map Dr).sum := by
    unfold runCells
    rw [List.map_map]
    refine List.sum_le_sum fun x hx => ?_
    exact (hr x hx).2.trans (hs x.1 (Finset.mem_filter.mp (hr x hx).1).1)
  have hsub : (rs.map Prod.fst).toFinset ⊆ U.activeRuns T := fun π hπ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hπ)
    exact (hr x hx).1
  rw [Finset.sum_list_map_count] at h1
  refine h1.trans ((Finset.sum_subset hsub fun π _ hπ => ?_).le.trans
    (Finset.sum_le_sum fun π _ => ?_))
  · rw [List.count_eq_zero_of_not_mem (fun h => hπ (List.mem_toFinset.mpr h))]
    simp
  · simp only [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hc π)

section Load

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {Dr : Place → Nat} {heap1 : eval.heap.Heap} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}

theorem tableKeys_length (t : eval.table.KeyTable) :
    (tableKeys t).length = t.entries.val.length := by
  simp [tableKeys]

/-- The keys of the memo are at most the objects of the universe of the memo. -/
theorem ledger_memo_card (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) : W.renamer.memo.entries.val.length ≤ (U.memoAt T).card := by
  rw [← tableKeys_length]
  exact length_le_card_rel h.memoNodup h.memo fun _ _ _ _ _ a b => memoRel_inj hw a b

/-- The entries of the renamer's memo are at most `Hren`. -/
theorem ledger_memo (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hf : StaticFits P A N U Dr heap1) :
    W.renamer.memo.entries.val.length ≤ Hren P A N :=
  (ledger_memo_card h hw).trans (hf.memo T)

/-- The cells of the heap are at most those of the ledger with the memo at its universe. -/
theorem ledger_cells_for (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hf : StaticFits P A N U Dr heap1) {m base cells : Nat}
    (initial : heap1.cells.val.length ≤ base)
    (request : U.obj.card ≤ Hsup P cells + Hureq P A N (cells / 24))
    (hm : W.renamer.memo.entries.val.length + m ≤ (U.memoAt T).card) :
    heap.cells.val.length + m * Bren P A N ≤ base + Hq P A N cells := by
  have h1 := h.cells
  have h2 := (Nat.add_le_add_right (runs_le h.runs h.runCount hf.step) _).trans (hf.runs T)
  have h3 := Nat.mul_le_mul_right (Bren P A N) (hm.trans (hf.memo T))
  rw [Nat.add_mul] at h3
  have h4 := objs_req_le h.objNodup h.obj h.reqSub (nodes := nodes) (heap := heap)
  have h4'' := h.robj
  have union : (U.paidObjs T).card ≤ (U.robj T).card + (normObjs (U.activeRuns T)).card :=
    Finset.card_union_le _ _
  unfold objectRoom at h4''
  have renames : Hren P A N * (1 + 3 * Kb P (bmax P A N) (rhoMax P A N)) =
      Hren P A N * Bren P A N + routeRoom P A N := by
    unfold Bren routeRoom Kq
    ring
  rw [Hq, renames]
  omega

theorem ledger_cells_le (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hf : StaticFits P A N U Dr heap1) {m : Nat}
    (hm : W.renamer.memo.entries.val.length + m ≤ (U.memoAt T).card) :
    heap.cells.val.length + m * Bren P A N ≤ Hcells P A N := by
  have eq : Hcells P A N = H0 P A N + Hq P A N reqCap := by
    unfold Hcells routeRoom Bren Kq Hq factors
    ring
  rw [eq]
  exact ledger_cells_for h hf hf.base hf.obj hm

/-- **The cells of the heap are at most `Hcells`.** -/
theorem ledger_cells (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hf : StaticFits P A N U Dr heap1) :
    heap.cells.val.length ≤ Hcells P A N := by
  have := ledger_cells_le h hf (m := 0) (by have := ledger_memo_card h hw; omega)
  omega

/-- **The ledger bounds the measure of the world by `S`.** -/
theorem ledger_load_for (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hf : StaticFits P A N U Dr heap1)
    {base cells : Nat} (initial : heap1.cells.val.length ≤ base)
    (request : U.obj.card ≤ Hsup P cells + Hureq P A N (cells / 24))
    (count : ps.length ≤ Pid P A N cells) :
    wlR W heap ps T ≤ S P A N (base + Hq P A N cells) cells := by
  have h1 := ledger_cells_for h hf initial request (m := 0)
    (by have := ledger_memo_card h hw; omega)
  have h2 := ledger_memo h hw hf
  have h4 := h.roots
  have h6 := (length_le_card_rel h.reachedNodup h.reached
    fun _ _ _ _ _ a b => reachRel_inj hw a b).trans (h.reachedCard.trans hf.reached)
  rw [tableKeys_length] at h6
  unfold wlR S
  omega

theorem ledger_load_of_place_count (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hf : StaticFits P A N U Dr heap1)
    (count : ps.length ≤ Pid P A N) : wlR W heap ps T ≤ S P A N := by
  have eq : Hcells P A N = H0 P A N + Hq P A N reqCap := by
    unfold Hcells routeRoom Bren Kq Hq factors
    ring
  rw [eq]
  exact ledger_load_for h hw hf hf.base hf.obj count

theorem ledger_load (h : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (hw : WfHeap nodes heap) (hf : UnivFits P A N U Dr heap1) : wlR W heap ps T ≤ S P A N :=
  ledger_load_of_place_count h hw hf.toStaticFits ((length_le_card h.psNodup h.places).trans hf.places)

end Load

end Lemma.Link.RoomLedger
