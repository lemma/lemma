module
public import Proofs.Query.RustWorldElemsBase

/-! Part C9c of goal 5, run 1: **`end_elements`** (`world.rs`; `ElemFromE.head`, `tail`) against
`endSrc` (QueryRecord.lean): at `first l` or `last l`, for each list of the set of outcomes of the
list place, its first or last element; when pending and its place has an outcome, the elements and
families of the record of that place added.

The two loops of the translation (`end_elements_loop0` for `first`, `loop1` for `last`) are one
loop `endBody first` (`endBody_true`, `endBody_false`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## The loop -/

/-- The position of the end element of a list of `n` elements, `n > 0`. -/
def endIdx (first : Bool) (n : Usize) : Result Usize := if first then ok 0#usize else n - 1#usize

/-- The end of a turn of the loops of `end_elements` once the record `val` of the end element is
recalled: its elements and families added when it has an outcome. -/
def endAdd (self1 : eval.query.world.World) (heap2 : eval.heap.Heap)
    (el : eval.query.world.Elems) (k : Usize) (val : eval.query.table.Record) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) := do
  let b ← eval.query.table.Rep.is_empty val.rep
  let el1 ← if b
              then ok el
              else eval.query.world.Elems.add el val
  let k1 ← k + 1#usize
  ok (cont (self1, heap2, el1, k1))

/-- The rest of a turn of the loops of `end_elements` once the end element is pending at `p`. -/
def endRecall (self : eval.query.world.World) (heap1 : eval.heap.Heap)
    (el : eval.query.world.Elems) (k : Usize) (p : eval.outcome.Place) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) := do
  let (r, self1, heap2) ← eval.query.world.World.recall self heap1 p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => endAdd self1 heap2 el k val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (done (r1, self1, heap2, el))

/-- The body of the loops of `end_elements`, for the first (`first`) or the last element. -/
def endBody (first : Bool) (ls : alloc.vec.Vec Usize) (self : eval.query.world.World)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) := do
  let i := alloc.vec.Vec.len ls
  if k < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ls k
    let o ← eval.cells.list_len heap i1
    let n ←
      core.option.Option.expect o (toStr
        "BUG: the lists of a set of outcomes are lists or tables")
    if n > 0#usize
    then
      let i2 ← endIdx first n
      let (t, heap1) ← eval.cells.element heap i1 i2
      let o1 ← eval.query.world.pending_place heap1 t
      match o1 with
      | none => let k1 ← k + 1#usize
                ok (cont (self, heap1, el, k1))
      | some p => endRecall self heap1 el k p
    else let k1 ← k + 1#usize
         ok (cont (self, heap, el, k1))
  else ok (done (core.result.Result.Ok (), self, heap, el))

theorem endBody_true (ls : alloc.vec.Vec Usize) (self : eval.query.world.World)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) :
    eval.query.world.World.end_elements_loop0.body ls self heap el k =
      endBody true ls self heap el k := by
  unfold eval.query.world.World.end_elements_loop0.body endBody endIdx
  simp only [↓reduceIte, bind_ok]
  rfl

theorem endBody_false (ls : alloc.vec.Vec Usize) (self : eval.query.world.World)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) :
    eval.query.world.World.end_elements_loop1.body ls self heap el k =
      endBody false ls self heap el k := rfl

/-- The place of the end element of a list value, when pending. -/
def endPend (first : Bool) (v : Value) : Option Place :=
  ((v.asList?).bind (endOf first)).bind pendingPlace

/-- The places of the end elements of the lists `vs` that the loop added: pending, and their place
has an outcome in `R`. -/
def EndSrc (R : Place → ARec) (first : Bool) (vs : List Value) (ρ : Place) : Prop :=
  ρ ∈ vs.filterMap (endPend first) ∧ (R ρ).rep.isEmptyB = false

theorem endIdx_spec (first : Bool) {n : Usize} (hn : 0 < n.val) {ts : List Thunk}
    (hl : n.val = ts.length) :
    endIdx first n ⦃ i => i.val < ts.length ∧ ts[i.val]? = endOf first ts ⦄ := by
  unfold endIdx endOf
  cases first with
  | true =>
    simp only [↓reduceIte, spec_ok]
    refine ⟨by simp; omega, ?_⟩
    cases ts with
    | nil => simp at hl; omega
    | cons t ts => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨i, hi⟩
    refine ⟨by omega, ?_⟩
    rw [List.getLast?_eq_getElem?]
    congr 1
    omega

/-- Places of a list finished in a world stay finished, with the same records, in a world after it. -/
theorem fin_stable {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h0 : WorldRep nodes heap W w wid ps T)
    (hS : StpR nodes w wid T W heap ps W' heap' ps') {L : Place → Prop}
    (hF : ∀ ρ, L ρ → ∃ a, FinRec nodes W heap ps ρ a) :
    (∀ ρ, L ρ → ∃ a, FinRec nodes W' heap' ps' ρ a) ∧
      ∀ ρ, L ρ → recOf nodes W' heap' ps' ρ = recOf nodes W heap ps ρ := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨a, ha⟩ := hF ρ hρ
    exact ⟨a, (recOf_stable hS.keepsR hS.1.ext hS.1.pre h0.table.2.1 hS.1.rep.table.2.1 ha).1⟩
  · obtain ⟨a, ha⟩ := hF ρ hρ
    exact (recOf_stable hS.keepsR hS.1.ext hS.1.pre h0.table.2.1 hS.1.rep.table.2.1 ha).2
theorem endSrc_take_succ (R : Place → ARec) (first : Bool) {vs : List Value} {k : Nat}
    (hk : k < vs.length) (ρ : Place) :
    EndSrc R first (vs.take (k + 1)) ρ ↔
      EndSrc R first (vs.take k) ρ ∨ (endPend first vs[k] = some ρ ∧ (R ρ).rep.isEmptyB = false) := by
  unfold EndSrc
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append,
    List.mem_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases endPend first vs[k] with
  | none => simp
  | some p =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq]
    constructor
    · rintro ⟨h | rfl, he⟩
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨rfl, he⟩
    · rintro (⟨h, he⟩ | ⟨rfl, he⟩)
      · exact ⟨Or.inl h, he⟩
      · exact ⟨Or.inr rfl, he⟩

theorem endSrc_take_succ_none (R : Place → ARec) (first : Bool) {vs : List Value} {k : Nat}
    (hk : k < vs.length) (hn : endPend first vs[k] = none) (ρ : Place) :
    EndSrc R first (vs.take (k + 1)) ρ ↔ EndSrc R first (vs.take k) ρ := by
  rw [endSrc_take_succ R first hk, hn]
  simp

theorem filterMap_take_succ (first : Bool) {vs : List Value} {k : Nat} (hk : k < vs.length) :
    (vs.take (k + 1)).filterMap (endPend first) =
      (vs.take k).filterMap (endPend first) ++ (endPend first vs[k]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  cases h : endPend first vs[k] <;> simp [h]

/-- `EndSrc` at the map of a later world, for places finished: the same. -/
theorem endSrc_congr {R R' : Place → ARec} {first : Bool} {vs : List Value}
    (he : ∀ ρ ∈ vs.filterMap (endPend first), R' ρ = R ρ) {P : ARec → Prop} :
    (∃ ρ, EndSrc R' first vs ρ ∧ P (R' ρ)) ↔ (∃ ρ, EndSrc R first vs ρ ∧ P (R ρ)) := by
  constructor
  · rintro ⟨ρ, ⟨hm, he'⟩, hp⟩
    rw [he ρ hm] at he' hp
    exact ⟨ρ, ⟨hm, he'⟩, hp⟩
  · rintro ⟨ρ, ⟨hm, he'⟩, hp⟩
    rw [← he ρ hm] at he' hp
    exact ⟨ρ, ⟨hm, he'⟩, hp⟩

/-- The places that the loop of `end_elements` finishes and those whose records it adds. -/
def endPends (first : Bool) (vs : List Value) : List Place := vs.filterMap (endPend first)

def endAdded (R : Place → ARec) (first : Bool) (vs : List Value) : List Place :=
  (endPends first vs).filter fun p => (R p).rep.isEmptyB = false

theorem mem_endAdded {R : Place → ARec} {first : Bool} {vs : List Value} {ρ : Place} :
    ρ ∈ endAdded R first vs ↔ EndSrc R first vs ρ := by
  simp [endAdded, endPends, EndSrc]

theorem elsStep_ge {g : Nat → Nat} (hg : Grows g) (n : Nat) : n + 4 ≤ elsStep g n :=
  (grows_recF hg).2 (n + 4)

theorem iter_elsStep_succ {g : Nat → Nat} (hg : Grows g) {m k B : Nat}
    (hm : m ≤ (elsStep g)^[k] B) : recF g (m + 4) ≤ (elsStep g)^[k + 1] B := by
  rw [Function.iterate_succ_apply']
  exact (grows_recF hg).1 (by omega)

theorem endSrc_step_empty {R : Place → ARec} {first : Bool} {vs : List Value} {k : Nat}
    (hk : k < vs.length) {π : Place} (hπ : endPend first vs[k] = some π)
    (he : (R π).rep.isEmptyB = true) (P : ARec → Prop) :
    (∃ ρ, EndSrc R first (vs.take (k + 1)) ρ ∧ P (R ρ)) ↔
      ∃ ρ, EndSrc R first (vs.take k) ρ ∧ P (R ρ) := by
  constructor
  · rintro ⟨ρ, hρ, hp⟩
    rcases (endSrc_take_succ R first hk ρ).mp hρ with h | ⟨h1, h2⟩
    · exact ⟨ρ, h, hp⟩
    · rw [hπ] at h1
      cases h1
      rw [he] at h2
      cases h2
  · rintro ⟨ρ, h, hp⟩
    exact ⟨ρ, (endSrc_take_succ R first hk ρ).mpr (Or.inl h), hp⟩

theorem endSrc_step_add {R : Place → ARec} {first : Bool} {vs : List Value} {k : Nat}
    (hk : k < vs.length) {π : Place} (hπ : endPend first vs[k] = some π)
    (he : (R π).rep.isEmptyB = false) {a2 : ARec} (hR2 : R π = a2) (P : ARec → Prop) :
    (∃ ρ, EndSrc R first (vs.take (k + 1)) ρ ∧ P (R ρ)) ↔
      (∃ ρ, EndSrc R first (vs.take k) ρ ∧ P (R ρ)) ∨ P a2 := by
  constructor
  · rintro ⟨ρ, hρ, hp⟩
    rcases (endSrc_take_succ R first hk ρ).mp hρ with h | ⟨h1, -⟩
    · exact Or.inl ⟨ρ, h, hp⟩
    · rw [hπ] at h1
      cases h1
      rw [hR2] at hp
      exact Or.inr hp
  · rintro (⟨ρ, h, hp⟩ | hp)
    · exact ⟨ρ, (endSrc_take_succ R first hk ρ).mpr (Or.inl h), hp⟩
    · refine ⟨π, (endSrc_take_succ R first hk π).mpr (Or.inr ⟨hπ, he⟩), ?_⟩
      rw [hR2]
      exact hp

/-- The fixed data of the loop of `end_elements`: from the world `W1` (the heap `heap1`, the places
`ps1`) after the list place `lp` was recalled with the record `a`, whose lists are `vs`; the load
bound `B1` at the start; the elements and families standing for `E0` and `F0` before it. -/
structure EndCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  lp : Place
  a : ARec
  first : Bool
  vs : List Value
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `end_elements` after `k` lists, at the world `Wk` of the places
`ps`, the heap `hk` and the elements `ek`. -/
def EndInvP (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : EndCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.vs.length ∧
    load Wk hk ps ≤ (elsStep g)^[k] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    (∀ ρ ∈ (c.vs.take k).filterMap (endPend c.first), ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      EndSrc (recOf nodes Wk hk ps) c.first (c.vs.take k) ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      EndSrc (recOf nodes Wk hk ps) c.first (c.vs.take k) ρ ∧
        σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `end_elements`: `ElemsPost` from `W1` with the record `a` of `lp` kept,
the sources `EndSrc`, and on `Err` a place of `endPends`. -/
def EndPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : EndCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (elsStep g)^[c.vs.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2.1) ∧ FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    (q.1 = .Ok () →
      (∀ σ ∈ endPends c.first c.vs, ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        EndSrc (recOf nodes q.2.1 q.2.2.1 ps') c.first c.vs ρ ∧
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        EndSrc (recOf nodes q.2.1 q.2.2.1 ps') c.first c.vs ρ ∧
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ endPends c.first c.vs)

/-- The post of a turn of the loop of `end_elements` from `k` lists. -/
def EndTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : EndCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => EndPost nodes w wid g c y
  | .cont x' => (∃ ps, EndInvP nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.vs.length - x'.2.2.2.val < c.vs.length - k

theorem endTurn_cont_of {c : EndCtx} {k : Nat} {W : eval.query.world.World} {h : eval.heap.Heap}
    {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1) (hlt : k + 1 ≤ c.vs.length)
    (hi : ∃ ps, EndInvP nodes w wid g c ps W h e (k + 1)) :
    EndTurn nodes w wid g c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, EndInvP nodes w wid g c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.vs.length - k'.val < c.vs.length - k
    omega

theorem endTurn_err {c : EndCtx} {k : Nat} {W : eval.query.world.World} {h : eval.heap.Heap}
    {e : eval.query.world.Elems} {pl : eval.outcome.Place} {ps' : List Place} {π : Place}
    (hS : StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W h ps')
    (hl : load W h ps' ≤ (elsStep g)^[c.vs.length] c.B1)
    (hcs : CellsSmall c.heap1 → CellsSmall h) (hFa : FinRec nodes W h ps' c.lp c.a)
    (hp : PlaceRep nodes h pl π) (hu : Unfin W ps' π) (hm : π ∈ endPends c.first c.vs) :
    EndTurn nodes w wid g c k (.done (.Err pl, W, h, e)) := by
  refine ⟨ps', hS, hl, hcs, hFa, ?_, ?_⟩
  · intro hc
    simp at hc
  · intro e' he'
    have he : pl = e' := by simpa using he'
    subst he
    exact ⟨π, hp, hu, hm⟩

theorem endTurn_done {c : EndCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : EndInvP nodes w wid g c ps Wk hk ek k) (hke : k = c.vs.length) :
    EndTurn nodes w wid g c k (.done (.Ok (), Wk, hk, ek)) := by
  obtain ⟨hSk, -, hlk, hcsk, hFa, hFin, hEk, hFk⟩ := h
  subst hke
  rw [List.take_length] at hFin hEk hFk
  exact ⟨ps, hSk, hlk, hcsk, hFa, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- The invariant after `k` lists at a world after it, but the load. -/
theorem endInv_stable {c : EndCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : EndInvP nodes w wid g c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ ∈ (c.vs.take k).filterMap (endPend c.first), ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      EndSrc (recOf nodes W' h' ps') c.first (c.vs.take k) ρ ∧
        t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      EndSrc (recOf nodes W' h' ps') c.first (c.vs.take k) ρ ∧
        σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS
    (L := fun ρ => ρ ∈ (c.vs.take k).filterMap (endPend c.first)) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (endSrc_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (endSrc_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

/-- A turn that adds nothing: the end element not pending, or the list empty. -/
theorem end_skip (hg : Grows g) {c : EndCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : EndInvP nodes w wid g c ps Wk hk ek k) (hkl : k < c.vs.length) {heap' : eval.heap.Heap}
    (hG : HeapGrow nodes 4 hk heap') (hcs : CellsSmall hk → CellsSmall heap')
    (hn : endPend c.first c.vs[k] = none) :
    EndInvP nodes w wid g c ps Wk heap' ek (k + 1) := by
  have hrk := h.1.1.rep
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  obtain ⟨hS', hl'⟩ := stpR_heap hrk hG
  obtain ⟨hS2, hFa, hFin, hE, hF⟩ := endInv_stable h hS'
  refine ⟨hS2, hkl, ?_, fun x => hcs (hcsk x), hFa, ?_, ?_, ?_⟩
  · have h4 := elsStep_ge hg ((elsStep g)^[k] c.B1)
    rw [Function.iterate_succ_apply']
    omega
  · rw [filterMap_take_succ c.first hkl, hn, Option.toList_none, List.append_nil]
    exact hFin
  · refine thunksOf_iff hE fun t => or_congr Iff.rfl ?_
    exact exists_congr fun ρ => and_congr (endSrc_take_succ_none _ c.first hkl hn ρ).symm Iff.rfl
  · refine placesOf_iff hF fun σ => or_congr Iff.rfl ?_
    exact exists_congr fun ρ => and_congr (endSrc_take_succ_none _ c.first hkl hn ρ).symm Iff.rfl

/-- A turn after the end element was recalled with the record `val`. -/
theorem end_add_spec (hg : Grows g) {c : EndCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Usize}
    (h : EndInvP nodes w wid g c ps Wk hk ek k.val) (hkl : k.val < c.vs.length)
    (hkm : k.val + 1 ≤ Usize.max) (hroom : 2 * (elsStep g)^[c.vs.length] c.B1 + 3 ≤ Usize.max)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (hS : StpR nodes w wid c.T Wk hk ps W2 h2 ps2)
    (hl2 : load W2 h2 ps2 ≤ (elsStep g)^[k.val + 1] c.B1)
    (hcs : CellsSmall hk → CellsSmall h2) {π : Place}
    (hπ : endPend c.first c.vs[k.val] = some π) {val : eval.query.table.Record} {a2 : ARec}
    (hra : RecordRep nodes h2 ps2 val a2) (hF2 : FinRec nodes W2 h2 ps2 π a2) :
    endAdd W2 h2 ek k val ⦃ EndTurn nodes w wid g c k.val ⦄ := by
  have hcsk := h.2.2.2.1
  obtain ⟨hS2, hFa2, hFin2, hE2, hFm2⟩ := endInv_stable h hS
  have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS.1.rep.table.2.1 hF2
  have hlk1 : (elsStep g)^[k.val + 1] c.B1 ≤ (elsStep g)^[c.vs.length] c.B1 :=
    iterate_le_iterate (grows_elsStep hg) hkl _
  have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
  have hfin' : ∀ ρ ∈ (c.vs.take (k.val + 1)).filterMap (endPend c.first),
      ∃ d, FinRec nodes W2 h2 ps2 ρ d := by
    intro ρ hρ'
    rw [filterMap_take_succ c.first hkl, hπ, List.mem_append, Option.toList_some,
      List.mem_singleton] at hρ'
    rcases hρ' with hρ' | rfl
    · exact hFin2 ρ hρ'
    · exact ⟨a2, hF2⟩
  have hcs' : CellsSmall c.heap1 → CellsSmall h2 := fun x => hcs (hcsk x)
  unfold endAdd
  step with QuerySearch.rep_isEmptyB_spec hra.1 as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte, bind_ok]
    step as ⟨k', hk'⟩
    have he2 : (recOf nodes W2 h2 ps2 π).rep.isEmptyB = true := by rw [hR2, ← hb]; exact hbt
    refine endTurn_cont_of hk' hkl ⟨ps2, hS2, hkl, hl2, hcs', hFa2, hfin', ?_, ?_⟩
    · refine thunksOf_iff hE2 fun t => or_congr Iff.rfl ?_
      exact (endSrc_step_empty hkl hπ he2 (fun x => t ∈ x.elems)).symm
    · refine placesOf_iff hFm2 fun σ => or_congr Iff.rfl ?_
      exact (endSrc_step_empty hkl hπ he2 (fun x => σ ∈ x.families)).symm
  · have hbf : b = false := by simpa using hbt
    have he2 : (recOf nodes W2 h2 ps2 π).rep.isEmptyB = false := by rw [hR2, ← hb]; exact hbf
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    step with elems_add_spec hE2 hFm2 hra (by omega) (by omega) as ⟨el2, hE3, hF3⟩
    step as ⟨k', hk'⟩
    refine endTurn_cont_of hk' hkl ⟨ps2, hS2, hkl, hl2, hcs', hFa2, hfin', ?_, ?_⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans
        (or_congr Iff.rfl (endSrc_step_add hkl hπ he2 hR2 (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans
        (or_congr Iff.rfl (endSrc_step_add hkl hπ he2 hR2 (fun x => σ ∈ x.families)).symm)

/-- A turn whose end element is pending at the place `p` of `π`: recalled. -/
theorem end_recall_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : EndCtx}
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : EndInvP nodes w wid g c ps Wk hk ek k.val) (hkl : k.val < c.vs.length)
    (hkm : k.val + 1 ≤ Usize.max) (hroom : 2 * (elsStep g)^[c.vs.length] c.B1 + 3 ≤ Usize.max) {hk1 : eval.heap.Heap}
    (hG : HeapGrow nodes 4 hk hk1) (hw1 : WfHeap nodes hk1) (hcs1 : CellsSmall hk → CellsSmall hk1)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes hk1 p π)
    (hπ : endPend c.first c.vs[k.val] = some π) :
    endRecall Wk hk1 ek k p ⦃ EndTurn nodes w wid g c k.val ⦄ := by
  have hrk := h.1.1.rep
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  obtain ⟨hS1, hl1⟩ := stpR_heap hrk hG
  have hrk1 := hS1.1.rep
  have hRf := grows_recF hg
  have hlk1 : (elsStep g)^[k.val + 1] c.B1 ≤ (elsStep g)^[c.vs.length] c.B1 :=
    iterate_le_iterate (grows_elsStep hg) hkl _
  have hrec : recF g (load Wk hk1 ps) ≤ (elsStep g)^[k.val + 1] c.B1 := by
    have := hRf.1 (show load Wk hk1 ps ≤ (elsStep g)^[k.val] c.B1 + 4 by omega)
    rw [Function.iterate_succ_apply']
    exact this
  unfold endRecall
  step with hR Wk hk1 ps c.T p π hw1 hrk1 hp (by omega)
    as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
  have hS12 := hS1.trans hS2
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    have hS02 := h.1.trans hS12
    exact endTurn_err hS02 (by omega) (fun x => hcs2 (hcs1 (hcsk x)))
      (endInv_stable h hS12).2.1 (heapExtends_place hS2.1.ext hp) hu
      (List.mem_filterMap.mpr ⟨c.vs[k.val], List.getElem_mem hkl, hπ⟩)
  | Ok val =>
    obtain ⟨a2, hra2, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    exact end_add_spec hg h hkl hkm hroom hS12 (by omega) (fun x => hcs2 (hcs1 x)) hπ hra2 hF2

/-- A turn of the loop of `end_elements`. -/
theorem end_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : EndCtx}
    {ls : alloc.vec.Vec Usize}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs)
    (hLL : ∀ v ∈ c.vs, v.IsListLike)
    (hroom : 2 * (elsStep g)^[c.vs.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : EndInvP nodes w wid g c ps Wk hk ek k.val) :
    endBody c.first ls Wk hk ek k ⦃ EndTurn nodes w wid g c k.val ⦄ := by
  have hlen : ls.val.length = c.vs.length := hls.length_eq
  have hSk := h.1
  have hkv := h.2.1
  have hlk := h.2.2.1
  have hwk := hSk.1.wf
  have hBf : (elsStep g)^[k.val] c.B1 ≤ (elsStep g)^[c.vs.length] c.B1 :=
    iterate_le_iterate (grows_elsStep hg) hkv _
  have hck : hk.cells.val.length + ps.length ≤ load Wk hk ps := by unfold load; omega
  unfold endBody
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.vs.length := by scalar_tac
    have hil : k.val < ls.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have hx1 : ValueRep nodes c.heap1 i1.val c.vs[k.val] := by
      have := (List.forall₂_iff_get.mp hls).2 k.val hil hkl
      simpa [← hi1] using this
    have hxk : ValueRep nodes hk i1.val c.vs[k.val] := Lists.repMono hSk.1.ext hx1
    obtain ⟨ts, hts⟩ := hLL _ (List.getElem_mem hkl)
    step with Lists.list_len_spec hk i1 c.vs[k.val] hxk as ⟨o, ho⟩
    rw [hts] at ho
    cases o with
    | none => exact ho.elim
    | some n =>
      simp only [core.option.Option.expect, Result.ofOption, bind_ok]
      have hpend : endPend c.first c.vs[k.val] = (endOf c.first ts).bind pendingPlace := by
        simp [endPend, hts]
      split_ifs with hn0
      · have hnp : 0 < n.val := by scalar_tac
        step with endIdx_spec c.first hnp ho as ⟨i2, hi2l, hi2⟩
        have hck2 : hk.cells.val.length + 2 < Usize.max := by omega
        step with spec_and (Lists.element_spec hk i1 i2 c.vs[k.val] ts hwk hck2 hxk hts hi2l)
          (element_grow hwk hck2 hxk hts hi2l) as ⟨t, hk1, hg1, ht1, hG1⟩
        have hτ : endOf c.first ts = some ts[i2.val] := by
          rw [← hi2, List.getElem?_eq_getElem hi2l]
        step with pending_place_spec ht1 as ⟨o1, ho1r, ho1p⟩
        cases hτv : ts[i2.val] with
        | ready v =>
          rw [hτv] at hτ
          rw [ho1r v hτv]
          dsimp only
          step as ⟨k', hk'⟩
          have hn : endPend c.first c.vs[k.val] = none := by rw [hpend, hτ]; rfl
          exact endTurn_cont_of hk' hkl ⟨ps, end_skip hg h hkl hG1 hg1.2.2.2 hn⟩
        | pending ex Ψ =>
          rw [hτv] at hτ
          obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτv
          dsimp only
          have hρ : endPend c.first c.vs[k.val] = some ⟨Ψ, ex⟩ := by rw [hpend, hτ]; rfl
          exact end_recall_spec hR hg h hkl hkm hroom hG1 hg1.2.1 hg1.2.2.2 hpp hρ
      · have hn0' : n.val = 0 := by scalar_tac
        step as ⟨k', hk'⟩
        have hts0 : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hn : endPend c.first c.vs[k.val] = none := by
          rw [hpend, hts0]; cases c.first <;> rfl
        exact endTurn_cont_of hk' hkl ⟨ps, end_skip hg h hkl (HeapGrow.refl hwk 4) id hn⟩
  · simp only [spec_ok]
    exact endTurn_done h (by scalar_tac)

/-- **The loop of `end_elements`**: over the lists `vs` of the record `a` of the list place `lp`,
each end element recalled when pending, and the elements and families of its record added when it
has an outcome. -/
theorem end_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : EndCtx}
    {ls : alloc.vec.Vec Usize}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes c.heap1 i.val x) ls.val c.vs)
    (hLL : ∀ v ∈ c.vs, v.IsListLike)
    (hroom : 2 * (elsStep g)^[c.vs.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, EndInvP nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) => endBody c.first ls s1 h1 e1 k1) x ⦃
      EndPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.vs.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, EndInvP nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (end_body_spec hR hg hls hLL hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `end_elements` -/

/-- The list operand of `first` (`true`) and `last` (`false`). -/
def endKind : Expr → Option (Expr × Bool)
  | .first l => some (l, true)
  | .last l => some (l, false)
  | _ => none

/-- The list node of `First` and `Last`. -/
def endNode : ir.program.Node → Option (Usize × Bool)
  | .First l => some (l, true)
  | .Last l => some (l, false)
  | _ => none

/-- The places that `end_elements` at `π` finishes: the list place and the pending end elements of
its lists. On `Err`, the place it gives is one of them. -/
noncomputable def endFin (R : Place → ARec) (π : Place) : List Place :=
  match endKind π.expr with
  | some (l, first) => ⟨π.frame, l⟩ :: endPends first (listsOf (R ⟨π.frame, l⟩).rep)
  | none => []

theorem endSrc_of_kind {R : Place → ARec} {π : Place} {l : Expr} {first : Bool}
    (h : endKind π.expr = some (l, first)) :
    endSrc R π = endAdded R first (listsOf (R ⟨π.frame, l⟩).rep) := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [endKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem endSrc_of_none {R : Place → ARec} {π : Place} (h : endKind π.expr = none) :
    endSrc R π = [] := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp_all [endKind, endSrc]

theorem endFin_of_none {R : Place → ARec} {π : Place} (h : endKind π.expr = none) :
    endFin R π = [] := by
  simp [endFin, h]

theorem endNode_of_expr {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧ ((endKind x = none ∧ endNode n = none) ∨
      ∃ l ul first, endKind x = some (l, first) ∧ endNode n = some (ul, first) ∧
        ExprRep nodes ul.val l) := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, rfl, rfl, by assumption⟩

/-- The rest of `end_elements` once the node is known: the list `l`, whether it is `first`. -/
def endCore (self : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (el : eval.query.world.Elems) (l : Usize) (first : Bool) :
    Result ((core.result.Result Unit eval.outcome.Place) ×
      eval.query.world.World × eval.heap.Heap × eval.query.world.Elems) := do
  let (r, self1, heap1) ← eval.query.world.World.rep self heap { pi with expr := l }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ls ← eval.query.world.lists_of val
    loop (fun (s1, h1, e1, k1) => endBody first ls s1 h1 e1 k1) (self1, heap1, el, 0#usize)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, self1, heap1, el)

theorem end_elements_none {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {el : eval.query.world.Elems} {n : ir.program.Node}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n) (hb : endNode n = none) :
    eval.query.world.World.end_elements self heap pi el =
      ok (core.result.Result.Ok (), self, heap, el) := by
  unfold eval.query.world.World.end_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp_all [endNode]

theorem end_elements_some {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {el : eval.query.world.Elems} {n : ir.program.Node} {l : Usize}
    {first : Bool} (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : endNode n = some (l, first)) :
    eval.query.world.World.end_elements self heap pi el = endCore self heap pi el l first := by
  unfold eval.query.world.World.end_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [endNode, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb
  · unfold endCore eval.query.world.World.end_elements_loop0
    simp only [endBody_true]
    rfl
  · unfold endCore eval.query.world.World.end_elements_loop1
    simp only [endBody_false]
    rfl

/-- The lists of a rep are at most the cells of the heap: their cells are distinct. -/
theorem listsOf_length_le {heap : eval.heap.Heap} {r : eval.query.table.Rep} {A : ARep}
    (h : RepRep nodes heap r A) : (listsOf A).length ≤ heap.cells.val.length := by
  cases A with
  | plain f q =>
    cases r with
    | Top _ => exact h.elim
    | Single _ => exact h.elim
    | Plain f' p =>
      obtain ⟨-, ⟨ls, hls, hf⟩, -⟩ := h
      simp only [listsOf]
      rw [← hf.length_eq]
      have hlt : ∀ i ∈ ls, i < heap.cells.val.length := fun i hi => by
        obtain ⟨v, hv⟩ := forall₂_left_ex hf i hi
        exact Lists.value_lt hv
      calc ls.length = ls.toFinset.card := (List.toFinset_card_of_nodup hls.2.1).symm
        _ ≤ (Finset.range heap.cells.val.length).card := Finset.card_le_card fun i hi =>
            Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
        _ = heap.cells.val.length := Finset.card_range _
  | top _ => simp [listsOf]
  | single _ => simp [listsOf]

/-- The post of the loop is the post of `end_elements`. -/
theorem endPost_elems {c : EndCtx} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {B : Nat} {π : Place} {l : Expr}
    (hS0 : StpR nodes w wid c.T W heap ps c.W1 c.heap1 c.ps1)
    (hB : (elsStep g)^[c.vs.length] c.B1 ≤ B) (hcs0 : CellsSmall heap → CellsSmall c.heap1)
    (hk : endKind π.expr = some (l, c.first)) (hlp : c.lp = ⟨π.frame, l⟩)
    (hvs : c.vs = listsOf c.a.rep)
    {q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems} (hq : EndPost nodes w wid g c q) :
    ElemsPost nodes w wid c.T W heap ps B (fun R => endFin R π) (fun R => endSrc R π) c.E0 c.F0
      (fun R σ => σ ∈ endFin R π) q := by
  obtain ⟨ps', hS, hl, hcs, hFa, hok, herr⟩ := hq
  have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ = c.a := by
    rw [← hlp]; exact recOf_eq hS.1.rep.table.2.1 hFa
  have hfin : endFin (recOf nodes q.2.1 q.2.2.1 ps') π = c.lp :: endPends c.first c.vs := by
    simp only [endFin, hk]
    rw [hRa, ← hvs, ← hlp]
  have hsrc : endSrc (recOf nodes q.2.1 q.2.2.1 ps') π =
      endAdded (recOf nodes q.2.1 q.2.2.1 ps') c.first c.vs := by
    rw [endSrc_of_kind hk, hRa, ← hvs]
  refine ⟨ps', hS0.trans hS, hl.trans hB, fun x => hcs (hcs0 x), fun hq1 => ?_, fun e he => ?_⟩
  · obtain ⟨hFin, hE, hF⟩ := hok hq1
    beta_reduce
    rw [hfin, hsrc]
    refine ⟨fun σ hσ => ?_, thunksOf_iff hE fun t => ?_, placesOf_iff hF fun σ => ?_⟩
    · rcases List.mem_cons.mp hσ with rfl | hσ
      · exact ⟨c.a, hFa⟩
      · exact hFin σ hσ
    · simp only [mem_endAdded]
    · simp only [mem_endAdded]
  · obtain ⟨σ, hp, hu, hm⟩ := herr e he
    refine ⟨σ, hp, hu, ?_⟩
    beta_reduce
    rw [hfin]
    exact List.mem_cons_of_mem _ hm

/-- **`end_elements`** (`ElemFromE.head`, `tail`): at `first l` or `last l`, the elements and
families of the records of `endSrc` added, the list place and the pending end elements of its lists
finished (`endFin`); on `Err`, one of these, not finished. -/
theorem end_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * elsF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.end_elements W heap p el ⦃ ElemsPost nodes w wid T W heap ps
      (elsF g (load W heap ps)) (fun R => endFin R π) (fun R => endSrc R π) E0 F0
      (fun R σ => σ ∈ endFin R π) ⦄ := by
  obtain ⟨n, hn, hcase⟩ := endNode_of_expr hp.2
  have hRf := grows_recF hg
  have hre : recF g (load W heap ps) ≤ elsF g (load W heap ps) :=
    le_elsF hg (k := 0) (Nat.zero_le _)
  rcases hcase with ⟨hk, hb⟩ | ⟨l, ul, first, hk, hb, hul⟩
  · rw [end_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨ps, StpR.refl hw h, ((grows_elsF hg).2 _), id, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩
    · simp [endFin_of_none hk]
    · exact thunksOf_iff hE fun t => by simp [endSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [endSrc_of_none hk]
  · rw [end_elements_some (hN ▸ hn) hb]
    unfold endCore
    have hp1 : PlaceRep nodes heap { p with expr := ul } ⟨π.frame, l⟩ := ⟨hp.1, hul⟩
    step with rep_F hR hw h hp1 (by omega)
      as ⟨r, W1, heap1, ps1, hS1, hm1, hl1, hok1, herr1, hfo1, hcs1⟩
    cases r with
    | Err e =>
      obtain ⟨rfl, hu⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hre, hcs1, fun hc => by simp at hc, fun e he => ?_⟩
      have he' : { p with expr := ul } = e := by simpa using he
      subst he'
      refine ⟨⟨π.frame, l⟩, heapExtends_place hS1.1.ext hp1, hu, ?_⟩
      simp [endFin, hk]
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      rw [world_lists_of_eq]
      step with QueryLists.lists_of_spec hra as ⟨ls, hls⟩
      rw [← listsOf_eq_repLists] at hls
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hAR : ARec.Rep w ⟨π.frame, l⟩ a := by
        obtain ⟨i, r1, hi, hf, -, -⟩ := id hFa
        have h2 := finRec_of hr1 hi hf
        rw [recOf_eq hr1.table.2.1 hFa] at h2
        exact h2.2
      have hLL : ∀ v ∈ listsOf a.rep, v.IsListLike := fun v hv => by
        apply hAR.listsLike v
        cases hA : a.rep <;> simp_all [listsOf, ARep.parts]
      have hlen : (listsOf a.rep).length ≤ recF g (load W heap ps) := by
        have := listsOf_length_le hra
        have : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        omega
      have hit : (elsStep g)^[(listsOf a.rep).length] (recF g (load W heap ps)) ≤
          elsF g (load W heap ps) := le_elsF hg hlen
      refine spec_mono (end_loop_spec (c := ⟨T, W1, heap1, ps1, recF g (load W heap ps),
        ⟨π.frame, l⟩, a, first, listsOf a.rep, E0, F0⟩) hR hg hls hLL (by dsimp only; omega)
        (W1, heap1, el, 0#usize) ⟨ps1, StpR.refl hw1 hr1, Nat.zero_le _, hl1, id, hFa,
          by simp, ?_, ?_⟩) ?_
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [EndSrc]
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [EndSrc]
      · intro q hq
        exact endPost_elems (c := ⟨T, W1, heap1, ps1, recF g (load W heap ps),
          ⟨π.frame, l⟩, a, first, listsOf a.rep, E0, F0⟩) hS1 hit hcs1 hk rfl rfl hq

end Lemma.Link.QueryWorld
