module
public import Proofs.Query.RustWorldElemsFindPure
public import Proofs.Query.RustWorldElemsEnd
public import Proofs.Query.RustWorldRulesBody
public import Proofs.Steps.ListsFound

/-! Part C9c of goal 5, run 2: **`conditions`** (`world.rs`): over the elements of one list of
`find l c` at `π`, the thunk of each, the set of its condition place (`element_place`) and, where
the condition may be `true`, whether it may be forced (a ready thunk, or a pending one whose place
has an outcome; `true` elsewhere), up to the first condition that may not be `false`. Against the
map `R` of the records of the world after it: the conditions are `findPrefix (condReps R π c ts)`,
whether each may be forced `maskF` of them and `forcedB R` (C9b run 15: the pending place is
recalled only where the condition may be `true`; `foundAt_maskF`, `findCompletes_maskF`,
`findReads_maskF`: the same answers as `forcedB R`), and the places it finishes `condFinL R`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## `element_place` -/

/-- **`element_place`**: the place of an expression in the frame of an element, at most one cell
more, which holds three cells (`frame_extend_grow`). -/
theorem element_place_grow (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    {operator frame thunk j expr : Usize} {Φ : Frame} {op : Expr} {t : Ir.Thunk} {jl : Nat}
    {e : Expr} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : NatRep j jl) (he : ExprRep nodes expr.val e) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      HeapGrow nodes 4 heap r.2 ∧ (CellsSmall heap → CellsSmall r.2) ∧
      PlaceRep nodes r.2 r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  obtain ⟨f, heap', e1, hG, hcs, hF⟩ := frame_extend_grow hwe hw hroom hΦ hop ht hj
  unfold eval.reads.element_place
  rw [e1, bind_ok]
  simp only [Std.uncurry_apply_pair, spec_ok]
  exact ⟨hG, hcs, hF, he⟩

/-! ## Lists of the conditions -/

theorem condReps_congr {R R' : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFinL R π c ts, R' σ = R σ) : condReps R' π c ts = condReps R π c ts := by
  apply List.ext_getElem (by simp [condReps_length])
  intro i h1 h2
  simp only [condReps, List.getElem_mapIdx]
  simp only [condReps_length] at h1
  rw [h _ (mem_condFinL.mpr ⟨i, h1, Or.inl rfl⟩)]

theorem condFinL_congr {R R' : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFinL R π c ts, R' σ = R σ) : condFinL R' π c ts = condFinL R π c ts := by
  unfold condFinL
  rw [condReps_congr h]

/-- Whether each element may be forced, as `conditions` sets it, against a later map that keeps
the records of the places it finished: the same (the place of an element is read only where its
condition may be `true`, and there it is finished). -/
theorem maskF_congr {R R' : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk}
    (h : ∀ σ ∈ condFinL R π c ts, R' σ = R σ) :
    maskF (condReps R' π c ts) (ts.map (forcedB R')) =
      maskF (condReps R π c ts) (ts.map (forcedB R)) := by
  rw [condReps_congr h]
  apply List.ext_getElem (by simp [maskF_length, condReps_length])
  intro i h1 h2
  simp only [maskF_length, condReps_length, List.length_map, Nat.min_self] at h1
  simp only [maskF, List.getElem_zipWith, List.getElem_map, condReps, List.getElem_mapIdx]
  by_cases hb : (R (condPlace π c ts[i] i)).rep.mayBool true = true
  · simp only [hb, Bool.not_true, Bool.false_or]
    cases ht : ts[i] with
    | ready v => rfl
    | pending e Ψ =>
      simp only [forcedB]
      rw [h ⟨Ψ, e⟩ (mem_condFinL.mpr ⟨i, h1, Or.inr ⟨hb, by rw [ht]; rfl⟩⟩)]
  · simp [hb]

theorem condReps_take_succ (R : Place → ARec) (π : Place) (c : Expr) {ts : List Thunk} {k : Nat}
    (hk : k < ts.length) :
    condReps R π c (ts.take (k + 1)) =
      condReps R π c (ts.take k) ++ [(R (condPlace π c ts[k] k)).rep] := by
  rw [condReps_take, condReps_take, List.take_add_one]
  congr 1
  rw [condReps_getElem?, List.getElem?_eq_getElem hk]
  rfl

theorem forced_take_succ (R : Place → ARec) {ts : List Thunk} {k : Nat} (hk : k < ts.length) :
    (ts.take (k + 1)).map (forcedB R) = (ts.take k).map (forcedB R) ++ [forcedB R ts[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append]
  rfl

theorem mem_condFinL_succ {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {k : Nat}
    (hk : k < ts.length) {σ : Place} :
    σ ∈ condFinL R π c (ts.take (k + 1)) ↔ σ ∈ condFinL R π c (ts.take k) ∨
      σ = condPlace π c ts[k] k ∨
      ((R (condPlace π c ts[k] k)).rep.mayBool true = true ∧ pendingPlace ts[k] = some σ) := by
  rw [mem_condFinL_take, mem_condFinL_take]
  constructor
  · rintro ⟨i, hi, hik, h⟩
    by_cases hlt : i < k
    · exact Or.inl ⟨i, hi, hlt, h⟩
    · have : i = k := by omega
      subst this
      exact Or.inr h
  · rintro (⟨i, hi, hik, h⟩ | h)
    · exact ⟨i, hi, by omega, h⟩
    · exact ⟨k, hk, by omega, h⟩

theorem dropLast_snoc_all {l : List ARep} {a : ARep} (h : l.all (ARep.mayBool false) = true) :
    (l ++ [a]).dropLast.all (ARep.mayBool false) = true := by
  rw [List.dropLast_concat]
  exact h

/-! ## The loop of `conditions` -/

/-- The load after one turn of `conditions`: an element and its condition place (at most eight
cells and cells held), the set of the condition place, then the set of the element's place. -/
def condStep (g : Nat → Nat) (n : Nat) : Nat := recF g (recF g (n + 8))

theorem grows_condStep {g : Nat → Nat} (hg : Grows g) : Grows (condStep g) := by
  have hR := grows_recF hg
  refine ⟨fun a b h => hR.1 (hR.1 (by omega)), fun n => ?_⟩
  have h1 := hR.2 (n + 8)
  have h2 := hR.2 (recF g (n + 8))
  unfold condStep
  omega

theorem condStep_ge {g : Nat → Nat} (hg : Grows g) (n : Nat) :
    recF g (n + 8) ≤ condStep g n ∧ n + 8 ≤ condStep g n := by
  have hR := grows_recF hg
  have h1 := hR.2 (n + 8)
  have h2 := hR.2 (recF g (n + 8))
  unfold condStep
  omega

/-- The fixed data of `conditions`: from the world `W1` (the heap `heap1`, the places `ps1`) with the
load bound `B1`, at the place `π` of `find`, the condition `c`, over the list whose elements are
`ts`. -/
structure CondCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  π : Place
  c : Expr
  ts : List Thunk

/-- The invariant of the loop of `conditions` after `k` elements (`k` the length of the reps): the
thunks, the reps of the condition places and whether each element may be forced, against the map of
the records of the world; the places finished; all but the last condition may be `false`, and `go`
says whether the last may too. -/
def CondInvP (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : CondCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (tv : alloc.vec.Vec Usize) (rv : alloc.vec.Vec eval.query.table.Rep)
    (fv : alloc.vec.Vec Bool) (go : Bool) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ rv.val.length ≤ c.ts.length ∧
    load Wk hk ps ≤ (condStep g)^[rv.val.length] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    List.Forall₂ (fun (i : Usize) t => ThunkRep nodes hk i.val t) tv.val
      (c.ts.take rv.val.length) ∧
    List.Forall₂ (RepRep nodes hk) rv.val
      (condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length)) ∧
    fv.val = maskF (condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length))
      ((c.ts.take rv.val.length).map (forcedB (recOf nodes Wk hk ps))) ∧
    (∀ σ ∈ condFinL (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length),
      ∃ a, FinRec nodes Wk hk ps σ a) ∧
    (condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length)).dropLast.all
      (ARep.mayBool false) ∧
    go = (condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length)).all
      (ARep.mayBool false)

/-- The post of `conditions`, against the map `R` of the records of the world after it. -/
def CondPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : CondCtx)
    (q : core.result.Result eval.query.world.Conditions eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2 ps' ∧
    load q.2.1 q.2.2 ps' ≤ (condStep g)^[c.ts.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2) ∧
    (∀ cs, q.1 = .Ok cs →
      List.Forall₂ (fun (i : Usize) t => ThunkRep nodes q.2.2 i.val t) cs.ts.val
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length) ∧
      List.Forall₂ (RepRep nodes q.2.2) cs.reps.val
        (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)) ∧
      cs.forced.val = maskF (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts))
        ((c.ts.map (forcedB (recOf nodes q.2.1 q.2.2 ps'))).take
          (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length) ∧
      ∀ σ ∈ condFinL (recOf nodes q.2.1 q.2.2 ps') c.π c.c
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length),
        ∃ a, FinRec nodes q.2.1 q.2.2 ps' σ a) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ condFinL (recOf nodes q.2.1 q.2.2 ps') c.π c.c
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length))

/-- The post of a turn of the loop of `conditions` from `k` elements. -/
def CondTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : CondCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec Usize × alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool)
      ((core.result.Result eval.query.world.Conditions eval.outcome.Place) ×
        eval.query.world.World × eval.heap.Heap)) : Prop :=
  match r with
  | .done y => CondPost nodes w wid g c y
  | .cont x' => (∃ ps, CondInvP nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.1 x'.2.2.2.2.1
      x'.2.2.2.2.2) ∧ c.ts.length - x'.2.2.2.1.val.length < c.ts.length - k

/-- The invariant at a world after it: the same lists, against the map of the later world. -/
theorem condInv_stable {c : CondCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {k : Nat}
    (hS0 : StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps)
    (hFin : ∀ σ ∈ condFinL (recOf nodes Wk hk ps) c.π c.c (c.ts.take k),
      ∃ a, FinRec nodes Wk hk ps σ a)
    {W' : eval.query.world.World} {h' : eval.heap.Heap} {ps' : List Place}
    (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧
    (∀ σ ∈ condFinL (recOf nodes W' h' ps') c.π c.c (c.ts.take k),
      ∃ a, FinRec nodes W' h' ps' σ a) ∧
    condReps (recOf nodes W' h' ps') c.π c.c (c.ts.take k) =
      condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take k) ∧
    maskF (condReps (recOf nodes W' h' ps') c.π c.c (c.ts.take k))
        ((c.ts.take k).map (forcedB (recOf nodes W' h' ps'))) =
      maskF (condReps (recOf nodes Wk hk ps) c.π c.c (c.ts.take k))
        ((c.ts.take k).map (forcedB (recOf nodes Wk hk ps))) ∧
    condFinL (recOf nodes W' h' ps') c.π c.c (c.ts.take k) =
      condFinL (recOf nodes Wk hk ps) c.π c.c (c.ts.take k) := by
  obtain ⟨hFin', hrec'⟩ := fin_stable hS0.1.rep hS
    (L := fun σ => σ ∈ condFinL (recOf nodes Wk hk ps) c.π c.c (c.ts.take k)) hFin
  have hcf := condFinL_congr hrec'
  exact ⟨hS0.trans hS, fun σ hσ => hFin' σ (hcf ▸ hσ), condReps_congr hrec', maskF_congr hrec',
    hcf⟩

/-- The end of a turn: the thunk `t` of the element `k`, the set `val` of its condition place (whose
record is `a`), and whether it may be forced (`f`) pushed. -/
theorem cond_push (hg : Grows g) {c : CondCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize} {rv : alloc.vec.Vec eval.query.table.Rep}
    {fv : alloc.vec.Vec Bool}
    (h : CondInvP nodes w wid g c ps Wk hk tv rv fv true) (hkl : rv.val.length < c.ts.length)
    (hlen : c.ts.length ≤ c.B1) (hroom : (condStep g)^[c.ts.length] c.B1 + 3 ≤ Usize.max)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (hS : StpR nodes w wid c.T Wk hk ps W2 h2 ps2)
    (hl2 : load W2 h2 ps2 ≤ (condStep g)^[rv.val.length + 1] c.B1)
    (hcs : CellsSmall hk → CellsSmall h2) {t : Usize}
    (ht : ThunkRep nodes h2 t.val c.ts[rv.val.length]) {val : eval.query.table.Rep} {a : ARec}
    (hra : RepRep nodes h2 val a.rep)
    (hFa : FinRec nodes W2 h2 ps2 (condPlace c.π c.c c.ts[rv.val.length] rv.val.length) a)
    (hpF : a.rep.mayBool true = true →
      ∀ σ, pendingPlace c.ts[rv.val.length] = some σ → ∃ b, FinRec nodes W2 h2 ps2 σ b)
    {f : Bool} (hf : f = (!a.rep.mayBool true || forcedB (recOf nodes W2 h2 ps2) c.ts[rv.val.length])) :
    (do
      let ts1 ← alloc.vec.Vec.push tv t
      let reps1 ← alloc.vec.Vec.push rv val
      let forced1 ← alloc.vec.Vec.push fv f
      ok (cont (W2, h2, ts1, reps1, forced1, a.rep.mayBool false)) :
      Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
        alloc.vec.Vec Usize × alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool)
        ((core.result.Result eval.query.world.Conditions eval.outcome.Place) ×
          eval.query.world.World × eval.heap.Heap))) ⦃ CondTurn nodes w wid g c rv.val.length ⦄ := by
  obtain ⟨hSk, -, -, hcsk, htv, hrv, hfv, hFin, hdl, hgo⟩ := h
  set k := rv.val.length with hkdef
  obtain ⟨hS2, hFin2, hcr, hfr, -⟩ := condInv_stable hSk hFin hS
  have hnd2 := hS.1.rep.table.2.1
  have hR2 : recOf nodes W2 h2 ps2 (condPlace c.π c.c c.ts[k] k) = a := recOf_eq hnd2 hFa
  have hlt : rv.val.length < Usize.max := by
    have h1 := le_iterate (grows_condStep hg) c.ts.length c.B1
    omega
  have htl : tv.val.length = k := by
    rw [htv.length_eq]; simp; omega
  have hfl : fv.val.length = k := by
    rw [hfv, maskF_length]; simp [condReps_length]; omega
  obtain ⟨tv1, e1, htv1⟩ := vpush_ok tv t (by omega)
  obtain ⟨rv1, e2, hrv1⟩ := vpush_ok rv val (by omega)
  obtain ⟨fv1, e3, hfv1⟩ := vpush_ok fv f (by omega)
  rw [e1, bind_ok, e2, bind_ok, e3, bind_ok, spec_ok]
  have hk1 : rv1.val.length = k + 1 := by rw [hrv1, List.length_append, List.length_singleton]
  refine ⟨⟨ps2, ?_⟩, ?_⟩
  swap
  · dsimp only
    rw [hk1]; omega
  dsimp only
  refine ⟨hS2, by rw [hk1]; omega, by rw [hk1]; exact hl2,
    fun x => hcs (hcsk x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk1, htv1, List.take_add_one, List.getElem?_eq_getElem hkl]
    exact List.rel_append (htv.imp fun _ _ x => heapExtends_thunk hS.1.ext x) (.cons ht .nil)
  · rw [hk1, hrv1, condReps_take_succ _ _ _ hkl, hcr, hR2]
    exact List.rel_append (hrv.imp fun _ _ x => repRep_mono hS.1.ext x) (.cons hra .nil)
  · rw [hk1, hfv1, forced_take_succ _ hkl, condReps_take_succ _ _ _ hkl,
      maskF_append (by simp [condReps_length]), hR2, hfr, ← hfv, hf]
    rfl
  · intro σ hσ
    rw [hk1] at hσ
    rcases (mem_condFinL_succ hkl).mp hσ with hσ | rfl | ⟨hb, hσ⟩
    · exact hFin2 σ hσ
    · exact ⟨a, hFa⟩
    · rw [hR2] at hb
      exact hpF hb σ hσ
  · rw [hk1, condReps_take_succ _ _ _ hkl, hcr]
    exact dropLast_snoc_all hgo.symm
  · rw [hk1, condReps_take_succ _ _ _ hkl, hcr, hR2, List.all_append, ← hgo]
    simp

/-- The loop stops: the conditions are the prefix. -/
theorem cond_done {c : CondCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize} {rv : alloc.vec.Vec eval.query.table.Rep}
    {fv : alloc.vec.Vec Bool} {go : Bool}
    (h : CondInvP nodes w wid g c ps Wk hk tv rv fv go)
    (hstop : rv.val.length = c.ts.length ∨ go = false) (hg : Grows g) :
    CondPost nodes w wid g c (.Ok { ts := tv, reps := rv, forced := fv }, Wk, hk) := by
  obtain ⟨hSk, hkl, hlk, hcsk, htv, hrv, hfv, hFin, hdl, hgo⟩ := h
  set k := rv.val.length with hkdef
  set R := recOf nodes Wk hk ps
  have hrl : (condReps R c.π c.c c.ts).length = c.ts.length := condReps_length _ _ _ _
  have hpre : findPrefix (condReps R c.π c.c c.ts) = (condReps R c.π c.c c.ts).take k := by
    rw [condReps_take] at hdl hgo
    refine findPrefix_of_stop _ k (by omega) hdl ?_
    rcases hstop with hs | hs
    · exact Or.inl (by omega)
    · exact Or.inr (hgo ▸ hs)
  have hm : (findPrefix (condReps R c.π c.c c.ts)).length = k := by
    rw [hpre]; simp; omega
  refine ⟨ps, hSk, hlk.trans (iterate_le_iterate (grows_condStep hg) hkl _), hcsk,
    fun cs hcs => ?_, fun e he => nomatch he⟩
  have hcs' : cs = { ts := tv, reps := rv, forced := fv } := by simpa using hcs.symm
  subst hcs'
  refine ⟨?_, ?_, ?_, ?_⟩
  · show List.Forall₂ _ tv.val _
    rw [hm]; exact htv
  · show List.Forall₂ _ rv.val _
    rw [hpre, ← condReps_take]; exact hrv
  · show fv.val = _
    rw [hm, hpre, ← condReps_take, ← List.map_take, hfv]
  · rw [hm]; exact hFin

/-- An error at the element `k`: its condition place or its place, not finished. -/
theorem cond_err (hg : Grows g) {c : CondCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize} {rv : alloc.vec.Vec eval.query.table.Rep}
    {fv : alloc.vec.Vec Bool}
    (h : CondInvP nodes w wid g c ps Wk hk tv rv fv true) (hkl : rv.val.length < c.ts.length)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (hS : StpR nodes w wid c.T Wk hk ps W2 h2 ps2)
    (hl2 : load W2 h2 ps2 ≤ (condStep g)^[rv.val.length + 1] c.B1)
    (hcs : CellsSmall hk → CellsSmall h2) {e : eval.outcome.Place} {σ : Place}
    (hp : PlaceRep nodes h2 e σ) (hu : Unfin W2 ps2 σ)
    (hσ : σ = condPlace c.π c.c c.ts[rv.val.length] rv.val.length ∨
      ((recOf nodes W2 h2 ps2 (condPlace c.π c.c c.ts[rv.val.length] rv.val.length)).rep.mayBool
        true = true ∧ pendingPlace c.ts[rv.val.length] = some σ)) :
    CondPost nodes w wid g c (.Err e, W2, h2) := by
  obtain ⟨hSk, -, -, hcsk, -, -, -, hFin, -, hgo⟩ := h
  set k := rv.val.length with hkdef
  obtain ⟨hS2, -, hcr, -, -⟩ := condInv_stable hSk hFin hS
  refine ⟨ps2, hS2, hl2.trans (iterate_le_iterate (grows_condStep hg) hkl _),
    fun x => hcs (hcsk x), fun cs hc => by simp at hc, fun e' he => ?_⟩
  have he' : e = e' := by simpa using he
  subst he'
  refine ⟨σ, hp, hu, mem_condFinL_take.mpr ⟨k, hkl, ?_, hσ⟩⟩
  have hall : ((condReps (recOf nodes W2 h2 ps2) c.π c.c c.ts).take k).all (ARep.mayBool false) := by
    rw [← condReps_take, hcr, ← hgo]
  exact findPrefix_length_gt _ k hall (by rw [condReps_length]; exact hkl)

/-- The data of the Rust that a turn of `conditions` reads: the list `list` whose elements are
`c.ts`, the place `pi` of `find` and the condition `cond`. -/
structure CondIn (nodes : List ir.program.Node) (c : CondCtx) (pi : eval.outcome.Place)
    (list cond : Usize) : Prop where
  list : ∃ v, ValueRep nodes c.heap1 list.val v ∧ v.asList? = some c.ts
  pi : PlaceRep nodes c.heap1 pi c.π
  cond : ExprRep nodes cond.val c.c
  len : c.ts.length ≤ c.B1
  small : c.ts.length ≤ 2 ^ 30

/-- A turn of the loop of `conditions`. -/
theorem cond_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : CondCtx} {pi : eval.outcome.Place} {list cond n : Usize} (hin : CondIn nodes c pi list cond) (hn : n.val = c.ts.length)
    (hroom : 2 * (condStep g)^[c.ts.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {tv : alloc.vec.Vec Usize} {rv : alloc.vec.Vec eval.query.table.Rep}
    {fv : alloc.vec.Vec Bool} {go : Bool} (h : CondInvP nodes w wid g c ps Wk hk tv rv fv go) :
    eval.query.world.World.conditions_loop.body pi list cond n Wk hk tv rv fv go ⦃
      CondTurn nodes w wid g c rv.val.length ⦄ := by
  obtain ⟨v, hv, hts⟩ := hin.list
  have hSk := h.1
  have hkv := h.2.1
  have hlk := h.2.2.1
  have hwk := hSk.1.wf
  have hrk := hSk.1.rep
  have hGs := grows_condStep hg
  have hBf : (condStep g)^[rv.val.length] c.B1 ≤ (condStep g)^[c.ts.length] c.B1 :=
    iterate_le_iterate hGs hkv _
  have hck : hk.cells.val.length + ps.length ≤ load Wk hk ps := by unfold load; omega
  unfold eval.query.world.World.conditions_loop.body
  cases go with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact cond_done h (Or.inr rfl) hg
  | true =>
  simp only [↓reduceIte]
  split_ifs with hlt
  swap
  · simp only [spec_ok]
    have : rv.val.length = c.ts.length := by
      have : ¬ rv.val.length < n.val := hlt
      rw [hn] at this; omega
    exact cond_done h (Or.inl this) hg
  have hkl : rv.val.length < c.ts.length := by
    have : rv.val.length < n.val := hlt
    rw [hn] at this; exact this
  set k := rv.val.length with hkdef
  have hstep := condStep_ge hg ((condStep g)^[k] c.B1)
  have hk1 : (condStep g)^[k + 1] c.B1 ≤ (condStep g)^[c.ts.length] c.B1 :=
    iterate_le_iterate hGs hkl _
  have hsucc : (condStep g)^[k + 1] c.B1 = condStep g ((condStep g)^[k] c.B1) :=
    Function.iterate_succ_apply' _ _ _
  have hxk : ValueRep nodes hk list.val v := heapExtends_value hSk.1.ext hv
  have hck2 : hk.cells.val.length + 2 < Usize.max := by omega
  have hkU : (alloc.vec.Vec.len rv).val = k := by simp [hkdef]
  step with spec_and (Lists.element_spec hk list (alloc.vec.Vec.len rv) v c.ts hwk hck2 hxk hts
    (by rw [hkU]; exact hkl))
    (element_grow hwk hck2 hxk hts (by rw [hkU]; exact hkl)) as ⟨t, ha, hga, hta, hGa⟩
  have hta' : ThunkRep nodes ha t.val c.ts[k] := by simpa [hkdef] using hta
  obtain ⟨i1, e1, hi1⟩ := Cursor.usize_succ (k := alloc.vec.Vec.len rv) (by
    rw [hkU]; have := hin.len; have := le_iterate hGs c.ts.length c.B1; omega)
  rw [e1, bind_ok]
  rw [hkU] at hi1
  have hnat : NatRep i1 (k + 1) := ⟨hi1, by have := hin.small; unfold nameLimit; omega⟩
  have hca : ha.cells.val.length + 2 ≤ Usize.max := by
    have := hGa.2.2
    have : load Wk hk ps = hk.cells.val.length + kidsSum hk hk.cells.val.length +
      Wk.renamer.memo.entries.val.length + ps.length := rfl
    omega
  have hpi := hin.pi
  step with element_place_grow hwe hga.2.1 hca
    (heapExtends_frame (heapExtends_trans hSk.1.ext hGa.1) hpi.1) hpi.2 hta' hnat hin.cond
    as ⟨cp, hb, hGb, hcsb, hcp⟩
  have hGab := hGa.trans hGb
  obtain ⟨hSab, hlab⟩ := stpR_heap hrk hGab
  have hwb := hSab.1.wf
  have hrb := hSab.1.rep
  have hroomb : recF g (load Wk hb ps) + 2 ≤ Usize.max := by
    have := (grows_recF hg).1 (show load Wk hb ps ≤ (condStep g)^[k] c.B1 + 8 by omega)
    omega
  step with rep_F hR hwb hrb hcp hroomb
    as ⟨r, W3, h3, ps3, hS3, hm3, hl3, hok3, herr3, hfo3, hcs3⟩
  have hS03 := hSab.trans hS3
  have hl3' : load W3 h3 ps3 ≤ recF g ((condStep g)^[k] c.B1 + 8) :=
    hl3.trans ((grows_recF hg).1 (by omega))
  have hcs03 : CellsSmall hk → CellsSmall h3 := fun x => hcs3 (hcsb (hga.2.2.2 x))
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr3 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact cond_err hg h hkl hS03 (by rw [hsucc]; have := (condStep_ge hg ((condStep g)^[k] c.B1)).1; omega)
      hcs03 (heapExtends_place hS3.1.ext hcp) hu (Or.inl rfl)
  | Ok val =>
    obtain ⟨a, hra, hFa⟩ := hok3 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    step with QueryDecide.may_bool_spec hra false as ⟨go1, hgo1⟩
    subst hgo1
    have ht3 : ThunkRep nodes h3 t.val c.ts[k] :=
      heapExtends_thunk (heapExtends_trans hGb.1 hS3.1.ext) hta'
    step with pending_place_spec ht3 as ⟨o1, ho1r, ho1p⟩
    cases hτ : c.ts[k] with
    | ready vv =>
      rw [ho1r vv hτ]
      dsimp only
      refine cond_push hg h hkl hin.len (by omega) hS03 (by rw [hsucc]; omega) hcs03 ht3 hra hFa
        (fun _ σ hσ => by rw [hτ] at hσ; cases hσ) ?_
      rw [hτ]; simp [forcedB]
    | pending ex Ψ =>
      obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτ
      dsimp only
      step with QueryDecide.may_bool_spec hra true as ⟨bt, hbt⟩
      subst hbt
      by_cases hmt : a.rep.mayBool true = true
      swap
      · have hmf : a.rep.mayBool true = false := by simpa using hmt
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        refine cond_push hg h hkl hin.len (by omega) hS03 (by rw [hsucc]; omega) hcs03 ht3 hra hFa
          (fun hb => absurd hb hmt) ?_
        simp [hmf]
      simp only [hmt, ↓reduceIte]
      have hroom3 : recF g (load W3 h3 ps3) + 2 ≤ Usize.max := by
        have := (grows_recF hg).1 hl3'
        have : recF g (recF g ((condStep g)^[k] c.B1 + 8)) = condStep g ((condStep g)^[k] c.B1) :=
          rfl
        omega
      step with rep_F hR hS3.1.wf hS3.1.rep hpp hroom3
        as ⟨r1, W4, h4, ps4, hS4, hm4, hl4, hok4, herr4, hfo4, hcs4⟩
      have hS04 := hS03.trans hS4
      have hl4' : load W4 h4 ps4 ≤ (condStep g)^[k + 1] c.B1 := by
        rw [hsucc]
        exact hl4.trans ((grows_recF hg).1 hl3')
      have hFa4 : FinRec nodes W4 h4 ps4 (condPlace c.π c.c c.ts[k] k) a :=
        (recOf_stable hS4.keepsR hS4.1.ext hS4.1.pre hS3.1.rep.table.2.1
          hS4.1.rep.table.2.1 hFa).1
      have hRa4 : recOf nodes W4 h4 ps4 (condPlace c.π c.c c.ts[k] k) = a :=
        recOf_eq hS4.1.rep.table.2.1 hFa4
      cases r1 with
      | Err e =>
        obtain ⟨rfl, hu⟩ := herr4 _ rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        exact cond_err hg h hkl hS04 hl4' (fun x => hcs4 (hcs03 x))
          (heapExtends_place hS4.1.ext hpp) hu (Or.inr ⟨by rw [hRa4]; exact hmt, by rw [hτ]; rfl⟩)
      | Ok val1 =>
        obtain ⟨a1, hra1, hFa1⟩ := hok4 val1 rfl
        rw [branch_ok', bind_ok]
        dsimp only
        step with QuerySearch.rep_isEmptyB_spec hra1 as ⟨b, hb⟩
        have hR4 : recOf nodes W4 h4 ps4 ⟨Ψ, ex⟩ = a1 := recOf_eq hS4.1.rep.table.2.1 hFa1
        refine cond_push hg h hkl hin.len (by omega) hS04 hl4' (fun x => hcs4 (hcs03 x))
          (heapExtends_thunk hS4.1.ext ht3) (repRep_mono hS4.1.ext hra) hFa4
          (fun _ σ hσ => by
            rw [hτ] at hσ
            cases hσ
            exact ⟨a1, hFa1⟩) ?_
        rw [hτ]
        simp [forcedB, hR4, hb, hmt]

/-- **The loop of `conditions`**. -/
theorem cond_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : CondCtx} {pi : eval.outcome.Place} {list cond n : Usize}
    (hin : CondIn nodes c pi list cond) (hn : n.val = c.ts.length)
    (hroom : 2 * (condStep g)^[c.ts.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize ×
      alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool)
    (hx : ∃ ps, CondInvP nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :
    loop (fun (s1, h1, t1, r1, f1, g1) =>
      eval.query.world.World.conditions_loop.body pi list cond n s1 h1 t1 r1 f1 g1) x ⦃
      CondPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize ×
      alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool) =>
      c.ts.length - q.2.2.2.1.val.length)
    (inv := fun q => ∃ ps, CondInvP nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
      q.2.2.2.2.2)
  · rintro ⟨Wk, hk, tv, rv, fv, go⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (cond_body_spec hR hg hwe hin hn hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-- **`conditions`** over one list of `find l c` at `π`: from a world with the load at most
`c.B1`, against the map `R` of the records of the world after it, the thunks of the elements, the
sets of the condition places `findPrefix (condReps R π c ts)`, whether each element may be forced
(`maskF` of them and `forcedB R`), up to the first condition that may not be `false`; those places
(`condFinL R`: a pending element's place only where its condition may be `true`) finished; on
`Err`, one of them not finished. -/
theorem conditions_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {c : CondCtx} {pi : eval.outcome.Place} {list cond : Usize}
    (hin : CondIn nodes c pi list cond)
    (hw : WfHeap nodes c.heap1) (h : WorldRep nodes c.heap1 c.W1 w wid c.ps1 c.T)
    (hl : load c.W1 c.heap1 c.ps1 ≤ c.B1)
    (hroom : 2 * (condStep g)^[c.ts.length] c.B1 + 3 ≤ Usize.max) :
    eval.query.world.World.conditions c.W1 c.heap1 pi list cond ⦃ CondPost nodes w wid g c ⦄ := by
  obtain ⟨v, hv, hts⟩ := hin.list
  unfold eval.query.world.World.conditions
  step with Lists.list_len_spec c.heap1 list v hv as ⟨o, ho⟩
  rw [hts] at ho
  cases o with
  | none => exact ho.elim
  | some n =>
    simp only [core.option.Option.expect, Result.ofOption, bind_ok]
    unfold eval.query.world.World.conditions_loop
    refine cond_loop_spec hR hg hwe hin ho hroom _ ⟨c.ps1, StpR.refl hw h, by simp, by simpa using hl,
      id, by simp, by simp [condReps], by simp [condReps, maskF], by simp [condFinL, condFinP],
      by simp [condReps], by simp [condReps]⟩

end Lemma.Link.QueryWorld
