module
public import Proofs.Query.RoomLedgerElemsD

/-! The room of `compute`, route B, layer 4 (rd-run-13): **`conditions` in the ledger**
(`conditions_L`). Over one list of `find l c` at `π`, each turn takes an element (`element`,
`elemCost` cells of the list's value) and makes the place of its condition in the frame of the
element (`element_place`: one frame, at most one cell, `element_place_cells`), both charged to the
open run, then reads the set of the condition place and, where the condition may be `true`, the
set of the element's place (`rep_L`, the renamer's cells). The turns stop after the first condition
that may not be `false`.

The number of turns is a fact of the world (`condCount`): whether a condition place may be `false`
is the same for every exact record of it (`mayBool_det`), so it is `MayB w σ false`, and the turns
are the conditions up to the first that is not. One run charges exactly
`condCount w π c ts 0 * (elemCost v + 1)` over the list `v` with the elements `ts`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## Whether a place may be a boolean, by the world -/

/-- **Every exact record of a place has the same `mayBool`**: `top` exactly when the place may have
a `present` source, `single r` exactly when its outcomes are `val r` with `r` rigid, `plain`
otherwise. -/
theorem mayBool_det {σ : Place} {a a' : ARec} (h : ARec.Rep w σ a) (h' : ARec.Rep w σ a')
    (b : Bool) : a.rep.mayBool b = a'.rep.mayBool b := by
  have key : ∀ {a a' : ARec}, ARec.Rep w σ a → ARec.Rep w σ a' → ∀ r, a.rep = .single r →
      a'.rep = .single r := by
    intro a a' h h' r hr
    have hm : MayOut w σ (.val r) := ((h.single r hr).2 _).mpr rfl
    rcases ha' : a'.rep with p | r' | ⟨f, p⟩
    · exfalso
      obtain ⟨q, hq⟩ := h.top.mpr (h'.top.mp ⟨p, ha'⟩)
      rw [hr] at hq
      cases hq
    · have := ((h'.single r' ha').2 _).mp hm
      cases this
      rfl
    · exact absurd hm ((h'.plain f p ha').1 r (h.single r hr).1)
  rcases ha : a.rep with p | r | ⟨f, p⟩
  · obtain ⟨q, hq⟩ := h'.top.mpr (h.top.mp ⟨p, ha⟩)
    rw [hq]
    rfl
  · rw [key h h' r ha]
  · rcases ha' : a'.rep with p' | r' | ⟨f', p'⟩
    · exfalso
      obtain ⟨q, hq⟩ := h.top.mpr (h'.top.mp ⟨p', ha'⟩)
      rw [ha] at hq
      cases hq
    · have := key h' h r' ha'
      rw [ha] at this
      cases this
    · rfl

/-- **The place may be the boolean `b`** (`ARep.mayBool` of its exact records). -/
def MayB (w : World) (σ : Place) (b : Bool) : Prop :=
  ∃ a, ARec.Rep w σ a ∧ a.rep.mayBool b = true

theorem mayB_iff {σ : Place} {a : ARec} (h : ARec.Rep w σ a) (b : Bool) :
    a.rep.mayBool b = true ↔ MayB w σ b := by
  refine ⟨fun hb => ⟨a, h, hb⟩, ?_⟩
  rintro ⟨a', h', hb⟩
  rw [mayBool_det h h' b]
  exact hb

/-! ## The turns of `conditions` -/

/-- **The turns of `conditions`** over the elements `ts` from the position `j`: each element, up to
the first whose condition place may not be `false`. -/
noncomputable def condCount (w : World) (π : Place) (c : Expr) : List Thunk → Nat → Nat
  | [], _ => 0
  | t :: ts, j => 1 + if MayB w (condPlace π c t j) false then condCount w π c ts (j + 1) else 0

/-- The turns go past every element before `k` whose condition may be `false`. -/
theorem condCount_ge {π : Place} {c : Expr} :
    ∀ (ts : List Thunk) (j k : Nat),
      (∀ i (hi : i < ts.length), i < k → MayB w (condPlace π c ts[i] (j + i)) false) →
      k < ts.length → k + 1 ≤ condCount w π c ts j
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | t :: ts, j, k, h, hk => by
    unfold condCount
    rcases k with _ | k
    · omega
    · have h0 : MayB w (condPlace π c t j) false := by
        have := h 0 (by simp) (by omega)
        simpa using this
      simp only [h0, ↓reduceIte]
      have := condCount_ge ts (j + 1) k (fun i hi hik => by
        have := h (i + 1) (by simp; omega) (by omega)
        rw [show j + 1 + i = j + (i + 1) by omega]
        simpa using this) (by simp at hk; omega)
      omega

/-- The conditions of the first `k` elements that may be `false`, against exact records, may be
`false` in the world. -/
theorem prefix_mayB {R : Place → ARec} {π : Place} {c : Expr} {ts : List Thunk} {k : Nat}
    (hall : (condReps R π c (ts.take k)).all (ARep.mayBool false) = true)
    (hex : ∀ i (hi : i < ts.length), i < k →
      ARec.Rep w (condPlace π c ts[i] i) (R (condPlace π c ts[i] i))) :
    ∀ i (hi : i < ts.length), i < k → MayB w (condPlace π c ts[i] (0 + i)) false := by
  intro i hi hik
  rw [Nat.zero_add]
  refine ⟨_, hex i hi hik, ?_⟩
  have hmem : (R (condPlace π c ts[i] i)).rep ∈ condReps R π c (ts.take k) := by
    rw [List.mem_iff_getElem?]
    refine ⟨i, ?_⟩
    rw [condReps_getElem?]
    simp [hik, List.getElem?_eq_getElem hi]
  exact List.all_eq_true.mp hall _ hmem

/-- **The places `conditions` gives ids to over the elements `ts`**: the condition place of each
element it takes, and the element's place where its condition may be `true`. -/
def CondTouch (w : World) (π : Place) (c : Expr) (ts : List Thunk) (σ : Place) : Prop :=
  ∃ k t, ts[k]? = some t ∧ k < condCount w π c ts 0 ∧
    (σ = condPlace π c t k ∨ (MayB w (condPlace π c t k) true ∧ pendingPlace t = some σ))

/-! ## `element_place` with its count -/

/-- **`element_place` with its count of cells**: the frame of the element, at most one cell. -/
theorem element_place_cells (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    {operator frame thunk j expr : Usize} {Φ : Frame} {op : Expr} {t : Ir.Thunk} {jl : Nat}
    {e : Expr} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : NatRep j jl) (he : ExprRep nodes expr.val e) :
    eval.reads.element_place heap operator frame thunk j expr ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧ (CellsSmall heap → CellsSmall r.2) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      PlaceRep nodes r.2 r.1 ⟨Φ.extend op t jl, e⟩ ⦄ := by
  obtain ⟨f, heap', e1, hG, hcs, hF, hn⟩ := frame_extend_new hwe hw hroom hΦ hop ht hj
  unfold eval.reads.element_place
  rw [e1, bind_ok]
  simp only [Std.uncurry_apply_pair, spec_ok]
  exact ⟨hG.1, hG.2.1, hcs, newObjs_one_le hn, hF, he⟩

/-! ## The loop of `conditions` in the ledger -/

/-- The invariant of the loop of `conditions` in the ledger after `k` elements (`k` the length of
the reps): `CondInvP` with the world ledger, the open run at `π0` having made
`u0 + k * (ec + 1)` cells, and `k` within the turns. -/
def CondInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 ec : Nat)
    (c : CondCtx) (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (tv : alloc.vec.Vec Usize) (rv : alloc.vec.Vec eval.query.table.Rep)
    (fv : alloc.vec.Vec Bool) (go : Bool) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ rv.val.length ≤ c.ts.length ∧
    CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + rv.val.length * (ec + 1))]) Wk hk ps ∧
    ReadSlots nodes c.W1.ctx w wid c.T
      (· ∈ condFinL (recOf nodes Wk hk ps) c.π c.c (c.ts.take rv.val.length)) c.ps1 ps ∧
    rv.val.length ≤ condCount w c.π c.c c.ts 0 ∧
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

/-- The post of `conditions` in the ledger (`CondPost` with the world ledger, the charge, and the
conditions looked at within the turns). -/
def CondPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 ec : Nat)
    (c : CondCtx)
    (q : core.result.Result eval.query.world.Conditions eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  CellsSmall q.2.2 ∧ ∃ ps' u', u' ≤ u0 + condCount w c.π c.c c.ts 0 * (ec + 1) ∧
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2 ps' ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u')]) q.2.1 q.2.2 ps' ∧
    ReadSlots nodes c.W1.ctx w wid c.T (· ∈ condFin (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts) c.ps1 ps' ∧
    (∀ cs, q.1 = .Ok cs →
      List.Forall₂ (fun (i : Usize) t => ThunkRep nodes q.2.2 i.val t) cs.ts.val
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length) ∧
      List.Forall₂ (RepRep nodes q.2.2) cs.reps.val
        (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)) ∧
      cs.forced.val = maskF (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts))
        ((c.ts.map (forcedB (recOf nodes q.2.1 q.2.2 ps'))).take
          (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length) ∧
      (∀ σ ∈ condFinL (recOf nodes q.2.1 q.2.2 ps') c.π c.c
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length),
        ∃ a, FinRec nodes q.2.1 q.2.2 ps' σ a) ∧
      (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length ≤
        condCount w c.π c.c c.ts 0) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ condFinL (recOf nodes q.2.1 q.2.2 ps') c.π c.c
        (c.ts.take (findPrefix (condReps (recOf nodes q.2.1 q.2.2 ps') c.π c.c c.ts)).length))

/-- The post of a turn of the loop of `conditions` in the ledger from `k` elements. -/
def CondTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 ec : Nat)
    (c : CondCtx) (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec Usize × alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool)
      ((core.result.Result eval.query.world.Conditions eval.outcome.Place) ×
        eval.query.world.World × eval.heap.Heap)) : Prop :=
  match r with
  | .done y => CondPostL nodes P A N U heapB w wid rs π0 u0 ec c y
  | .cont x' => (∃ ps, CondInvL nodes P A N U heapB w wid rs π0 u0 ec c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.1 x'.2.2.2.2.1 x'.2.2.2.2.2) ∧ c.ts.length - x'.2.2.2.1.val.length < c.ts.length - k

/-- The end of a turn in the ledger: the thunk `t` of the element `k`, the set `val` of its
condition place (whose record is `a`), and whether it may be forced (`f`) pushed. -/
theorem cond_push_L (h64 : Usize.max = 2 ^ 64 - 1) {π0 : Place} {u0 ec : Nat} {c : CondCtx}
    {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize}
    {rv : alloc.vec.Vec eval.query.table.Rep} {fv : alloc.vec.Vec Bool}
    (h : CondInvL nodes P A N U heapB w wid rs π0 u0 ec c ps Wk hk tv rv fv true)
    (hkl : rv.val.length < c.ts.length) (hkK : rv.val.length + 1 ≤ condCount w c.π c.c c.ts 0)
    (hsmall : c.ts.length ≤ 2 ^ 30)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (seen : ReadSlots nodes c.W1.ctx w wid c.T
      (· ∈ condFinL (recOf nodes W2 h2 ps2) c.π c.c (c.ts.take (rv.val.length+1))) c.ps1 ps2)
    (hS : ReadStep P A N nodes w wid c.T Wk hk ps W2 h2 ps2) (hcs : CellsSmall h2)
    (hl2 : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + (rv.val.length + 1) * (ec + 1))])
      W2 h2 ps2) {t : Usize}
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
          eval.query.world.World × eval.heap.Heap))) ⦃
        fun out => CondPush tv rv fv t val f W2 h2 out ∧
          CondTurnL nodes P A N U heapB w wid rs π0 u0 ec c rv.val.length out ⦄ := by
  obtain ⟨hSk, -, -, -, -, -, htv, hrv, hfv, hFin, hdl, hgo⟩ := h
  set k := rv.val.length with hkdef
  obtain ⟨-, hFin2, hcr, hfr, -⟩ := condInv_stable (c := c) hSk.toR hFin hS.toR
  have hS2 := hSk.trans hS
  have hnd2 := hS.1.rep.table.2.1
  have hR2 : recOf nodes W2 h2 ps2 (condPlace c.π c.c c.ts[k] k) = a := recOf_eq hnd2 hFa
  have hlt : rv.val.length < Usize.max := by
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
  refine ⟨⟨tv1,rv1,fv1,_,e1,e2,e3,rfl⟩,⟨ps2, ?_⟩, ?_⟩
  swap
  · dsimp only
    rw [hk1]; omega
  dsimp only
  refine ⟨hS2, by rw [hk1]; omega, hcs, by rw [hk1]; exact hl2, by rw [hk1]; exact seen, by rw [hk1]; exact hkK,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- The loop stops in the ledger: the conditions are the prefix. -/
theorem cond_done_L {π0 : Place} {u0 ec : Nat} {c : CondCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize}
    {rv : alloc.vec.Vec eval.query.table.Rep} {fv : alloc.vec.Vec Bool} {go : Bool}
    (h : CondInvL nodes P A N U heapB w wid rs π0 u0 ec c ps Wk hk tv rv fv go)
    (hstop : rv.val.length = c.ts.length ∨ go = false) :
    CondPostL nodes P A N U heapB w wid rs π0 u0 ec c
      (.Ok { ts := tv, reps := rv, forced := fv }, Wk, hk) := by
  obtain ⟨hSk, hkl, hcsk, hlk, seen, hkK, htv, hrv, hfv, hFin, hdl, hgo⟩ := h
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
  refine ⟨hcsk, ps, _, Nat.add_le_add_left (Nat.mul_le_mul_right _ hkK) u0, hSk, hlk, by
    change ReadSlots _ _ _ _ _ (· ∈ condFin R c.π c.c c.ts) _ _
    unfold condFin
    rw [hm]
    exact seen,
    fun cs hcs => ?_, fun e he => nomatch he⟩
  have hcs' : cs = { ts := tv, reps := rv, forced := fv } := by simpa using hcs.symm
  subst hcs'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show List.Forall₂ _ tv.val _
    rw [hm]; exact htv
  · show List.Forall₂ _ rv.val _
    rw [hpre, ← condReps_take]; exact hrv
  · show fv.val = _
    rw [hm, hpre, ← condReps_take, ← List.map_take, hfv]
  · rw [hm]; exact hFin
  · rw [hm]; exact hkK

/-- An error at the element `k` in the ledger: its condition place or its place, not finished. -/
theorem cond_err_L {π0 : Place} {u0 ec : Nat} {c : CondCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {tv : alloc.vec.Vec Usize}
    {rv : alloc.vec.Vec eval.query.table.Rep} {fv : alloc.vec.Vec Bool}
    (h : CondInvL nodes P A N U heapB w wid rs π0 u0 ec c ps Wk hk tv rv fv true)
    (hkl : rv.val.length < c.ts.length) (hkK : rv.val.length + 1 ≤ condCount w c.π c.c c.ts 0)
    {W2 : eval.query.world.World} {h2 : eval.heap.Heap} {ps2 : List Place}
    (seen : ReadSlots nodes c.W1.ctx w wid c.T
      (· ∈ condFinL (recOf nodes W2 h2 ps2) c.π c.c (c.ts.take (rv.val.length+1))) c.ps1 ps2)
    (hS : ReadStep P A N nodes w wid c.T Wk hk ps W2 h2 ps2) (hcs : CellsSmall h2)
    (hl2 : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + (rv.val.length + 1) * (ec + 1))])
      W2 h2 ps2)
    {e : eval.outcome.Place} {σ : Place}
    (hp : PlaceRep nodes h2 e σ) (hu : Unfin W2 ps2 σ)
    (hσ : σ = condPlace c.π c.c c.ts[rv.val.length] rv.val.length ∨
      ((recOf nodes W2 h2 ps2 (condPlace c.π c.c c.ts[rv.val.length] rv.val.length)).rep.mayBool
        true = true ∧ pendingPlace c.ts[rv.val.length] = some σ)) :
    CondPostL nodes P A N U heapB w wid rs π0 u0 ec c (.Err e, W2, h2) := by
  obtain ⟨hSk, -, -, -, -, -, -, -, -, hFin, -, hgo⟩ := h
  set k := rv.val.length with hkdef
  obtain ⟨-, -, hcr, -, -⟩ := condInv_stable (c := c) hSk.toR hFin hS.toR
  have hS2 := hSk.trans hS
  have hall : ((condReps (recOf nodes W2 h2 ps2) c.π c.c c.ts).take k).all (ARep.mayBool false) := by
    rw [← condReps_take, hcr, ← hgo]
  have longer := findPrefix_length_gt _ k hall (by rw [condReps_length]; exact hkl)

  refine ⟨hcs,ps2,_,Nat.add_le_add_left (Nat.mul_le_mul_right _ hkK) u0,hS2,hl2,
    seen.map (fun _ mem => condFinL_take_mono longer mem),fun cs hc => by simp at hc,fun e' he => ?_⟩
  have he' : e = e' := by simpa using he
  subst e'
  exact ⟨σ,hp,hu,mem_condFinL_take.mpr ⟨k,hkl,longer,hσ⟩⟩

/-- A turn of the loop of `conditions` in the ledger. -/
theorem cond_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : CondCtx} {pi : eval.outcome.Place} {list cond n : Usize}
    {v : Value} (hv : ValueRep nodes c.heap1 list.val v) (hts : v.asList? = some c.ts)
    (hpi : PlaceRep nodes c.heap1 pi c.π) (hcond : ExprRep nodes cond.val c.c)
    (hsmall : c.ts.length ≤ 2 ^ 30) (hn : n.val = c.ts.length)
    (hU : ∀ σ, CondTouch w c.π c.c c.ts σ → σ ∈ U.places)
    (hD : u0 + condCount w c.π c.c c.ts 0 * (elemCost v + 1) ≤ U.dr π0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {tv : alloc.vec.Vec Usize} {rv : alloc.vec.Vec eval.query.table.Rep}
    {fv : alloc.vec.Vec Bool} {go : Bool}
    (h : CondInvL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c ps Wk hk tv rv fv go) :
    eval.query.world.World.conditions_loop.body pi list cond n Wk hk tv rv fv go ⦃
      fun out => ElemBudget P A N (fun C => CondBuffers C pi list cond (Wk,hk,tv,rv,fv,go) out) ∧
        CondTurnL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c rv.val.length out ⦄ := by
  have space : CondRoom tv rv fv := by
    obtain ⟨-,le,-,-,-,-,htv,-,hfv,-⟩ := h
    have tvlen := htv.length_eq
    have fvlen := congrArg List.length hfv
    simp only [List.length_take,maskF_length,condReps_length] at tvlen fvlen
    refine ⟨Machine.graphRoom ?_ (by decide), Machine.graphRoomWide ?_ (by decide),
      Machine.graphRoom ?_ (by decide)⟩ <;> unfold VecFits isizeMax <;> omega
  have hSk := h.1
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  have hwk := hSk.1.wf
  have hrk := hSk.1.rep
  have hLk := wl_load hlk hwk hf
  unfold wlR at hLk
  unfold eval.query.world.World.conditions_loop.body
  cases go with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨fun _ _ _ => ⟨space,.inl rfl⟩,cond_done_L h (Or.inr rfl)⟩
  | true =>
  simp only [↓reduceIte]
  split_ifs with hlt
  swap
  · simp only [spec_ok]
    have : rv.val.length = c.ts.length := by
      have : ¬ rv.val.length < n.val := hlt
      have := h.2.1
      rw [hn] at *; omega
    exact ⟨fun _ _ _ => ⟨space,.inl rfl⟩,cond_done_L h (Or.inl this)⟩
  have hkl : rv.val.length < c.ts.length := by
    have : rv.val.length < n.val := hlt
    rw [hn] at this; exact this
  set k := rv.val.length with hkdef
  -- the turns go past the element `k`
  have hkK : k + 1 ≤ condCount w c.π c.c c.ts 0 := by
    have hgo := h.2.2.2.2.2.2.2.2.2.2.2
    have hFin := h.2.2.2.2.2.2.2.2.2.1
    refine condCount_ge c.ts 0 k (prefix_mayB (R := recOf nodes Wk hk ps) hgo.symm ?_) hkl
    intro i hi hik
    obtain ⟨a, ha⟩ := hFin _ (mem_condFinL_take.mpr ⟨i, hi, hik, Or.inl rfl⟩)
    rw [recOf_eq hrk.table.2.1 ha]
    exact finRec_exact hrk ha
  have advance {V heap out} (st : ReadStep P A N nodes w wid c.T Wk hk ps V heap out)
      (added : ReadSlots nodes Wk.ctx w wid c.T
        (· ∈ condFinL (recOf nodes V heap out) c.π c.c (c.ts.take (k+1))) ps out) :=
    (h.2.2.2.2.1.map (fun σ mem => (mem_condFinL_succ hkl).mpr (.inl
      ((condFinL_congr (fin_stable hSk.rep st.toR h.2.2.2.2.2.2.2.2.2.1).2).symm ▸ mem)))).trans
        (hSk.ctx ▸ added)
  have hec := elemCost_le v
  have hxk : ValueRep nodes hk list.val v := heapExtends_value hSk.1.ext hv
  have hck2 : hk.cells.val.length + 2 < Usize.max := by omega
  have hkU : (alloc.vec.Vec.len rv).val = k := by simp [hkdef]
  step with with_call (spec_and (Lists.element_spec hk list (alloc.vec.Vec.len rv) v c.ts hwk hck2 hxk hts
    (by rw [hkU]; exact hkl))
    (element_cells hwk hck2 hxk hts (by rw [hkU]; exact hkl))) as ⟨t, ha,elementCall, hga, hta, hca⟩
  have hta' : ThunkRep nodes ha t.val c.ts[k] := by simpa [hkdef] using hta
  obtain ⟨i1, e1, hi1⟩ := Cursor.usize_succ (k := alloc.vec.Vec.len rv) (by
    rw [hkU]; omega)
  rw [e1, bind_ok]
  rw [hkU] at hi1
  have hnat : NatRep i1 (k + 1) := ⟨hi1, by unfold nameLimit; omega⟩
  have hca2 : ha.cells.val.length + 2 ≤ Usize.max := by omega
  step with with_call (element_place_cells hwe hga.2.1 hca2
    (heapExtends_frame (heapExtends_trans hSk.1.ext hga.1) hpi.1) hpi.2 hta' hnat hcond)
    as ⟨cp, hb,placeCall, hextb, hwb, hcsb, hcb, hcp⟩
  obtain ⟨hSab, hlab⟩ := wl_grow hlk (heapExtends_trans hga.1 hextb) hwb
    (c := elemCost v + 1) (by omega)
    (by have := Nat.mul_le_mul_right (elemCost v + 1) hkK; rw [Nat.succ_mul] at this; omega)
  rw [Nat.add_assoc, ← Nat.succ_mul] at hlab
  have hcsb' : CellsSmall hb := hcsb (hga.2.2.2 hcsk)
  have writes (plan : P.queryRoom A N ≤ roomCap) :=
    (Machine.GlobalBytes.elementAt (p := pi) elementCall e1 placeCall).paid hwk h64
      (ledgerBytes hf hlab hwb hcsb' plan)
  have hcpU : condPlace c.π c.c c.ts[k] k ∈ U.places :=
    hU _ ⟨k, c.ts[k], List.getElem?_eq_getElem hkl, by omega, Or.inl rfl⟩
  step with with_call (rep_source_L E h64 hf hwe hwb hcsb' hlab hcp hcpU hroom)
    as ⟨r, W3, h3,condCall,source, hcs3, ps3, slots3, hS3, hm3, hl3, hok3, herr3, _⟩
  have hS03 := hSab.trans hS3
  have condRead := slots3.readSlots (S := fun q => q = condPlace c.π c.c c.ts[k] k) rfl
    hS3.ctx hS3.wf hl3.rep hl3.choose_spec.fams
  have seen3 := advance hS03 (condRead.map fun _ eq => (mem_condFinL_succ hkl).mpr (.inr (.inl eq)))
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr3 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact ⟨fun plan _ _ => ⟨space,.inr ⟨_,_,_,_,_,_,_,_,elementCall,e1,placeCall,writes plan,condCall,rfl⟩⟩,
      cond_err_L h hkl hkK seen3 hS03 hcs3 hl3 (heapExtends_place hS3.1.ext hcp) hu (Or.inl rfl)⟩
  | Ok val =>
    obtain ⟨a, hra, hFa⟩ := hok3 val rfl
    obtain ⟨rc,recallCall,same,child⟩ := source val rfl
    have hex : ARec.Rep w (condPlace c.π c.c c.ts[k] k) a := finRec_exact hS3.1.rep hFa
    rw [branch_ok', bind_ok]
    dsimp only
    step with QueryDecide.may_bool_spec hra false as ⟨go1, hgo1⟩
    subst hgo1
    have ht3 : ThunkRep nodes h3 t.val c.ts[k] :=
      heapExtends_thunk (heapExtends_trans hextb hS3.1.ext) hta'
    step with with_call (pending_place_spec ht3) as ⟨o1,pending, ho1r, ho1p⟩
    cases hτ : c.ts[k] with
    | ready vv =>
      rw [ho1r vv hτ] at pending ⊢
      dsimp only
      refine spec_mono (cond_push_L h64 h hkl hkK hsmall seen3 hS03 hcs3 hl3 ht3 hra hFa
        (fun _ σ hσ => by rw [hτ] at hσ; cases hσ) ?_) (fun out ⟨pushed,post⟩ =>
          ⟨fun plan B fund => ⟨space,.inr ⟨_,_,_,_,_,_,_,_,elementCall,e1,placeCall,writes plan,condCall,
          ⟨condCall,rc,recallCall,same,fund.copy (child plan)⟩,.inl ⟨pending,pushed⟩⟩⟩,post⟩)
      rw [hτ]; simp [forcedB]
    | pending ex Ψ =>
      obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτ
      dsimp only
      step with with_call (QueryDecide.may_bool_spec hra true) as ⟨bt,may, hbt⟩
      subst hbt
      by_cases hmt : a.rep.mayBool true = true
      swap
      · have hmf : a.rep.mayBool true = false := by simpa using hmt
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        refine spec_mono (cond_push_L h64 h hkl hkK hsmall seen3 hS03 hcs3 hl3 ht3 hra hFa
          (fun hb => absurd hb hmt) ?_) (fun out ⟨pushed,post⟩ =>
          ⟨fun plan B fund => ⟨space,.inr ⟨_,_,_,_,_,_,_,_,elementCall,e1,placeCall,writes plan,condCall,
          ⟨condCall,rc,recallCall,same,fund.copy (child plan)⟩,.inr ⟨pp,pending,.inl ⟨may.trans (congrArg ok hmf),pushed⟩⟩⟩⟩,post⟩)
        simp [hmf]
      simp only [hmt, ↓reduceIte]
      have hppU : (⟨Ψ, ex⟩ : Place) ∈ U.places :=
        hU _ ⟨k, c.ts[k], List.getElem?_eq_getElem hkl, by omega,
          Or.inr ⟨(mayB_iff hex true).mp hmt, by rw [hτ]; rfl⟩⟩
      step with with_call (rep_source_L E h64 hf hwe hS3.1.wf hcs3 hl3 hpp hppU hroom)
        as ⟨r1, W4, h4,forcedCall,second, hcs4, ps4, slots4, hS4, hm4, hl4, hok4, herr4, _⟩
      have hS04 := hS03.trans hS4
      have hFa4 : FinRec nodes W4 h4 ps4 (condPlace c.π c.c c.ts[k] k) a :=
        (recOf_stable hS4.keepsR hS4.1.ext hS4.1.pre hS3.1.rep.table.2.1
          hS4.1.rep.table.2.1 hFa).1
      have hRa4 : recOf nodes W4 h4 ps4 (condPlace c.π c.c c.ts[k] k) = a :=
        recOf_eq hS4.1.rep.table.2.1 hFa4
      let S q := q ∈ condFinL (recOf nodes W4 h4 ps4) c.π c.c (c.ts.take (k+1))
      have elem : S ⟨Ψ,ex⟩ := (mem_condFinL_succ hkl).mpr (.inr (.inr
        ⟨by rw [hRa4]; exact hmt, by rw [hτ]; rfl⟩))
      have seen4 := advance hS04 ((condRead.map (R := S) fun _ eq =>
        (mem_condFinL_succ hkl).mpr (.inr (.inl eq))).trans (hS03.ctx ▸
        slots4.readSlots elem hS4.ctx hS4.wf hl4.rep hl4.choose_spec.fams))
      cases r1 with
      | Err e =>
        obtain ⟨rfl, hu⟩ := herr4 _ rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        exact ⟨fun plan B fund => ⟨space,.inr ⟨_,_,_,_,_,_,_,_,elementCall,e1,placeCall,writes plan,condCall,
          ⟨condCall,rc,recallCall,same,fund.copy (child plan)⟩,.inr ⟨e,pending,
            .inr ⟨_,_,_,may.trans (congrArg ok hmt),forcedCall,rfl⟩⟩⟩⟩,
          cond_err_L h hkl hkK seen4 hS04 hcs4 hl4
          (heapExtends_place hS4.1.ext hpp) hu (Or.inr ⟨by rw [hRa4]; exact hmt, by rw [hτ]; rfl⟩)⟩
      | Ok val1 =>
        obtain ⟨a1, hra1, hFa1⟩ := hok4 val1 rfl
        obtain ⟨rc2,recall2,same2,child2⟩ := second val1 rfl
        rw [branch_ok', bind_ok]
        dsimp only
        step with with_call (QuerySearch.rep_isEmptyB_spec hra1) as ⟨b,empty, hb⟩
        have hR4 : recOf nodes W4 h4 ps4 ⟨Ψ, ex⟩ = a1 := recOf_eq hS4.1.rep.table.2.1 hFa1
        refine spec_mono (cond_push_L h64 h hkl hkK hsmall seen4 hS04 hcs4 hl4
          (heapExtends_thunk hS4.1.ext ht3) (repRep_mono hS4.1.ext hra) hFa4
          (fun _ σ hσ => by
            rw [hτ] at hσ
            cases hσ
            exact ⟨a1, hFa1⟩) ?_) (fun out ⟨pushed,post⟩ =>
          ⟨fun plan B fund => ⟨space,.inr ⟨_,_,_,_,_,_,_,_,elementCall,e1,placeCall,writes plan,condCall,
          ⟨condCall,rc,recallCall,same,fund.copy (child plan)⟩,.inr ⟨pp,pending,
            .inr ⟨_,_,_,may.trans (congrArg ok hmt),forcedCall,
              ⟨forcedCall,rc2,recall2,same2,fund.copy (child2 plan)⟩,b,empty,pushed⟩⟩⟩⟩,post⟩)
        rw [hτ]
        simp [forcedB, hR4, hb, hmt]

/-- **The loop of `conditions` in the ledger.** -/
theorem cond_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : CondCtx} {pi : eval.outcome.Place} {list cond n : Usize}
    {v : Value} (hv : ValueRep nodes c.heap1 list.val v) (hts : v.asList? = some c.ts)
    (hpi : PlaceRep nodes c.heap1 pi c.π) (hcond : ExprRep nodes cond.val c.c)
    (hsmall : c.ts.length ≤ 2 ^ 30) (hn : n.val = c.ts.length)
    (hU : ∀ σ, CondTouch w c.π c.c c.ts σ → σ ∈ U.places)
    (hD : u0 + condCount w c.π c.c c.ts 0 * (elemCost v + 1) ≤ U.dr π0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize ×
      alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool)
    (hx : ∃ ps, CondInvL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c ps x.1 x.2.1 x.2.2.1
      x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :
    loop (fun (s1, h1, t1, r1, f1, g1) =>
      eval.query.world.World.conditions_loop.body pi list cond n s1 h1 t1 r1 f1 g1) x ⦃
      fun q => ElemBudget P A N (fun C => Machine.History (condBody pi list cond n)
        (CondBuffers C pi list cond) x q) ∧
        CondPostL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c q ⦄ := by
  apply fundedLoop
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize ×
      alloc.vec.Vec eval.query.table.Rep × alloc.vec.Vec Bool × Bool) =>
      c.ts.length - q.2.2.2.1.val.length)
    (inv := fun q => ∃ ps, CondInvL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c ps q.1 q.2.1
      q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
  · rintro ⟨Wk, hk, tv, rv, fv, go⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (cond_body_L E h64 hf hwe hv hts hpi hcond hsmall hn hU hD hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-- **`conditions` in the ledger** over one list `v` (with the elements `c.ts`) of `find l c` at
`π`: `conditions_spec` without a bound on the load, the open run at `π0` grown by at most
`condCount w π c ts 0 * (elemCost v + 1)`, and the conditions looked at within the turns. -/
theorem conditions_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {π0 : Place} {u0 : Nat} {c : CondCtx} {pi : eval.outcome.Place} {list cond : Usize}
    {v : Value} (hv : ValueRep nodes c.heap1 list.val v) (hts : v.asList? = some c.ts)
    (hpi : PlaceRep nodes c.heap1 pi c.π) (hcond : ExprRep nodes cond.val c.c)
    (hsmall : c.ts.length ≤ 2 ^ 30) (hw : WfHeap nodes c.heap1) (hcs : CellsSmall c.heap1)
    (hl : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0)]) c.W1 c.heap1 c.ps1)
    (hU : ∀ σ, CondTouch w c.π c.c c.ts σ → σ ∈ U.places)
    (hD : u0 + condCount w c.π c.c c.ts 0 * (elemCost v + 1) ≤ U.dr π0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.conditions c.W1 c.heap1 pi list cond ⦃
      fun q => ElemBudget P A N (fun C => CondHistory C c.W1 c.heap1 pi list cond q) ∧
        CondPostL nodes P A N U heapB w wid rs π0 u0 (elemCost v) c q ⦄ := by
  unfold eval.query.world.World.conditions
  step with with_call (Lists.list_len_spec c.heap1 list v hv) as ⟨o,len,ho⟩
  rw [hts] at ho
  cases o with
  | none => exact ho.elim
  | some n =>
    simp only [core.option.Option.expect, Result.ofOption, bind_ok]
    unfold eval.query.world.World.conditions_loop
    refine spec_mono (cond_loop_L E h64 hf hwe hv hts hpi hcond hsmall ho hU hD hroom _
      ⟨c.ps1, ReadStep.refl hw hl.rep, by simp, hcs, by simpa using hl, (fun _ mem => .inl mem), by simp, by simp,
        by simp [condReps], by simp [condReps, maskF], by simp [condFinL, condFinP],
        by simp [condReps], by simp [condReps]⟩) ?_
    rintro q ⟨trace,post⟩
    exact ⟨fun plan B fund => ⟨n,len,ho.le.trans hsmall,trace plan B fund⟩,post⟩

end Lemma.Link.QueryWorld
