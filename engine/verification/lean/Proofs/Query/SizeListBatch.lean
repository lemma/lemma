module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SizeListRows

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {C : Caps} {cells : List eval.heap.Cell}

abbrev rowCall := lists.over_list Lemma_irEvalSteps_listsFindBuffer
  Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
  directReps (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate)

def directOver (h : eval.heap.Heap) (a : lists.At) (v : Usize)
    (g : Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × Gathered ×
      alloc.vec.Vec eval.outcome.Place) := do
  let (r,h1,g1,m1,_) ← rowCall h a v g more ()
  Result.ok (r,h1,g1,m1)

def directBatch (h : eval.heap.Heap) (a : lists.At) (vs : Slice Usize)
    (g : Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × Gathered ×
      alloc.vec.Vec eval.outcome.Place) := do
  let (r,h1,g1,m1,_) ← lists.over_lists Lemma_irEvalSteps_listsFindBuffer
    Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
    directReps (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate)
    h a vs g more ()
  Result.ok (r,h1,g1,m1)

open Aeneas.Std.Result in
theorem over_direct (h : eval.heap.Heap) (a : lists.At) (v : Usize)
    (g : Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    lists.over_list Lemma_irEvalSteps_listsFindBuffer
      Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
      directReps (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate)
      h a v g more () = (do
        let (r,h1,g1,m1) ← directOver h a v g more
        ok (r,h1,g1,m1,())) := by
  unfold directOver rowCall
  generalize lists.over_list _ _ _ _ _ _ h a v g more () = x
  cases x with
  | ret a => rcases a with ⟨r,h1,g1,m1,⟨⟩⟩; simp only [uncurry,bind_ok]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

set_option maxHeartbeats 4000000 in
theorem eval_query_astep_lists_over_list {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {v : Usize} {more : alloc.vec.Vec eval.outcome.Place} {N : Nat}
    (hl : RepsIn C cells a.look.reps) (hs : EverySearch a h v more N)
    (g : eval.query.astep.Gathered) :
    Post (Lemma.Size.directOver h a v g more)
      (OverList h g more (listLen h.cells.val v.val) N) := by
  have fs := fun e (he : ElementSearch a h v e more N) => eval_query_astep_lists_elementwise he g
  replace hs : ∀ n, a.ctx.program.exprs.nodes.val[a.place.expr.val]? = some n → ∀ e,
    EveryNode n e → Post (Lemma.Size.directEw h a v e g more) _ :=
    fun n hn e he => fs e (hs n e hn he)
  clear fs
  unfold OverList at *
  unfold directOver rowCall eval.query.astep.lists.over_list
  rw [Std.bind_assoc]
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  replace hs := hs n hn
  cases n
  all_goals simp only [Std.bind_assoc,uncurry,bind_ok]
  all_goals try rw [direct_quantifier]
  all_goals first
    | exact hs _ rfl
    | (clear hs
       lists_walk
       size_end)

/-- The bound of an operator over the lists of a set, of `n` elements each at most. -/
def overLen (n N : Nat) : Nat := n * 4 + 3 * N + 5

theorem OverList.len {h : eval.heap.Heap} {g : eval.query.astep.Gathered}
    {more : alloc.vec.Vec eval.outcome.Place} {m n N : Nat} {r} (hr : OverList h g more m N r)
    (hm : m ≤ n) : Grew h (overLen n N) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + overLen n N)) ∧
      r.2.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      r.2.2.2.val.length ≤ more.val.length + n := by
  have : N ≤ 3 * N := by omega
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold overLen
  exact ⟨h1.mono (by omega), h2.mono fun h => h.mono (by omega), by omega, by omega⟩

theorem eval_query_astep_lists_over_lists {a : eval.query.astep.lists.At} {h : eval.heap.Heap}
    {vs : Slice Usize} {more : alloc.vec.Vec eval.outcome.Place} {n N : Nat}
    (hl : RepsIn C cells a.look.reps) (h1 : vs.val.length ≤ 1) (hv : ListsIn n h.cells.val vs.val)
    (hs : ∀ v ∈ vs.val, EverySearch a h v more N) (g : eval.query.astep.Gathered) :
    Post (Lemma.Size.directBatch h a vs g more) fun r =>
      Grew h (overLen n N) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + g.reads.val.length + overLen n N)) ∧
      r.2.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      r.2.2.2.val.length ≤ more.val.length + n := by
  have fs : ∀ v ∈ vs.val, _ := fun v hm => post_mono (eval_query_astep_lists_over_list hl (hs v hm) g)
    fun r hr => hr.len (hv v hm).2
  unfold directBatch eval.query.astep.lists.over_lists eval.query.astep.lists.over_lists_loop
  refine post_bind (P := fun r => Grew h (overLen n N) r.2.1 ∧
    OnStop r.1 (Full (h.cells.val.length + g.reads.val.length + overLen n N)) ∧
    r.2.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
    r.2.2.2.1.val.length ≤ more.val.length + n) ?_ ?_
  swap
  · rintro ⟨r,h1,g1,m1,⟨⟩⟩ post
    exact post_ok.mpr post
  refine post_loop (fun x => (x.2.2.2.2.val = 0 ∧ x.1 = h ∧ x.2.1 = g ∧ x.2.2.1 = more) ∨
    (1 ≤ x.2.2.2.2.val ∧ Grew h (overLen n N) x.1 ∧
      x.2.1.reads.val.length ≤ g.reads.val.length + overLen n N ∧
      x.2.2.1.val.length ≤ more.val.length + n)) (.inl ⟨rfl, rfl, rfl, rfl⟩) ?_
  rintro ⟨h2, g2, m2, ⟨⟩, i⟩ (⟨a1, rfl, rfl, rfl⟩ | ⟨a1, a2, a3, a4⟩)
  · simp only [eval.query.astep.lists.over_lists_loop.body,over_direct]
    lists_walk
    all_goals first
      | exact List.mem_of_getElem? (by assumption)
      | (refine .inr ?_; size_done)
      | size_done
  · simp only [eval.query.astep.lists.over_lists_loop.body,over_direct]
    rw [ite_eq_right (by scalar_tac)]
    lists_walk
    size_done

/-! ## The operators with one search -/

/-- What a rule adds: at most `K` cells and `M` places that are needed. -/
abbrev RuleSize (h : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (K M : Nat)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Grew h K r.2.1 ∧ OnStop r.1 (Full (h.cells.val.length + K)) ∧ r.2.2.val.length ≤ more.val.length + M

/-- A search that adds at most `N`, with nothing fixed. -/
def PlainSearch (l : eval.query.astep.Look) (p : eval.outcome.Place) (m : eval.query.astep.Mode)
    (h : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (N : Nat) : Prop :=
  ∀ s, s.val = [] →
    Post (Lemma.Link.QueryLists.directSearch h l p m s more) (SearchSize h 0 more.val.length N)

/-- The operators over each list of the set `r` of their list, once it is not `Top`. -/
theorem body_rest {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps) {r : eval.query.table.Rep} (hr : RepCap C h.cells.val r)
    (hs : ∀ vs, eval.query.table.Rep.lists r = .ok vs →
      ∀ v ∈ vs.val, EverySearch ⟨c, l, p, { p with expr := x }⟩ h v more N)
    (g : eval.query.astep.Gathered) (hg : g.reads.val = []) :
    Post (do
      let b1 ← eval.query.decide.may_violation r
      let g1 ←
        if b1
        then
          do
          let r1 ← Lemma.Link.QueryLists.directFinal
          let g2 ← Lemma.Link.QueryLists.directJoinRep g r1
          Lemma.Link.QueryLists.directRead g2 { p with expr := x }
        else Result.ok g
      let s ← eval.query.table.Rep.lists r
      let (r1, heap1, g2, more1) ←
        Lemma.Size.directBatch h
          { ctx := c, look := l, place := p, rho := { p with expr := x } } s g1 more
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← eval.query.astep.Gathered.into_result g2
        Result.ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        Result.ok (r2, heap1, more1)) (RuleSize h more (overLen C.len N + 1) (C.len + N)) := by
  unfold RuleSize
  refine post_bind (post_true _) fun b _ => ?_
  refine post_bind (P := fun g1 => g1.reads.val.length ≤ 1) ?_ fun g1 hg1 => ?_
  · lists_walk
    all_goals simp_all
  refine post_bind (post_and (post_eq _) (eval_query_table_Rep_lists r hr)) fun vs hv => ?_
  refine post_bind (eval_query_astep_lists_over_lists (n := C.len) hl (by omega)
    (by exact hv.2.2) (by exact hs vs hv.1) g1) ?_
  rintro ⟨r1, h1, g2, m⟩ ⟨a1, a2, a3, a4⟩
  generalize overLen C.len N = K at *
  dsimp only at a1 a2 a3 a4
  lists_walk
  all_goals size_done

theorem SearchSize.rule {l : eval.query.astep.Look} {p : eval.outcome.Place}
    {m : eval.query.astep.Mode} {h : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {N K M : Nat} (hm : PlainSearch l p m h more N) (hK : 3 * N ≤ K) (hM : N ≤ M) :
    Post (do
      let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
      let (r1, heap1, more1) ← Lemma.Link.QueryLists.directSearch h l p m s more
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue g =>
        let a ← eval.query.astep.Gathered.into_result g
        Result.ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        Result.ok (r2, heap1, more1)) (RuleSize h more K M) := by
  unfold PlainSearch SearchSize at hm
  unfold RuleSize
  lists_walk
  all_goals try rfl
  all_goals size_done

open Aeneas.Std.Result in
theorem batch_direct (h : eval.heap.Heap) (a : lists.At) (vs : Slice Usize)
    (g : Gathered) (more : alloc.vec.Vec eval.outcome.Place) :
    lists.over_lists Lemma_irEvalSteps_listsFindBuffer
      Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
      directReps (Lemma_irPlanTypingSlot Bool) (Lemma_irPlanTypingSlot Candidate)
      h a vs g more () = (do
        let (r,h1,g1,m1) ← directBatch h a vs g more
        ok (r,h1,g1,m1,())) := by
  unfold directBatch
  generalize lists.over_lists _ _ _ _ _ _ h a vs g more () = x
  cases x with
  | ret a => rcases a with ⟨r,h1,g1,m1,⟨⟩⟩; simp only [uncurry,bind_ok]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

end Lemma.Size
