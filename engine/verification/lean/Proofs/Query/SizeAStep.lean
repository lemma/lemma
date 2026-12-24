module
public import Proofs.Query.DispatchEquation
public import Proofs.Query.DirectOperators
public import Proofs.Query.DirectAndOr

public import Proofs.Query.SizeFold
public import Proofs.Query.FoldOperands

/-! The size of the abstract step (`abstract_step` of `astep.rs`), from the sizes of its searches. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {cells : List eval.heap.Cell}

theorem eval_reads_places_of (f : Usize) (es : Slice Usize) :
    Post (eval.reads.places_of f es) fun r => r.val.length = es.val.length := by
  unfold eval.reads.places_of eval.reads.fill_places eval.reads.fill_places_loop
  refine post_loop (fun x => x.2.val ≤ es.val.length ∧ x.1.val.length = x.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, k⟩ ⟨a1, a2⟩
  simp only [eval.reads.fill_places_loop.body]
  size_auto

/-! ## The folds -/

/-- The search of a fold, when it runs. -/
def FoldSearch (l : eval.query.astep.Look) (p : eval.outcome.Place) (h : eval.heap.Heap)
    (f : eval.query.astep.Fold) (N : Nat) : Prop :=
  ∀ b more, eval.query.astep.try_strict_fold_loop l.reps f.operands false false false true none 0#usize =
    .ok (false, false, b, true, none) → more.val.length = 0 → PlainSearch l p .Values h more N

theorem eval_query_astep_strict_fold {c : eval.context.Ctx} {rs : eval.query.astep.ReadReps}
    {p : eval.outcome.Place} {h : eval.heap.Heap} {f : eval.query.astep.Fold} {N : Nat}
    (hs : f.violate = false → FoldSearch ⟨c, rs⟩ p h f N) :
    Post (Lemma.Link.QueryLists.directFold c h rs p f) fun r =>
      Grew h (3 * N) r.2 ∧
        OnStop r.1 (Full (h.cells.val.length + (3 * N))) := by
  have finish : ∀ (g : eval.query.astep.Gathered) ps h1, Grew h (3 * N) h1 →
      Post (do
        let (r,_) ← eval.query.astep.finish_fold Lemma.Link.QueryTable.directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g ps ()
        Result.ok (r,h1)) fun r =>
        Grew h (3 * N) r.2 ∧ OnStop r.1 (Full (h.cells.val.length + (3 * N))) := by
    intro g ps h1 grew
    refine post_bind (direct_finish_writes g ps) ?_
    rintro ⟨r,⟨⟩⟩ ⟨a,hr⟩
    change r = _ at hr
    subst r
    exact post_ok.mpr ⟨grew,trivial⟩
  unfold Lemma.Link.QueryLists.directFold eval.query.astep.try_strict_fold
  simp only [Std.bind_assoc]
  refine post_bind_eq fun r h0 => ?_
  obtain ⟨b1, b2, b3, b4, o⟩ := r
  cases o with
  | some q =>
    simp only [uncurry,bind_ok]
    exact post_ok.mpr ⟨(Grew.refl _).mono (Nat.zero_le _), stopOf_need.mpr trivial⟩
  | none =>
    simp only [Aeneas.Std.uncurry,Std.bind_assoc]
    refine post_bind (post_true _) fun t _ => ?_
    refine post_bind (post_true _) fun v _ => ?_
    refine written (direct_initial_writes t v) fun g => ?_
    simp only [eval.query.astep.lists.allocated,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    have refl := (Grew.refl h).mono (Nat.zero_le (3 * N))
    split
    · simp only [Std.bind_assoc,uncurry,bind_ok]
      exact finish _ _ _ refl
    split
    · simp only [Std.bind_assoc,uncurry,bind_ok]
      exact finish _ _ _ refl
    split
    · split
      · simp only [Std.bind_assoc,uncurry,bind_ok]
        exact finish _ _ _ refl
      · simp_all only [Bool.not_eq_true,Std.bind_assoc]
        refine post_ok_bind (post_bind_eq ?_)
        rintro ⟨r,h1,m,⟨⟩⟩ run
        have size := hs trivial _ (alloc.vec.Vec.new _) h0 rfl
          (Array.to_slice (Std.Array.empty eval.outcome.Entry)) rfl
        obtain ⟨a1,a2,-,-⟩ := post_iff.mp size (r,h1,m) (by
          simp only [Lemma.Link.QueryLists.directSearch,run,bind_ok,uncurry])
        dsimp only at a1 a2 ⊢
        cases r with
        | Err e1 =>
          cases e1 with
          | Stop s =>
            simp only [bind_ok,uncurry]
            exact post_ok.mpr ⟨a1.mono (by omega), StopOf.mono a2 fun h => h.mono (by omega)⟩
          | Need q =>
            simp only [uncurry,Std.bind_assoc]
            exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
              post_bind (post_true _) fun _ _ => post_fail_bind
        | Ok val =>
          simp only [uncurry,Std.bind_assoc]
          refine written (direct_join_writes _ _) fun _ => ?_
          simp only [uncurry,bind_ok,
            Std.bind_assoc]
          exact post_bind (post_true _) fun _ _ => finish _ _ _ (a1.mono (by omega))
    · simp only [Std.bind_assoc,uncurry,bind_ok]
      exact finish _ _ _ refl

/-! ## The members of a projection -/

open Lemma.Link.QueryTable eval.query.astep plan.occurrences.Direct.Insts

theorem eval_query_astep_need_all (rs : ReadReps)
    (ps : Slice eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.try_need_all
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rs ps more ()) fun r =>
      OnStop r.1 False ∧ r.2.1.val.length ≤ more.val.length + ps.val.length := by
    unfold eval.query.astep.try_need_all eval.query.astep.try_need_all_loop
    refine post_loop (fun x => x.2.2.2.val ≤ ps.val.length ∧
      x.1.val.length ≤ more.val.length + x.2.2.2.val) ⟨by simp,by simp⟩ ?_
    rintro ⟨dst,⟨⟩,first,k⟩ ⟨a1,a2⟩
    cases first <;> simp only [eval.query.astep.try_need_all_loop.body,core.option.Option.is_none,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
      eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch] <;> size_auto

theorem projection_places_size (c : eval.context.Ctx) (h : eval.heap.Heap)
    (l : Usize) (js : Slice Usize) :
    Post (project_places Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer eval.outcome.Place) c h l js ()) fun r =>
      Grew h js.val.length r.2.1 ∧ ∃ ps, r.1 = .Ok ps ∧ ps.val.length ≤ js.val.length := by
  simp only [project_places,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  unfold project_places_loop
  refine post_loop (fun x => x.2.2.2.val ≤ js.val.length ∧ Grew h x.2.2.2.val x.1 ∧
    x.2.2.1.val.length ≤ x.2.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1,⟨⟩,v,k⟩ ⟨a1,a2,a3⟩
  simp only [project_places_loop.body,Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals size_done
  exact ⟨v,rfl,a3.trans a1⟩

theorem projection_results_size (rs : ReadReps) (operand : eval.outcome.Place)
    (ps : Slice eval.outcome.Place) :
    Post (project_results directIds (Lemma_irPlanTypingSlot eval.outcome.Place)
      rs operand ps ()) Writes := by
  simp only [project_results,direct_gather,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun _ _ => ?_
  unfold project_results_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,g,k⟩ _
  simp only [project_results_loop.body,Gathered.into_result,bind_ok]
  split
  · exact post_ok.mpr ⟨_,rfl⟩
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_true _) fun r _ => ?_
  cases r with
  | none => exact post_fail
  | some rep =>
    refine post_bind (post_true _) fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,Gathered.try_join_rep,Std.bind_assoc]
      refine written (direct_join_writes _ _) fun _ => ?_
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,direct_read,Std.bind_assoc]
      size_auto
    · size_auto

theorem eval_query_astep_abstract_member {c : eval.context.Ctx} {rs : eval.query.astep.ReadReps}
    (h : eval.heap.Heap) (hl : RepsIn C cells rs) (p : eval.outcome.Place)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Post (Lemma.Link.QueryLists.directMember c h rs p more) (RuleSize h more C.insts C.insts) := by
  unfold Lemma.Link.QueryLists.directMember try_abstract_member
  simp only [Std.bind_assoc]
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  cases n
  all_goals try exact post_fail_bind
  simp only [Std.bind_assoc]
  refine post_bind (eval_query_astep_ReadReps_rep hl _) fun r hr => ?_
  cases r with
  | none => simp only [uncurry,bind_ok]; exact post_ok.mpr ⟨(Grew.refl _).mono (Nat.zero_le _),stopOf_need.mpr trivial,Nat.le_add_right _ _⟩
  | some r =>
    have instances : Post r.instances fun v => v.val.length ≤ C.insts := by
      cases r <;> simp only [eval.query.table.Rep.instances,post_ok,deref_val]
      · exact hr
      · exact Nat.zero_le _
      · exact hr.1
    simp only [Std.bind_assoc]
    refine post_bind instances fun v hv => ?_
    refine post_bind (projection_places_size c h _ v) ?_
    rintro ⟨r,h1,⟨⟩⟩ ⟨growth,ps,eq,len⟩
    change r = _ at eq
    subst r
    simp only [Std.bind_assoc,uncurry,lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold RuleSize
    refine post_bind (eval_query_table_room _) ?_
    intro status stop
    cases status with
    | Err reason =>
      simp only [Std.bind_assoc,bind_ok]
      exact post_residual (post_ok.mpr ⟨growth.mono hv,StopOf.mono stop (fun full => full.mono (by have := (growth.mono hv).size; simpa using this)),Nat.le_add_right _ _⟩)
    | Ok =>
      simp only [Std.bind_assoc,bind_ok]
      refine post_bind (eval_query_astep_need_all rs _ more) ?_
      rintro ⟨r,out,⟨⟩⟩ ⟨s,length⟩
      simp only [deref_val] at length
      cases r with
      | Err reason =>
        simp only [Std.bind_assoc,uncurry,bind_ok]
        exact post_residual (post_ok.mpr ⟨growth.mono hv,StopOf.mono s False.elim,by dsimp only; omega⟩)
      | Ok =>
        simp only [Std.bind_assoc,uncurry,bind_ok]
        refine written (projection_results_size rs _ _) fun a => ?_
        simp only [bind_ok,post_ok,onStop_ok]
        exact ⟨growth.mono hv,trivial,by omega⟩

/-! ## The step -/

/-- The operators whose rule is a search with nothing fixed. -/
def passNode : ir.program.Node → Bool
  | .IsVeto _ | .Boolean _ | .Number _ | .Text _ | .SelfInstance | .Name _ | .Binder _ | .Project _ _ _ _
  | .Apply _ _ _ | .Unit _ | .List _ _ | .Append _ _ | .Top _ _ | .Map _ _ | .First _ | .Last _
  | .Lookup _ _ => true
  | _ => false

/-- The places of the operands of a fold that gives a value. -/
def FoldOf (c : eval.context.Ctx) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (ps : alloc.vec.Vec eval.outcome.Place) (n : ir.program.Node) : Prop :=
  eval.query.astep.try_fold_operands
    (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place)
    c h p n () = .ok (.Ok (some ps),())

/-- The list of an operator with a body that is no `map`. -/
def bodyList : ir.program.Node → Option Usize
  | .Filter l _ | .Sort l _ _ | .Find l _ | .Any l _ | .All l _ | .Sum l _ _ | .Product l _ => some l
  | _ => none

/-- The searches of the step of a place, each of which adds at most `N`. -/
structure StepSearch (c : eval.context.Ctx) (h : eval.heap.Heap) (rs : eval.query.astep.ReadReps)
    (p : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) (n : ir.program.Node)
    (N : Nat) : Prop where
  pass : passNode n = true → PlainSearch ⟨c, rs⟩ p .Pass h more N
  cond : ∀ a b d, n = .Choose a b d → PlainSearch ⟨c, rs⟩ p .Cond h more N
  given : ∀ l fb, n = .Given l fb →
    Post (Lemma.Link.QueryLists.directSearch h ⟨c, rs⟩ p .Pass (alloc.vec.Vec.deref rs.followed.met) more)
      (SearchSize h rs.followed.met.val.length more.val.length N)
  fold : ∀ ps b, FoldOf c h p ps n → FoldSearch ⟨c, rs⟩ p h ⟨ps, b⟩ N
  body : ∀ x, bodyList n = some x → ∀ r,
    eval.query.astep.lists.rep_of ⟨c, rs⟩ { p with expr := x } = .ok (.Ok r) →
    eval.query.table.Rep.is_top r = .ok false → ∀ vs, eval.query.table.Rep.lists r = .ok vs →
    ∀ v ∈ vs.val, EverySearch ⟨c, ⟨c, rs⟩, p, { p with expr := x }⟩ h v more N
  lookup : ∀ t ks, n = .Lookup t ks →
    Post (Lemma.Link.QueryLists.directLookup c h ⟨c,rs⟩ p more) (RuleSize h more (3 * N) N)
  keyed : ∀ x, n = .Unique x ∨ n = .Index x → KeyedSearch ⟨c, rs⟩ p x h more N

/-- The operands of a junction. -/
def junctionLen : ir.program.Node → Nat
  | .And es | .Or es => es.val.length
  | _ => 0

/-- The nodes of the expressions of the program have a size of at most `e`. What other nodes the table
has, no query looks at. -/
def NodesWithin (nodes : List ir.program.Node) (P : Lemma.Ir.Program) (size : ir.program.Node → Nat) (e : Nat) :
    Prop :=
  ∀ (i : Nat) (n : ir.program.Node) (x : Lemma.Ir.Expr), nodes[i]? = some n → Lemma.Link.ExprRep nodes i x → P.HasExpr x →
    size n ≤ e

/-- What the step of a place adds at most. -/
def astepLen (C : Caps) (e m N : Nat) : Nat :=
  keyedLen C.len C.insts C.keys N + overLen C.len N + 4 * N + C.insts + e + m + 3

theorem RuleSize.mono {h : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place} {K K' M M' : Nat}
    {r} (hr : RuleSize h more K M r) (hK : K ≤ K') (hM : M ≤ M') : RuleSize h more K' M' r :=
  ⟨hr.1.mono hK, hr.2.1.mono fun h => h.mono (by omega), hr.2.2.trans (by omega)⟩

theorem eval_query_astep_abstract_step {c : eval.context.Ctx} {h : eval.heap.Heap}
    {rs : eval.query.astep.ReadReps} {p : eval.outcome.Place}
    {more : alloc.vec.Vec eval.outcome.Place} {N e : Nat} (h1 : C.lists ≤ 1) (hc : ProgCap C c)
    (hl : RepsIn C h.cells.val rs)
    (hs : ∀ n, c.program.exprs.nodes.val[p.expr.val]? = some n →
      StepSearch c h rs p more n N ∧ junctionLen n ≤ e) :
    Post (eval.query.astep.abstract_step c h rs p more)
      (RuleSize h more (astepLen C e rs.followed.met.val.length N) (C.len + N + C.insts)) := by
  have none : ∀ a, RuleSize h more (astepLen C e rs.followed.met.val.length N)
      (C.len + N + C.insts) (.Ok a, h, more) := fun a =>
    ⟨(Grew.refl _).mono (Nat.zero_le _), trivial, Nat.le_add_right _ _⟩
  rw [Lemma.Link.QueryLists.dispatch_eq]
  unfold Lemma.Link.QueryLists.stepView
  refine post_bind (post_true _) fun b _ => ?_
  split
  · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ => post_ok.mpr (none _)
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  obtain ⟨hs, hj⟩ := hs n hn
  have plain : ∀ {m}, PlainSearch ⟨c, rs⟩ p m h more N → _ := fun {m} hm =>
    SearchSize.rule (K := astepLen C e rs.followed.met.val.length N) (M := C.len + N + C.insts) hm
      (by unfold astepLen overLen; omega) (by omega)
  have fold : ∀ ps b, (b = false → FoldOf c h p ps n) → Post (do
      let (r, heap1) ← Lemma.Link.QueryLists.directFold c h rs p ⟨ps, b⟩
      Result.ok (r, heap1, more)) (RuleSize h more (astepLen C e rs.followed.met.val.length N)
        (C.len + N + C.insts)) := fun ps b hf => by
    refine post_bind (eval_query_astep_strict_fold fun hb => hs.fold ps b (hf hb)) ?_
    rintro ⟨r, h2⟩ ⟨a1, a2⟩
    exact post_ok.mpr ⟨a1.mono (by unfold astepLen overLen; omega),
      a2.mono fun h => h.mono (by unfold astepLen overLen; omega), Nat.le_add_right _ _⟩
  have junction : ∀ es : alloc.vec.Vec Usize, es.val.length ≤ e → ∀ b, Post (do
      let r ← eval.query.table.step_room (alloc.vec.Vec.len es)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← eval.reads.places_of p.frame (alloc.vec.Vec.deref es)
        let ps ← Lemma.Link.QueryLists.directDistinct (alloc.vec.Vec.deref v)
        let g ← Lemma.Link.QueryLists.directNew
        let (r1, heap1, g1) ←
          Lemma.Link.QueryLists.directJunction h { ctx := c, reps := rs } Option.none
            (alloc.vec.Vec.deref ps) b g
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ← eval.query.astep.Gathered.into_result g1
          Result.ok (core.result.Result.Ok a, heap1, more)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              eval.query.astep.AResult (core.convert.FromSame
              eval.query.table.Halt) residual
          Result.ok (r2, heap1, more)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        Result.ok (r1, h, more)) (RuleSize h more (astepLen C e rs.followed.met.val.length N)
          (C.len + N + C.insts)) := by
    intro es he b
    have hk : e + 5 ≤ astepLen C e rs.followed.met.val.length N := by unfold astepLen overLen; omega
    clear none plain fold hs
    generalize astepLen C e rs.followed.met.val.length N = K at *
    unfold RuleSize
    lists_walk
    all_goals size_end
  have body : ∀ x, bodyList n = some x ∨ (∃ b, n = .Map x b) →
      Post (Lemma.Link.QueryLists.directBody c h ⟨c, rs⟩ p x more)
        (RuleSize h more (astepLen C e rs.followed.met.val.length N) (C.len + N + C.insts)) := by
    intro x hx
    refine post_mono (eval_query_astep_lists_body_operator (C := C) (N := N) h1 hl ?_ ?_)
      fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)
    · intro a b hm
      rw [hn] at hm
      cases hm
      exact hs.pass rfl
    · intro r a1 a2 vs a3 v hv
      rcases hx with hx | ⟨b, rfl⟩
      · exact hs.body x hx r a1 a2 vs a3 v hv
      · intro m y hm hy
        rw [hn] at hm
        cases hm
        exact hy.elim
  refine post_bind_eq ?_
  rintro ⟨status,⟨⟩⟩ source
  rcases status with (_|operands) | reason
  case Err => exact post_fail_bind
  case Ok.some =>
    cases n <;> exact post_ok_bind (post_ok_bind (fold operands _ (fun _ => source)))
  cases n
  case Project a b d t =>
    refine post_ok_bind (post_ok_bind ?_)
    dsimp only
    refine post_ok_bind (post_bind (hs.pass rfl _ rfl) ?_)
    rintro ⟨r, h2, m⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
    swap
    · exact post_residual (post_ok.mpr ⟨a1.mono (by unfold astepLen overLen; omega),
        StopOf.mono a2 fun h => h.mono (by unfold astepLen overLen; omega), by dsimp only; omega⟩)
    refine post_bind (eval_query_astep_abstract_member h2 hl p m) ?_
    rintro ⟨r, h3, m2⟩ ⟨b1, b2, b3⟩
    dsimp only at b1 b2 b3 ⊢
    have b4 := (a1.trans b1).mono (k' := astepLen C e rs.followed.met.val.length N)
      (by unfold astepLen overLen; omega)
    refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
    · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
        post_ok.mpr ⟨b4, trivial, by dsimp only; omega⟩
    · exact post_residual (post_ok.mpr ⟨b4,
        StopOf.mono b2 fun h => h.mono (by have := a1.size; unfold astepLen overLen; omega),
        by dsimp only; omega⟩)
  case Given a b => 
    refine post_ok_bind (post_ok_bind ?_)
    dsimp only
    refine post_bind (hs.given a b rfl) ?_
    rintro ⟨r, h2, m⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    have b4 := a1.mono (k' := astepLen C e rs.followed.met.val.length N)
      (by unfold astepLen overLen; omega)
    refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
    · exact post_bind (post_true _) fun g _ => post_ok.mpr ⟨b4, trivial, by dsimp only; omega⟩
    · exact post_residual (post_ok.mpr ⟨b4,
        StopOf.mono a2 fun h => h.mono (by unfold astepLen overLen; omega), by dsimp only; omega⟩)
  case Choose a b d => exact post_ok_bind (post_ok_bind (plain (hs.cond a b d rfl)))
  case And es =>
    refine post_ok_bind (post_ok_bind ?_)
    dsimp only
    simp only [Lemma.Link.QueryLists.nodeAnswer,Lemma.Link.QueryLists.junctionAnswer]
    rw [Lemma.Link.QueryTable.direct_and_or]
    exact junction es (Nat.le_trans (Nat.le_of_eq rfl) hj) false
  case Or es =>
    refine post_ok_bind (post_ok_bind ?_)
    dsimp only
    simp only [Lemma.Link.QueryLists.nodeAnswer,Lemma.Link.QueryLists.junctionAnswer]
    rw [Lemma.Link.QueryTable.direct_and_or]
    exact junction es (Nat.le_trans (Nat.le_of_eq rfl) hj) true
  case Prim | Violate | Lower | Upper | Range | Member =>
    simp [eval.query.astep.try_fold_operands,Lemma.Link.QueryAStep.direct_fold_places,
      lift,Lemma.Link.HeapSpec.bind_eq_ok] at source
  case SizeOf m u =>
    simp [eval.query.astep.try_fold_operands,lift,Lemma.Link.HeapSpec.bind_eq_ok] at source
    obtain ⟨_,_,_,_,_,(_|e),_,bad⟩ := source <;>
      simp [Lemma.Link.QueryAStep.direct_fold_places,Lemma.Link.HeapSpec.bind_eq_ok] at bad
  case First l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_end (C := C) h1 hl
      (hs.pass rfl)) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Last l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_end (C := C) h1 hl
      (hs.pass rfl)) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Unique l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_keyed (C := C) h1 hc hl
      (hs.keyed _ (.inl rfl))) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Index l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_keyed (C := C) h1 hc hl
      (hs.keyed _ (.inr rfl))) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Lookup t ks =>
    exact post_ok_bind (post_ok_bind (post_mono (hs.lookup t ks rfl) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Map l b => exact post_ok_bind (post_ok_bind (body l (.inr ⟨b, rfl⟩)))
  all_goals first
    | exact post_ok_bind (post_ok_bind (plain (hs.pass rfl)))
    | exact post_ok_bind (post_ok_bind (body _ (.inl rfl)))

end Lemma.Size
