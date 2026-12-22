module

public import Proofs.Query.SizeLists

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
  ∀ b more, eval.query.astep.strict_fold_loop0 l.reps f.operands false false false true none 0#usize =
    .ok (false, false, b, true, none) → more.val.length = 0 → PlainSearch l p .Values h more N

theorem eval_query_astep_strict_fold {c : eval.context.Ctx} {rs : eval.query.astep.ReadReps}
    {p : eval.outcome.Place} {h : eval.heap.Heap} {f : eval.query.astep.Fold} {N : Nat}
    (hs : f.violate = false → FoldSearch ⟨c, rs⟩ p h f N) :
    Post (eval.query.astep.strict_fold c h rs p f) fun r =>
      Grew h (3 * N) r.2 ∧
        OnStop r.1 (Full (h.cells.val.length + (3 * N))) := by
  have none : ∀ a, (Grew h (3 * N) h ∧
      OnStop (T := eval.query.astep.AResult) (.Ok a) (Full (h.cells.val.length + (3 * N)))) :=
    fun a => ⟨(Grew.refl _).mono (Nat.zero_le _), trivial⟩
  unfold eval.query.astep.strict_fold
  refine post_bind_eq fun r h0 => ?_
  obtain ⟨b1, b2, b3, b4, o⟩ := r
  cases o with
  | some q => exact post_ok.mpr ⟨(Grew.refl _).mono (Nat.zero_le _), stopOf_need.mpr trivial⟩
  | none =>
    dsimp only [Aeneas.Std.uncurry]
    refine post_bind (post_true _) fun g _ => ?_
    split
    · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _)
    split
    · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
        post_bind (post_true _) fun g _ => post_ok.mpr (none _)
    refine post_bind (post_true _) fun g1 _ => ?_
    split
    · split
      · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
          post_bind (post_true _) fun g _ => post_ok.mpr (none _)
      · simp_all only [Bool.not_eq_true]
        refine post_ok_bind (post_bind (hs trivial _ _ h0 rfl _ rfl) ?_)
        rintro ⟨r, h1, m⟩ ⟨a1, a2, a3, a4⟩
        dsimp only at a1 a2 ⊢
        cases r with
        | Err e1 =>
          cases e1 with
          | Stop s => exact post_ok.mpr ⟨a1.mono (by omega), StopOf.mono a2 fun h => h.mono (by omega)⟩
          | Need q =>
            exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
              post_bind (post_true _) fun _ _ => post_fail
        | Ok v =>
          refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
          split
          · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
              post_ok.mpr ⟨a1.mono (by omega), trivial⟩
          · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨a1.mono (by omega), trivial⟩
    · split
      · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ =>
          post_ok.mpr (none _)
      · exact post_bind (post_true _) fun g _ => post_ok.mpr (none _)

/-! ## The members of a projection -/

theorem eval_query_astep_need_all (rs : eval.query.astep.ReadReps)
    (ps : Slice eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.need_all rs ps more) fun r => OnStop r.1 False ∧
      r.2.val.length ≤ more.val.length + ps.val.length := by
  have l0 : Post (eval.query.astep.need_all_loop0 rs ps (alloc.vec.Vec.new _) 0#usize) fun r =>
      r.val.length ≤ ps.val.length := by
    unfold eval.query.astep.need_all_loop0
    refine post_loop (fun x => x.2.val ≤ ps.val.length ∧ x.1.val.length ≤ x.2.val)
      ⟨by simp, by simp⟩ ?_
    rintro ⟨m, k⟩ ⟨a1, a2⟩
    simp only [eval.query.astep.need_all_loop0.body]
    size_auto
  have l1 : ∀ ms, Post (eval.query.astep.need_all_loop1 more ms 1#usize) fun r =>
      r.val.length ≤ more.val.length + ms.val.length := by
    intro ms
    unfold eval.query.astep.need_all_loop1
    refine post_loop (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ ms.val.length + 1 ∧
      x.1.val.length + 1 ≤ more.val.length + x.2.val) ⟨by simp, by simp, by simp⟩ ?_
    rintro ⟨m, k⟩ ⟨a1, a2, a3⟩
    simp only [eval.query.astep.need_all_loop1.body]
    size_auto
  unfold eval.query.astep.need_all
  size_auto

theorem eval_query_astep_abstract_member_loop0 (q : eval.query.table.Parts) :
    Post (eval.query.astep.abstract_member_loop0 q (alloc.vec.Vec.new Usize) 0#usize) fun r =>
      r.val.length ≤ q.insts.items.val.length := by
  unfold eval.query.astep.abstract_member_loop0
  refine post_loop (fun x => x.2.val ≤ q.insts.items.val.length ∧ x.1.val.length ≤ x.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, k⟩ ⟨a1, a2⟩
  simp only [eval.query.astep.abstract_member_loop0.body]
  size_auto

theorem eval_query_astep_abstract_member_loop5 (q : eval.query.table.Parts) :
    Post (eval.query.astep.abstract_member_loop5 q (alloc.vec.Vec.new Usize) 0#usize) fun r =>
      r.val.length ≤ q.insts.items.val.length :=
  eval_query_astep_abstract_member_loop0 q

theorem eval_query_astep_abstract_member_loop1 (c : eval.context.Ctx) (h : eval.heap.Heap)
    (l : Usize) (js : alloc.vec.Vec Usize) :
    Post (eval.query.astep.abstract_member_loop1 c.program.exprs.nodes c.program.exprs.slots
      c.program.definitions c.program.measures c.program.root c.annotations c.tables c.request h l js
      (alloc.vec.Vec.new _) 0#usize) fun r =>
        Grew h js.val.length r.1 ∧ r.2.val.length ≤ js.val.length := by
  unfold eval.query.astep.abstract_member_loop1
  refine post_loop (fun x => x.2.2.val ≤ js.val.length ∧ Grew h x.2.2.val x.1 ∧
    x.2.1.val.length ≤ x.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, v, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.abstract_member_loop1.body]
  size_auto

theorem eval_query_astep_abstract_member_loop3 (c : eval.context.Ctx) (h : eval.heap.Heap)
    (l : Usize) (js : alloc.vec.Vec Usize) :
    Post (eval.query.astep.abstract_member_loop3 c.program.exprs.nodes c.program.exprs.slots
      c.program.definitions c.program.measures c.program.root c.annotations c.tables c.request h l js
      (alloc.vec.Vec.new _) 0#usize) fun r =>
        Grew h js.val.length r.1 ∧ r.2.val.length ≤ js.val.length :=
  eval_query_astep_abstract_member_loop1 c h l js

theorem eval_query_astep_abstract_member_loop6 (c : eval.context.Ctx) (h : eval.heap.Heap)
    (l : Usize) (js : alloc.vec.Vec Usize) :
    Post (eval.query.astep.abstract_member_loop6 c.program.exprs.nodes c.program.exprs.slots
      c.program.definitions c.program.measures c.program.root c.annotations c.tables c.request h l js
      (alloc.vec.Vec.new _) 0#usize) fun r =>
        Grew h js.val.length r.1 ∧ r.2.val.length ≤ js.val.length :=
  eval_query_astep_abstract_member_loop1 c h l js

theorem eval_query_astep_abstract_member {c : eval.context.Ctx} {rs : eval.query.astep.ReadReps}
    (h : eval.heap.Heap) (hl : RepsIn C cells rs) (p : eval.outcome.Place)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Post (eval.query.astep.abstract_member c h rs p more) (RuleSize h more C.insts C.insts) := by
  unfold eval.query.astep.abstract_member
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  cases n
  all_goals try exact post_fail
  refine post_bind (eval_query_astep_ReadReps_rep hl _) fun r hr => ?_
  cases r with
  | none => exact post_ok.mpr ⟨(Grew.refl _).mono (Nat.zero_le _), stopOf_need.mpr trivial, Nat.le_add_right _ _⟩
  | some r =>
    unfold RuleSize
    cases r with
    | Top q =>
      have hq : q.insts.items.val.length ≤ C.insts := hr
      dsimp only
      lists_walk
      all_goals size_end
    | Single v =>
      dsimp only
      lists_walk
      all_goals size_end
    | Plain f q =>
      have hq : q.insts.items.val.length ≤ C.insts := hr.1
      dsimp only
      lists_walk
      all_goals size_end

/-! ## The step -/

/-- The operators whose rule is a search with nothing fixed. -/
def passNode : ir.program.Node → Bool
  | .IsVeto _ | .Boolean _ | .Number _ | .Text _ | .SelfInstance | .Name _ | .Binder _ | .Project _ _ _ _
  | .Apply _ _ _ | .Unit _ | .List _ _ | .Append _ _ | .Top _ _ | .Map _ _ | .First _ | .Last _
  | .Lookup _ _ => true
  | _ => false

/-- The places of the operands of a fold that gives a value. -/
def FoldOf (c : eval.context.Ctx) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (ps : alloc.vec.Vec eval.outcome.Place) : ir.program.Node → Prop
  | .Prim _ es => eval.reads.places_of p.frame (alloc.vec.Vec.deref es) = .ok ps
  | .Range a b | .Member a b => ∃ v, eval.copies.two_ids a b = .ok v ∧
    eval.reads.places_of p.frame (alloc.vec.Vec.deref v) = .ok ps
  | .Lower e | .Upper e => ∃ v, eval.copies.one_id e = .ok v ∧
    eval.reads.places_of p.frame (alloc.vec.Vec.deref v) = .ok ps
  | .SizeOf m u => ∃ i d e v, eval.cells.frame_instance h p.frame = .ok i ∧
    eval.cells.instance_definition h i = .ok d ∧ eval.context.Ctx.size_row c d m u = .ok (some e) ∧
    eval.copies.one_id e = .ok v ∧ eval.reads.places_of p.frame (alloc.vec.Vec.deref v) = .ok ps
  | _ => False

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
    Post (eval.query.astep.search h ⟨c, rs⟩ p .Pass (alloc.vec.Vec.deref rs.followed.met) more)
      (SearchSize h rs.followed.met.val.length more.val.length N)
  fold : ∀ ps b, FoldOf c h p ps n → FoldSearch ⟨c, rs⟩ p h ⟨ps, b⟩ N
  body : ∀ x, bodyList n = some x → ∀ r,
    eval.query.astep.lists.rep_of ⟨c, rs⟩ { p with expr := x } = .ok (.Ok r) →
    eval.query.table.Rep.is_top r = .ok false → ∀ vs, eval.query.astep.lists.lists_of r = .ok vs →
    ∀ v ∈ vs.val, EverySearch ⟨c, ⟨c, rs⟩, p, { p with expr := x }⟩ h v more N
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
  keyedLen C.len C.insts C.keys N + overLen C.len N + 4 * N + C.insts + e + m + 5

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
  unfold eval.query.astep.abstract_step
  refine post_bind (post_true _) fun b _ => ?_
  split
  · exact post_bind (post_true _) fun g _ => post_bind (post_true _) fun g _ => post_ok.mpr (none _)
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
  obtain ⟨hs, hj⟩ := hs n hn
  have plain : ∀ {m}, PlainSearch ⟨c, rs⟩ p m h more N → _ := fun {m} hm =>
    SearchSize.rule (K := astepLen C e rs.followed.met.val.length N) (M := C.len + N + C.insts) hm
      (by unfold astepLen overLen; omega) (by omega)
  have fold : ∀ ps b, (b = false → FoldOf c h p ps n) → Post (do
      let (r, heap1) ← eval.query.astep.strict_fold c h rs p ⟨ps, b⟩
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
        let ps ← eval.query.astep.distinct (alloc.vec.Vec.deref v)
        let g ← eval.query.astep.Gathered.new
        let (r1, heap1, g1) ←
          eval.query.astep.lists.junction h { ctx := c, reps := rs } Option.none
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
    have hk : e + 5 ≤ astepLen C e rs.followed.met.val.length N := by unfold astepLen; omega
    clear none plain fold hs
    generalize astepLen C e rs.followed.met.val.length N = K at *
    unfold RuleSize
    lists_walk
    all_goals size_end
  have body : ∀ x, bodyList n = some x ∨ (∃ b, n = .Map x b) →
      Post (eval.query.astep.lists.body_operator c h ⟨c, rs⟩ p x more)
        (RuleSize h more (astepLen C e rs.followed.met.val.length N) (C.len + N + C.insts)) := by
    intro x hx
    refine post_mono (eval_query_astep_lists_body_operator (C := C) (N := N) h1 hl ?_ ?_)
      fun r hr => hr.mono (by unfold astepLen; omega) (by omega)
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
    exact junction es (Nat.le_trans (Nat.le_of_eq rfl) hj) false
  case Or es =>
    refine post_ok_bind (post_ok_bind ?_)
    exact junction es (Nat.le_trans (Nat.le_of_eq rfl) hj) true
  case Prim o es =>
    exact post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps false fun _ => hp)))
  case Violate o es t =>
    exact post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps true fun h => nomatch h)))
  case Lower a =>
    exact post_assoc (post_bind_eq fun v hv => post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps false fun _ => ⟨v, hv, hp⟩))))
  case Upper a =>
    exact post_assoc (post_bind_eq fun v hv => post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps false fun _ => ⟨v, hv, hp⟩))))
  case Range a b =>
    exact post_assoc (post_bind_eq fun v hv => post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps false fun _ => ⟨v, hv, hp⟩))))
  case Member a b =>
    exact post_assoc (post_bind_eq fun v hv => post_assoc (post_bind_eq fun ps hp =>
      post_ok_bind (post_ok_bind (fold ps false fun _ => ⟨v, hv, hp⟩))))
  case SizeOf m u =>
    refine post_assoc (post_bind_eq fun b1 _ => post_assoc (post_bind_eq fun _ _ =>
      post_assoc (post_bind_eq fun i hi => post_assoc (post_bind_eq fun d hd =>
        post_assoc (post_bind_eq fun o ho => ?_)))))
    cases o with
    | none => exact post_fail_bind
    | some x =>
      exact post_assoc (post_bind_eq fun v hv => post_assoc (post_bind_eq fun ps hp =>
        post_ok_bind (post_ok_bind (fold ps false fun _ => ⟨i, d, x, v, hi, hd, ho, hv, hp⟩))))
  case First l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_end (C := C) h1 hl
      (hs.pass rfl)) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Last l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_end (C := C) h1 hl
      (hs.pass rfl)) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Unique l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_keyed (C := C) h1 hc hl
      (hs.keyed _ (.inl rfl))) fun r hr => hr.mono (by unfold astepLen; omega) (by omega)))
  case Index l =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_keyed (C := C) h1 hc hl
      (hs.keyed _ (.inr rfl))) fun r hr => hr.mono (by unfold astepLen; omega) (by omega)))
  case Lookup t ks =>
    exact post_ok_bind (post_ok_bind (post_mono (eval_query_astep_lists_lookup (C := C) h1 hl
      (hs.pass rfl)) fun r hr => hr.mono (by unfold astepLen overLen; omega) (by omega)))
  case Map l b => exact post_ok_bind (post_ok_bind (body l (.inr ⟨b, rfl⟩)))
  all_goals first
    | exact post_ok_bind (post_ok_bind (plain (hs.pass rfl)))
    | exact post_ok_bind (post_ok_bind (body _ (.inl rfl)))

end Lemma.Size
