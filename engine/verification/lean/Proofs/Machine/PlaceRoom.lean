module
public import Proofs.Machine.Value
public import Proofs.Machine.Env
public import Proofs.Steps.ListsElement
public import Proofs.Encode.IntakeReach
public import Proofs.CommonRust

/-! `place_room`, the check of the machine before the rule of a place: the heap has at most an eighth
of the indices as cells, the memo at most a 64th as entries, the rows of the operand of a `unique`
or an `index` times the parts of a key are within an eighth, and the lists that an `append` joins
have at most a 64th as elements together. It stops for the indices otherwise. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- `storage::room`: at most an eighth of the indices. -/
theorem room_spec (i : Usize) :
    eval.storage.room i ⦃ r => match r with
      | .Ok _ => i.val ≤ heapRoom
      | .Err s => s = .Index ∧ heapRoom < i.val ⦄ := by
  unfold eval.storage.room
  step as ⟨m, hm⟩
  have hmax : m.val = heapRoom := by scalar_tac
  by_cases h : i > m
  · have : m.val < i.val := by scalar_tac
    simp only [h, ite_true, spec_ok]
    exact ⟨trivial, by omega⟩
  · have : i.val ≤ m.val := by scalar_tac
    simp only [h, ite_false, spec_ok]
    omega

/-- `storage::step_room`: at most a 64th of the indices. -/
theorem step_room_spec (i : Usize) :
    eval.storage.step_room i ⦃ r => match r with
      | .Ok _ => i.val ≤ stepRoom
      | .Err s => s = .Index ∧ stepRoom < i.val ⦄ := by
  unfold eval.storage.step_room
  step as ⟨m, hm⟩
  have hmax : m.val = stepRoom := by scalar_tac
  by_cases h : i > m
  · have : m.val < i.val := by scalar_tac
    simp only [h, ite_true, spec_ok]
    exact ⟨trivial, by omega⟩
  · have : i.val ≤ m.val := by scalar_tac
    simp only [h, ite_false, spec_ok]
    omega

/-- `storage::keys_room`: the parts of the keys of all rows are within an eighth of the indices. -/
theorem keys_room_spec (n key : Usize) (hkey : key.val + 1 ≤ Usize.max) :
    eval.storage.keys_room n key ⦃ r => match r with
      | .Ok _ => n.val ≤ heapRoom / (key.val + 1)
      | .Err s => s = .Index ∧ heapRoom / (key.val + 1) < n.val ⦄ := by
  unfold eval.storage.keys_room
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have h2 : i2.val = heapRoom / (key.val + 1) := by
    have : i.val = heapRoom := by scalar_tac
    rw [hi2, this, hi1]
  by_cases h : n > i2
  · have : i2.val < n.val := by scalar_tac
    simp only [h, ite_true, spec_ok]
    exact ⟨trivial, by omega⟩
  · have : n.val ≤ i2.val := by scalar_tac
    simp only [h, ite_false, spec_ok]
    omega

/-- The elements of the list or table that a place has in the entries, 0 when it has none. -/
noncomputable def operandLen (es : List Entry) (x : Place) : Nat :=
  match Memo.ofEntries es x with
  | some (.val v) => (v.asList?.map List.length).getD 0
  | _ => 0

/-- What `place_room` has checked when it returns. -/
def PlaceRoomOk (c : Ctx) (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  HeapStepRoom heap ∧ es.length ≤ stepRoom ∧
    (∀ le, (π.expr = .unique le ∨ π.expr = .index le) →
      operandLen es ⟨π.frame, le⟩ ≤ heapRoom / (c.prog.maxKey + 1)) ∧
    ∀ a b, π.expr = .append a b →
      operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩ ≤ stepRoom

/-- What `place_room` has found when it stops. -/
def PlaceRoomStop (c : Ctx) (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  heapRoom < heap.cells.val.length ∨ stepRoom < es.length ∨
    (∃ le, (π.expr = .unique le ∨ π.expr = .index le) ∧
      heapRoom / (c.prog.maxKey + 1) < operandLen es ⟨π.frame, le⟩) ∨
    ∃ a b, π.expr = .append a b ∧
      stepRoom < operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩

theorem exprRep_unique_node {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (h : ExprRep nodes i (.unique x)) :
    ∃ a : Usize, nodes[i]? = some (.Unique a) ∧ ExprRep nodes a.val x := by
  cases h with
  | unique h hx => exact ⟨_, h, hx⟩

theorem exprRep_index_node {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (h : ExprRep nodes i (.index x)) :
    ∃ a : Usize, nodes[i]? = some (.Index a) ∧ ExprRep nodes a.val x := by
  cases h with
  | index h hx => exact ⟨_, h, hx⟩

theorem exprRep_append_node {nodes : List ir.program.Node} {i : Nat} {x y : Expr}
    (h : ExprRep nodes i (.append x y)) :
    ∃ a b : Usize, nodes[i]? = some (.Append a b) ∧ ExprRep nodes a.val x ∧
      ExprRep nodes b.val y := by
  cases h with
  | append h hx hy => exact ⟨_, _, h, hx, hy⟩

theorem exprRep_of_unique {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Unique a)) :
    ∃ x, e = .unique x ∧ ExprRep nodes a.val x := by
  cases h <;> simp_all

theorem exprRep_of_index {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Index a)) :
    ∃ x, e = .index x ∧ ExprRep nodes a.val x := by
  cases h <;> simp_all

theorem exprRep_of_append {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b : Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Append a b)) :
    ∃ x y, e = .append x y ∧ ExprRep nodes a.val x ∧ ExprRep nodes b.val y := by
  cases h <;> simp_all

/-- The length that the machine reads of an operand of a place is that of the list or table that
the operand has in the entries. -/
theorem operand_len_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep nodes heap m es) (hdup : (es.map (·.place)).Nodup)
    {frame expr : Usize} {x : Place}
    (hp : PlaceRep nodes heap { frame := frame, expr := expr } x) :
    eval.machine.operand_len heap m frame expr ⦃ n => n.val = operandLen es x ⦄ := by
  unfold eval.machine.operand_len
  step with value_of_entries_spec hn hw hm hdup hp as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    unfold operandLen
    have := ho.2 rfl
    split
    · rename_i v hv
      exact absurd hv (this v)
    · rfl
  | some v =>
    obtain ⟨w, hw1, hw2⟩ := ho.1 v rfl
    simp only
    step with list_len_spec heap v w hw2 as ⟨o1, ho1⟩
    unfold operandLen
    rw [hw1]
    cases o1 with
    | none =>
      simp only
      cases hl : w.asList? with
      | none => simp
      | some ts => rw [hl] at ho1; exact ho1.elim
    | some n =>
      simp only
      cases hl : w.asList? with
      | none => rw [hl] at ho1; exact ho1.elim
      | some ts => rw [hl] at ho1; simpa using ho1

theorem key_count {P : Program} {A : Annotations} (typed : WellTyped P A)
    {i : Nat} {D : Definition} (hi : P.definitions[i]? = some D) :
    D.key.length ≤ P.memberCount := by
  have valid := (typed.2.2 i D hi).1.2.2.2
  have keys : D.key ⊆ D.members.map (·.label) := by
    intro k hk
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (valid.2.1 k hk)
    exact List.mem_map.mpr ⟨m,member_mem_label hm⟩
  have len := List.Nodup.length_le_of_subset valid.1 keys
  rw [List.length_map] at len
  have members : D.members.length ≤ P.memberCount :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨D,List.mem_of_getElem? hi,rfl⟩)
  exact len.trans members

/-- A valid key names distinct members, each counted in the program. -/
theorem maxKey_lt {c : Ctx} (fit : c.prog.Fits) (setup : Setup c c.ann) :
    c.prog.maxKey < Usize.max := by
  have room := fit.items
  have word := nodeLimit_large
  have bound := nodeLimit_room.1
  unfold Program.maxKey
  suffices ∀ ds : List Definition, ds ⊆ c.prog.definitions →
      (ds.map (·.key.length)).foldr max 0 < Usize.max from this _ (by simp)
  intro ds
  induction ds with
  | nil => simp; omega
  | cons D ds ih =>
    intro sub
    have mem := sub (List.mem_cons_self (a := D) (l := ds))
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    have len := key_count setup.planned.htyped hi
    exact max_lt (show D.key.length < Usize.max by omega) (ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)))

/-- What `rule_room` has checked when it returns. -/
def RuleRoomOk (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  HeapStepRoom heap ∧ es.length ≤ stepRoom ∧
    ∀ a b, π.expr = .append a b →
      operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩ ≤ stepRoom

/-- What `rule_room` has found when it stops. -/
def RuleRoomStop (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  heapRoom < heap.cells.val.length ∨ stepRoom < es.length ∨
    ∃ a b, π.expr = .append a b ∧
      stepRoom < operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩

/-- The list of parts that a node holds is no longer than the parts of its expression. -/
theorem listed_parts_spec {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {n : ir.program.Node} (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    eval.machine.listed_parts n ⦃ r => r.val ≤ e.parts.length ⦄ := by
  have ids_len : ∀ {v : alloc.vec.Vec Usize} {es : List Expr},
      List.Forall₂ (ExprRep nodes) (ids v) es → v.val.length = es.length := by
    intro v es h
    simpa [ids] using h.length_eq
  unfold eval.machine.listed_parts
  cases h <;> (rw [‹nodes[i]? = some _›] at hn; cases hn)
  case apply =>
    have := (Encode.argsRep_forall₂ ‹ArgsRep _ _ _›).length_eq
    simp only [List.length_map] at this
    simp [Expr.parts, this]
  case unit =>
    have := (Encode.factorsRep_forall₂ ‹FactorsRep _ _ _›).length_eq
    simp only [List.length_map] at this
    simp [Expr.parts, this]
  case choose =>
    have := (Encode.branchesRep_forall₂ ‹BranchesRep _ _ _›).length_eq
    simp [List.length_flatMap] at this
    simp [Expr.parts, List.length_flatMap]
    omega
  case prim => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  case and => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  case or => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  case violate => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  case list => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  case lookup => simp [Expr.parts, ids_len ‹List.Forall₂ _ (ids _) _›]
  all_goals simp

/-- The parts of an expression of a program that the functions take are within the items that a step
can go through. -/
theorem parts_room {c : Ctx} (h : c.Fits) {e : Expr}
    (hhas : c.prog.HasExpr e ∨ ∃ m u, e = .sizeOf m u) : e.parts.length ≤ stepRoom := by
  rcases hhas with h1 | ⟨m, u, rfl⟩
  · have := h.1.parts h1
    omega
  · simp [Expr.parts]

/-- **`rule_room`**. -/
theorem rule_room_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    {memo : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (hparts : π.expr.parts.length ≤ stepRoom) :
    eval.machine.rule_room ctx heap memo p ⦃ r => match r with
      | .Ok _ => RuleRoomOk es π heap
      | .Err s => s = .Index ∧ RuleRoomStop es π heap ⦄ := by
  have hmlen : (alloc.vec.Vec.len memo.entries).val = es.length := by
    rw [alloc.vec.Vec.len_val]
    exact List.Forall₂.length_eq hm.1
  unfold eval.machine.rule_room
  refine spec_bind (room_spec _) ?_
  intro r hr
  cases r with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hr.1, .inl (by simpa using hr.2)⟩
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hroom : HeapStepRoom heap := by simpa [HeapStepRoom] using hr
  refine spec_bind (step_room_spec _) ?_
  intro r1 hr1
  cases r1 with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine ⟨hr1.1, .inr (.inl ?_)⟩
    have := hr1.2
    omega
  | Ok u1 =>
  simp only [bind_ok]
  have hlen : es.length ≤ stepRoom := by
    have : (alloc.vec.Vec.len memo.entries).val ≤ stepRoom := hr1
    omega
  obtain ⟨node, hnode⟩ := Lemma.Link.ExprRep.node hp.2
  rw [scan_vec_index_ok _ _ _ hnode]
  simp only [bind_ok]
  refine spec_bind (listed_parts_spec hp.2 hnode) ?_
  intro listed hlisted
  refine spec_bind (step_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err s => exact absurd hr0.2 (by omega)
  | Ok u0 =>
  simp only [bind_ok]
  -- a place that is no `append` has nothing more to check
  have plain : (∀ a b, node ≠ .Append a b) → RuleRoomOk es π heap := by
    intro h3
    refine ⟨hroom, hlen, fun a b hab => ?_⟩
    have hx := hp.2
    rw [hab] at hx
    obtain ⟨a', b', ha, -, -⟩ := exprRep_append_node hx
    rw [hnode] at ha
    exact absurd (Option.some.inj ha) (h3 a' b')
  cases node
  case Append a b =>
    obtain ⟨x, y, hxy, hxr, hyr⟩ := exprRep_of_append hp.2 hnode
    have hpa : PlaceRep ctx.program.exprs.nodes.val heap { frame := p.frame, expr := a }
        ⟨π.frame, x⟩ := ⟨hp.1, hxr⟩
    have hpb : PlaceRep ctx.program.exprs.nodes.val heap { frame := p.frame, expr := b }
        ⟨π.frame, y⟩ := ⟨hp.1, hyr⟩
    simp only
    step with operand_len_spec hn hw hm hdup hpa as ⟨first, hfirst⟩
    step with operand_len_spec hn hw hm hdup hpb as ⟨second, hsecond⟩
    have stop : stepRoom < operandLen es ⟨π.frame, x⟩ + operandLen es ⟨π.frame, y⟩ →
        RuleRoomStop es π heap := fun h => .inr (.inr ⟨x, y, hxy, h⟩)
    refine spec_bind (step_room_spec _) ?_
    intro r2 hr2
    cases r2 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hr2.1, stop (by have := hr2.2; omega)⟩
    | Ok u2 =>
    simp only [bind_ok]
    refine spec_bind (step_room_spec _) ?_
    intro r3 hr3
    cases r3 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hr3.1, stop (by have := hr3.2; omega)⟩
    | Ok u3 =>
    simp only [bind_ok]
    have h2 : first.val ≤ stepRoom := hr2
    have h3 : second.val ≤ stepRoom := hr3
    step as ⟨i2, hi2⟩
    refine spec_mono (step_room_spec _) ?_
    intro r4 hr4
    cases r4 with
    | Err s => exact ⟨hr4.1, stop (by have := hr4.2; omega)⟩
    | Ok u4 =>
      have h4 : i2.val ≤ stepRoom := hr4
      refine ⟨hroom, hlen, fun a' b' hab => ?_⟩
      rw [hxy] at hab
      cases hab
      omega
  all_goals
    simp only [spec_ok]
    exact plain (by intro a b; simp)

theorem place_room_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (henv : AnswerEnv ctx heap c memo es)
    {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π) (key : Usize)
    (hkey : key.val = c.prog.maxKey)
    (hhas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) :
    eval.machine.place_room ctx heap memo key p ⦃ r => match r with
      | .Ok _ => PlaceRoomOk c es π heap
      | .Err s => s = .Index ∧ PlaceRoomStop c es π heap ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
  have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es := henv.2.2.2.2.2.1
  have hdup : (es.map (·.place)).Nodup := henv.2.2.2.2.2.2.1.1
  have hkl := maxKey_lt henv.2.2.1.1 henv.2.2.2.2.1
  unfold eval.machine.place_room
  refine spec_bind (rule_room_spec hn hw ⟨hm.1, hm.2.2⟩ hdup hp (parts_room henv.2.2.1 hhas)) ?_
  intro r hr
  cases r with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hroom, hlen, happ⟩ := hr
  obtain ⟨node, hnode⟩ := Lemma.Link.ExprRep.node hp.2
  rw [scan_vec_index_ok _ _ _ hnode]
  simp only [bind_ok]
  -- a place that is no `unique` or `index` has nothing more to check
  have plain : (∀ a, node ≠ .Unique a) → (∀ a, node ≠ .Index a) →
      PlaceRoomOk c es π heap := by
    intro h1 h2
    refine ⟨hroom, hlen, ?_, happ⟩
    · rintro le (hle | hle)
      · have hx := hp.2
        rw [hle] at hx
        obtain ⟨a, ha, -⟩ := exprRep_unique_node hx
        rw [hnode] at ha
        exact absurd (Option.some.inj ha) (h1 a)
      · have hx := hp.2
        rw [hle] at hx
        obtain ⟨a, ha, -⟩ := exprRep_index_node hx
        rw [hnode] at ha
        exact absurd (Option.some.inj ha) (h2 a)
  -- the rows of the operand of a `unique` or an `index`
  have keyed : ∀ (l : Usize) (le : Expr), ExprRep ctx.program.exprs.nodes.val l.val le →
      (π.expr = .unique le ∨ π.expr = .index le) →
      (do
        let o ← eval.machine.value_of_place memo { p with expr := l }
        match o with
        | none => ok (core.result.Result.Ok ())
        | some v =>
          let o1 ← eval.cells.list_len heap v
          match o1 with
          | none => ok (core.result.Result.Ok ())
          | some n1 =>
            let r1 ← eval.storage.keys_room n1 key
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok ())
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame eval.storage.Stop) residual) ⦃ r => match r with
        | .Ok _ => PlaceRoomOk c es π heap
        | .Err s => s = .Index ∧ PlaceRoomStop c es π heap ⦄ := by
    intro l le hl hform
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap { p with expr := l } ⟨π.frame, le⟩ :=
      ⟨hp.1, hl⟩
    have okOf : operandLen es ⟨π.frame, le⟩ ≤ heapRoom / (c.prog.maxKey + 1) →
        PlaceRoomOk c es π heap := by
      intro h
      refine ⟨hroom, hlen, ?_, ?_⟩
      · rintro le' (h' | h') <;> rcases hform with g | g <;> rw [g] at h' <;> cases h' <;> exact h
      · intro a b hab
        rcases hform with g | g <;> rw [g] at hab <;> cases hab
    step with value_of_place_spec hn hw hm hdup hpl as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      apply okOf
      unfold operandLen
      have := ho.2 rfl
      split
      · rename_i v hv
        exact absurd hv (this v)
      · exact Nat.zero_le _
    | some v =>
      obtain ⟨w, hw1, hw2⟩ := ho.1 v rfl
      simp only
      step with list_len_spec heap v w hw2 as ⟨o1, ho1⟩
      have hop : operandLen es ⟨π.frame, le⟩ = (w.asList?.map List.length).getD 0 := by
        unfold operandLen
        rw [hw1]
      cases o1 with
      | none =>
        simp only [spec_ok]
        apply okOf
        rw [hop]
        cases hlw : w.asList? with
        | none => simp
        | some ts => rw [hlw] at ho1; exact ho1.elim
      | some n =>
        have hnl : n.val = operandLen es ⟨π.frame, le⟩ := by
          rw [hop]
          cases hlw : w.asList? with
          | none => rw [hlw] at ho1; exact ho1.elim
          | some ts => rw [hlw] at ho1; simpa using ho1
        simp only
        have hk1 : key.val + 1 ≤ Usize.max := by
          omega
        refine spec_bind (keys_room_spec n key hk1) ?_
        intro r1 hr1
        rw [hkey] at hr1
        cases r1 with
        | Err s =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hr1.1, .inr (.inr (.inl ⟨le, hform, by have := hr1.2; omega⟩))⟩
        | Ok u1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
          have hr2 : n.val ≤ heapRoom / (c.prog.maxKey + 1) := hr1
          exact okOf (by omega)
  cases node
  case Unique l =>
    obtain ⟨x, hx, hxr⟩ := exprRep_of_unique hp.2 hnode
    exact keyed l x hxr (.inl hx)
  case Index l =>
    obtain ⟨x, hx, hxr⟩ := exprRep_of_index hp.2 hnode
    exact keyed l x hxr (.inr hx)
  all_goals
    simp only [spec_ok]
    exact plain (by intro a; simp) (by intro a; simp)

end Lemma.Machine
