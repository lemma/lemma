module
public import Proofs.Machine.Value
public import Proofs.Machine.Env
public import Proofs.Steps.ListsElement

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
      | .Ok _ => i.val ≤ Usize.max / 8
      | .Err s => s = .Index ∧ Usize.max / 8 < i.val ⦄ := by
  unfold eval.storage.room
  step as ⟨m, hm⟩
  have hmax : m.val = Usize.max / 8 := by scalar_tac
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
      | .Ok _ => i.val ≤ Usize.max / 64
      | .Err s => s = .Index ∧ Usize.max / 64 < i.val ⦄ := by
  unfold eval.storage.step_room
  step as ⟨m, hm⟩
  have hmax : m.val = Usize.max / 64 := by scalar_tac
  by_cases h : i > m
  · have : m.val < i.val := by scalar_tac
    simp only [h, ite_true, spec_ok]
    exact ⟨trivial, by omega⟩
  · have : i.val ≤ m.val := by scalar_tac
    simp only [h, ite_false, spec_ok]
    omega

/-- The elements of the list or table that a place has in the entries, 0 when it has none. -/
noncomputable def operandLen (es : List Entry) (x : Place) : Nat :=
  match Memo.ofEntries es x with
  | some (.val v) => (v.asList?.map List.length).getD 0
  | _ => 0

/-- What `place_room` has checked when it returns. -/
def PlaceRoomOk (c : Ctx) (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  HeapStepRoom heap ∧ es.length ≤ Usize.max / 64 ∧
    (∀ le, (π.expr = .unique le ∨ π.expr = .index le) →
      operandLen es ⟨π.frame, le⟩ ≤ Usize.max / 8 / (c.prog.maxKey + 1)) ∧
    ∀ a b, π.expr = .append a b →
      operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩ ≤ Usize.max / 64

/-- What `place_room` has found when it stops. -/
def PlaceRoomStop (c : Ctx) (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  Usize.max / 8 < heap.cells.val.length ∨ Usize.max / 64 < es.length ∨
    (∃ le, (π.expr = .unique le ∨ π.expr = .index le) ∧
      Usize.max / 8 / (c.prog.maxKey + 1) < operandLen es ⟨π.frame, le⟩) ∨
    ∃ a b, π.expr = .append a b ∧
      Usize.max / 64 < operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩

theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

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

/-- The most parts of a key of a definition are fewer than `nameLimit`. -/
theorem maxKey_lt {P : Program} (h : P.Counted) : P.maxKey < nameLimit := by
  unfold Program.maxKey
  have key : ∀ l : List Definition, (∀ D ∈ l, D.key.length < nameLimit) →
      (l.map (·.key.length)).foldr max 0 < nameLimit := by
    intro l
    induction l with
    | nil => intro _; simp [nameLimit]
    | cons D l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      have h1 := hl D List.mem_cons_self
      have h2 := ih (fun D' hD' => hl D' (List.mem_cons_of_mem _ hD'))
      exact max_lt h1 h2
  exact key _ (fun D hD => (h.2.2.2.1 D hD).2.1)

/-- What `rule_room` has checked when it returns. -/
def RuleRoomOk (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  HeapStepRoom heap ∧ es.length ≤ Usize.max / 64 ∧
    ∀ a b, π.expr = .append a b →
      operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩ ≤ Usize.max / 64

/-- What `rule_room` has found when it stops. -/
def RuleRoomStop (es : List Entry) (π : Place) (heap : eval.heap.Heap) : Prop :=
  Usize.max / 8 < heap.cells.val.length ∨ Usize.max / 64 < es.length ∨
    ∃ a b, π.expr = .append a b ∧
      Usize.max / 64 < operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩

/-- **`rule_room`**. -/
theorem rule_room_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    {memo : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π) :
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
  have hlen : es.length ≤ Usize.max / 64 := by
    have : (alloc.vec.Vec.len memo.entries).val ≤ Usize.max / 64 := hr1
    omega
  obtain ⟨node, hnode⟩ := exprRep_node hp.2
  rw [vec_index_ok _ _ _ hnode]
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
    have stop : Usize.max / 64 < operandLen es ⟨π.frame, x⟩ + operandLen es ⟨π.frame, y⟩ →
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
    have h2 : first.val ≤ Usize.max / 64 := hr2
    have h3 : second.val ≤ Usize.max / 64 := hr3
    step as ⟨i2, hi2⟩
    refine spec_mono (step_room_spec _) ?_
    intro r4 hr4
    cases r4 with
    | Err s => exact ⟨hr4.1, stop (by have := hr4.2; omega)⟩
    | Ok u4 =>
      have h4 : i2.val ≤ Usize.max / 64 := hr4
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
    (hkey : key.val = c.prog.maxKey) :
    eval.machine.place_room ctx heap memo key p ⦃ r => match r with
      | .Ok _ => PlaceRoomOk c es π heap
      | .Err s => s = .Index ∧ PlaceRoomStop c es π heap ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
  have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es := henv.2.2.2.2.2.1
  have hdup : (es.map (·.place)).Nodup := henv.2.2.2.2.2.2.1.1
  have hmax := Encode.usize_max_64 henv.2.2.1.1.1
  have hkl : c.prog.maxKey < nameLimit := maxKey_lt henv.2.2.1.1.2.2.1
  unfold eval.machine.place_room
  refine spec_bind (rule_room_spec hn hw ⟨hm.1, hm.2.2⟩ hdup hp) ?_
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
  obtain ⟨node, hnode⟩ := exprRep_node hp.2
  rw [vec_index_ok _ _ _ hnode]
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
            let i2 ← core.num.Usize.MAX / 8#usize
            let i3 ← key + 1#usize
            let i4 ← i2 / i3
            if n1 > i4
            then ok (core.result.Result.Err eval.storage.Stop.Index)
            else ok (core.result.Result.Ok ())) ⦃ r => match r with
        | .Ok _ => PlaceRoomOk c es π heap
        | .Err s => s = .Index ∧ PlaceRoomStop c es π heap ⦄ := by
    intro l le hl hform
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap { p with expr := l } ⟨π.frame, le⟩ :=
      ⟨hp.1, hl⟩
    have okOf : operandLen es ⟨π.frame, le⟩ ≤ Usize.max / 8 / (c.prog.maxKey + 1) →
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
        step as ⟨i2, hi2⟩
        have hk1 : key.val + 1 ≤ Usize.max := by
          unfold nameLimit at hkl
          omega
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        have h4 : i4.val = Usize.max / 8 / (c.prog.maxKey + 1) := by
          have : i2.val = Usize.max / 8 := by scalar_tac
          rw [hi4, this, hi3, hkey]
        by_cases hgt : n > i4
        · have : i4.val < n.val := by scalar_tac
          simp only [hgt, ite_true, spec_ok]
          exact ⟨trivial, .inr (.inr (.inl ⟨le, hform, by omega⟩))⟩
        · have : n.val ≤ i4.val := by scalar_tac
          simp only [hgt, ite_false, spec_ok]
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
