module
public import Proofs.Steps.StepViolate

/-! Package S1: `range_out`, `end_out`, `member_out` with the growth of the heap, and the rule of
`range`, `lower`, `upper` and `member` (`StepRefines.strictOps`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What a pure function of the rules gives: an optional outcome, the heap, and what the Lean gives. -/
def S1OptRel (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (r : Option eval.outcome.Outcome) (l : Option Outcome) : Prop :=
  OptOutcomeRep nodes cells r l

theorem s1_vs_one {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {vs : Slice Usize}
    {x : Value} (h : List.Forall₂ (ValueRep nodes cells) (vs.val.map (·.val)) [x]) :
    ∃ a, vs.val = [a] ∧ ValueRep nodes cells a.val x := by
  rcases hv : vs.val with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [hv] at h
  · exact ⟨a, rfl, h⟩

theorem s1_vs_two {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {vs : Slice Usize}
    {x y : Value} (h : List.Forall₂ (ValueRep nodes cells) (vs.val.map (·.val)) [x, y]) :
    ∃ a b, vs.val = [a, b] ∧ ValueRep nodes cells a.val x ∧ ValueRep nodes cells b.val y := by
  rcases hv : vs.val with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> simp [hv] at h
  · exact ⟨a, b, rfl, h.1, h.2⟩

theorem s1_ordered_range {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (a b : Usize) (x y : Value)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val a.val x)
    (hy : ValueRep ctx.program.exprs.nodes.val heap.cells.val b.val y) :
    eval.orders.ordered_range heap a b ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val r.val (Ir.orderedRange x y) ⦄ := by
  obtain ⟨_, hwe, hwf, _, hroom, hsm⟩ := henv
  have hroom' : heap.cells.val.length + 1 ≤ Usize.max := by unfold HeapRoom at hroom; omega
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  unfold eval.orders.ordered_range
  rw [ho]
  simp only [bind_ok]
  have key : ∀ (p q : Usize) (u v : Value), ValueRep ctx.program.exprs.nodes.val heap.cells.val p.val u →
      ValueRep ctx.program.exprs.nodes.val heap.cells.val q.val v →
      eval.heap.Heap.intern heap (.Range p q) ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val r.val (.range u v) ⦄ := by
    intro p q u v hp hq
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_range hwf hwe hroom' p q u v hp hq
    rw [hi]
    simp only [spec_ok]
    exact ⟨hint.1, hint.2.1, hint.2.2.2.1, s1_small_of_interned hsm hint (by simp [S1CellSmall]),
      hrep⟩
  cases o with
  | none =>
    have : opCmp x y = none := by cases hh : opCmp x y <;> simp_all [KdOptOrd]
    simpa [Ir.orderedRange, this] using key a b x y hx hy
  | some ord =>
    cases ord with
    | Less | Equal =>
      have : opCmp x y ≠ some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, this] using key a b x y hx hy
    | Greater =>
      have : opCmp x y = some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, this] using key b a y x hy hx

/-- What a pure function of the rules gives, with the growth of the heap. -/
def S1Gives (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (run : Result (Option eval.outcome.Outcome × eval.heap.Heap)) (l : Option Outcome) : Prop :=
  run ⦃ r heap' =>
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
    heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
    OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r l ⦄

theorem s1_range_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    S1Gives ctx heap (eval.lists.range_out heap vs) (Ir.rangeOut xs) := by
  unfold S1Gives eval.lists.range_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  by_cases h2 : Slice.len vs = 2#usize
  · have hl : vs.val.length = 2 := by
      have := congrArg UScalar.val h2
      simpa [Slice.len_val] using this
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen ▸ hl : xs.length = 2)
    obtain ⟨a, b, hab, ha, hb⟩ := s1_vs_two hvs
    simp only [h2, ↓reduceIte]
    have e0 : vs.val[0]? = some a := by simp [hab]
    have e1 : vs.val[1]? = some b := by simp [hab]
    have i0 : Slice.index_usize vs 0#usize = ok a := by simp [Slice.index_usize, e0]
    have i1 : Slice.index_usize vs 1#usize = ok b := by simp [Slice.index_usize, e1]
    rw [i0, i1]
    simp only [bind_ok]
    obtain ⟨i3, heap1, hr, hp⟩ := s1_spec_exists_pair (s1_ordered_range henv a b x y ha hb)
    rw [hr]
    simp only [bind_ok]
    refine (spec_ok _).2 ⟨hp.1, hp.2.1, by have := hp.2.2.1; omega, hp.2.2.2.1, ?_⟩
    simpa [Ir.rangeOut, OptOutcomeRep] using OutcomeRep.val hp.2.2.2.2
  · have hl : ¬ vs.val.length = 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    simp only [h2, ↓reduceIte, spec_ok]
    have : Ir.rangeOut xs = none := by
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [Ir.rangeOut] at hlen ⊢
      omega
    rw [this]
    exact ⟨List.prefix_refl _, henv.2.2.1, by omega, henv.2.2.2.2.2, trivial⟩

theorem s1_end_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (u : Bool) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    S1Gives ctx heap (do let o ← eval.lists.end_out heap u vs; ok (o, heap)) (Ir.endOut u xs) := by
  unfold S1Gives eval.lists.end_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  have hfin : ∀ (o : Option eval.outcome.Outcome) (l : Option Outcome),
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val o l →
      spec (ok (o, heap)) (uncurry' fun r heap' =>
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r l) := fun o l h =>
    (spec_ok _).2 ⟨List.prefix_refl _, henv.2.2.1, by omega, henv.2.2.2.2.2, h⟩
  by_cases h1 : Slice.len vs = 1#usize
  · have hl : vs.val.length = 1 := by
      have := congrArg UScalar.val h1
      simpa [Slice.len_val] using this
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen ▸ hl : xs.length = 1)
    obtain ⟨a, hab, ha⟩ := s1_vs_one hvs
    have e0 : vs.val[0]? = some a := by simp [hab]
    have i0 : Slice.index_usize vs 0#usize = ok a := by simp [Slice.index_usize, e0]
    simp only [h1, ↓reduceIte]
    rw [i0]
    simp only [bind_ok]
    cases ha with
    | @range _ lo' hi' lo hi hc hlo hhi =>
      rw [given_index_cell heap a _ hc]
      simp only [bind_ok]
      have e : Ir.endOut u [.range lo hi] = some (.val (if u = true then hi else lo)) := rfl
      rw [e]
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact hfin (some (.Val lo')) (some (.val lo)) (OutcomeRep.val hlo)
      · simp only [↓reduceIte, bind_ok]
        exact hfin (some (.Val hi')) (some (.val hi)) (OutcomeRep.val hhi)
    | _ =>
      rename_i hc
      rw [given_index_cell heap a _ ‹_›]
      simp only [bind_ok]
      simpa [Ir.endOut] using hfin none none trivial
  · have hl : ¬ vs.val.length = 1 := by
      intro h; apply h1; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    simp only [h1, ↓reduceIte, bind_ok]
    have : Ir.endOut u xs = none := by
      rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [Ir.endOut] at hlen ⊢
      · omega
    rw [this]
    exact hfin none none trivial

theorem s1_member_core {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hwe : WfExprs ctx.program.exprs.nodes.val)
    (hroom' : heap.cells.val.length + 1 ≤ Usize.max) (hsm : CellsSmall heap)
    (a lo' hi' : Usize) (x lo hi : Value)
    (ha : ValueRep ctx.program.exprs.nodes.val heap.cells.val a.val x)
    (hlo : ValueRep ctx.program.exprs.nodes.val heap.cells.val lo'.val lo)
    (hhi : ValueRep ctx.program.exprs.nodes.val heap.cells.val hi'.val hi) :
    S1Gives ctx heap (do
      let o ← eval.orders.op_cmp heap lo' a
      let o1 ← eval.orders.op_cmp heap a hi'
      match o with
      | none => ok (none, heap)
      | some a =>
        match o1 with
        | none => ok (none, heap)
        | some b => do
          let b1 ←
            match a with
            | math.orders.Order.Less => ok false
            | math.orders.Order.Equal => ok false
            | math.orders.Order.Greater => ok true
          let holds ←
            if b1 = true then ok false
            else
              match b with
              | math.orders.Order.Less => ok true
              | math.orders.Order.Equal => ok false
              | math.orders.Order.Greater => ok false
          let (i3, heap1) ← eval.cells.value_bool heap holds
          ok (some (eval.outcome.Outcome.Val i3), heap1)) (Ir.memberOut [x, .range lo hi]) := by
  unfold S1Gives
  have hnone : ∀ (l : Option Outcome), l = none →
      spec (ok ((none : Option eval.outcome.Outcome), heap)) (uncurry' fun r heap' =>
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r l) := by
    intro l hl; subst hl
    exact (spec_ok _).2 ⟨List.prefix_refl _, hwf, by omega, hsm, trivial⟩
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap lo' a lo x _ hlo ha)
  obtain ⟨o1, ho1, hoo1⟩ := s1_spec_exists (s1_op_cmp_spec heap a hi' x hi _ ha hhi)
  rw [ho, ho1]
  simp only [bind_ok]
  cases o with
  | none =>
    have : opCmp lo x = none := by cases hh : opCmp lo x <;> simp_all [KdOptOrd]
    simpa [Ir.memberOut, this] using hnone none rfl
  | some pa =>
    cases o1 with
    | none =>
      have : opCmp x hi = none := by cases hh : opCmp x hi <;> simp_all [KdOptOrd]
      cases hh : opCmp lo x <;> simpa [Ir.memberOut, this, hh] using hnone none rfl
    | some pb =>
      obtain ⟨qa, hqa, hra⟩ : ∃ qa, opCmp lo x = some qa ∧ OrderingRep pa qa := by
        cases hh : opCmp lo x <;> simp_all [KdOptOrd]
      obtain ⟨qb, hqb, hrb⟩ : ∃ qb, opCmp x hi = some qb ∧ OrderingRep pb qb := by
        cases hh : opCmp x hi <;> simp_all [KdOptOrd]
      have hval : ∀ (hv : Bool), ∃ bv heap1, eval.cells.value_bool heap hv = ok (bv, heap1) ∧
          HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1.cells.val ∧
          heap1.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap1 ∧
          ValueRep ctx.program.exprs.nodes.val heap1.cells.val bv.val (.bool hv) := by
        intro hv
        obtain ⟨bv, heap1, h1, hint, hrep⟩ := s1_value_bool hwf hwe hroom' hv
        exact ⟨bv, heap1, h1, hint.1, hint.2.1, by have := hint.2.2.2.1; omega,
          s1_small_of_interned hsm hint (by simp [S1CellSmall]), hrep⟩
      obtain ⟨bvT, heapT, hT1, hT2, hT3, hT4, hT5, hT6⟩ := hval true
      obtain ⟨bvF, heapF, hF1, hF2, hF3, hF4, hF5, hF6⟩ := hval false
      cases pa <;> cases pb <;> cases qa <;> cases qb <;>
        first
        | (simp [OrderingRep] at hra; done)
        | (simp [OrderingRep] at hrb; done)
        | (simp [Ir.memberOut, hqa, hqb, hT1, hF1]
           first
           | exact ⟨hT2, hT3, hT4, hT5, OutcomeRep.val hT6⟩
           | exact ⟨hF2, hF3, hF4, hF5, OutcomeRep.val hF6⟩)

theorem s1_member_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    S1Gives ctx heap (eval.lists.member_out heap vs) (Ir.memberOut xs) := by
  unfold eval.lists.member_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  obtain ⟨_, hwe, hwf, _, hroom, hsm⟩ := henv
  have hroom' : heap.cells.val.length + 1 ≤ Usize.max := by unfold HeapRoom at hroom; omega
  have hnone : ∀ (l : Option Outcome), l = none → S1Gives ctx heap (ok (none, heap)) l := by
    intro l hl; subst hl
    exact (spec_ok _).2 ⟨List.prefix_refl _, hwf, by omega, hsm, trivial⟩
  by_cases h2 : Slice.len vs = 2#usize
  · have hl : vs.val.length = 2 := by
      have := congrArg UScalar.val h2
      simpa [Slice.len_val] using this
    obtain ⟨x, r, rfl⟩ := List.length_eq_two.mp (hlen ▸ hl : xs.length = 2)
    obtain ⟨a, b, hab, ha, hb⟩ := s1_vs_two hvs
    have e1 : vs.val[1]? = some b := by simp [hab]
    have i1 : Slice.index_usize vs 1#usize = ok b := by simp [Slice.index_usize, e1]
    have e0 : vs.val[0]? = some a := by simp [hab]
    have i0 : Slice.index_usize vs 0#usize = ok a := by simp [Slice.index_usize, e0]
    simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [i1]
    simp only [bind_ok]
    cases hb with
    | @range _ lo' hi' lo hi hc hlo hhi =>
      rw [given_index_cell heap b _ hc]
      simp only [bind_ok]
      rw [i0]
      simp only [bind_ok]
      exact s1_member_core hwf hwe hroom' hsm a lo' hi' x lo hi ha hlo hhi
    | _ =>
      rw [given_index_cell heap b _ ‹_›]
      simp only [bind_ok]
      simpa [Ir.memberOut] using hnone none rfl
  · have hl : ¬ vs.val.length = 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    simp only [h2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    have : Ir.memberOut xs = none := by
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [Ir.memberOut] at hlen ⊢
      omega
    exact hnone _ this

/-- What the strict operators of ranges do with the values of their operands. -/
def S1FinishK (heap : eval.heap.Heap) (kind : eval.steps.StrictKind) (vs : alloc.vec.Vec Usize) :
    Result (Option eval.outcome.Outcome × eval.heap.Heap) :=
  match kind with
  | .Range => eval.lists.range_out heap (alloc.vec.Vec.deref vs)
  | .Lower => do
    let out ← eval.lists.end_out heap false (alloc.vec.Vec.deref vs)
    ok (out, heap)
  | .Upper => do
    let out ← eval.lists.end_out heap true (alloc.vec.Vec.deref vs)
    ok (out, heap)
  | .Member => eval.lists.member_out heap (alloc.vec.Vec.deref vs)

theorem s1_strict_exec (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (kind : eval.steps.StrictKind) (es : Slice Usize)
    (reads : alloc.vec.Vec eval.outcome.Place)
    (hreads : eval.reads.places_of place.frame es = ok reads) :
    eval.steps.step_strict heap memo place kind es =
      S1Phase memo reads heap (S1FinishK heap kind) := by
  unfold eval.steps.step_strict S1Phase
  rw [hreads]
  simp only [bind_ok]
  congr 1
  funext g'
  cases g' with
  | Got os =>
    dsimp only
    congr 1
    funext s2
    cases s2 with
    | Values vs =>
      dsimp only
      cases kind <;> simp [S1FinishK]
      all_goals rfl
    | Violation o => rfl
  | Need p => rfl

theorem s1_hfin_of_gives {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (f : List Value → Option Outcome)
    (finish : alloc.vec.Vec Usize → Result (Option eval.outcome.Outcome × eval.heap.Heap))
    (hg : ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs →
      S1Gives ctx heap (finish vs) (f xs)) :
    ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs →
      (∀ o heap', finish vs = ok (some o, heap') →
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        ∃ o', f xs = some o' ∧ OutcomeRep ctx.program.exprs.nodes.val heap'.cells.val o o') ∧
      (∀ o', f xs = some o' → ∃ o heap', finish vs = ok (some o, heap') ∧
        OutcomeRep ctx.program.exprs.nodes.val heap'.cells.val o o') := by
  intro vs xs hvs
  obtain ⟨r, heap1, hr, hp1, hp2, hp3, hp4, hp5⟩ := s1_spec_exists_pair (hg vs xs hvs)
  refine ⟨?_, ?_⟩
  · intro o heap' hfv
    rw [hr] at hfv
    have h' := s1_ok_inj hfv
    injection h' with h1 h2
    subst h2
    cases h1
    cases hf : f xs with
    | none => simp [hf, OptOutcomeRep] at hp5
    | some o' =>
      rw [hf] at hp5
      exact ⟨hp1, hp2, hp3, hp4, o', rfl, hp5⟩
  · intro o' hf
    rw [hf] at hp5
    cases r with
    | none => simp [OptOutcomeRep] at hp5
    | some o => exact ⟨o, heap1, hr, hp5⟩

theorem s1_two_ids (a b : Usize) : eval.copies.two_ids a b ⦃ r => r.val = [a, b] ⦄ := by
  unfold eval.copies.two_ids
  step*

theorem s1_penv {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (henv : StepEnv ctx heap c L memo es) :
    PureEnv ctx heap c :=
  ⟨henv.1.1, henv.2.1.1, henv.2.1.2.2.1, henv.2.2.2.1, henv.2.2.2.2.2.2.2.1,
    s1_env_small henv⟩

/-- The rules of the strict operators of ranges. -/
theorem s1_strict_rule {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    (henv : StepEnv ctx heap c L memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (kind : eval.steps.StrictKind) (v : alloc.vec.Vec Usize) (xs : List Expr)
    (hexp : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
      v.val xs)
    {π : Place}
    (f : List Value → Option Outcome)
    (hnode : eval.steps.step ctx heap memo place =
      eval.steps.step_strict heap memo place kind (alloc.vec.Vec.deref v))
    (hg : ∀ (vs : alloc.vec.Vec Usize) (ys : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) ys →
      S1Gives ctx heap (S1FinishK heap kind vs) (f ys))
    (hrule : ∀ M os o, Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os → strict os f = some o →
      Step c M π (xs.map fun e => (⟨Φ, e⟩ : Place)) o)
    (hinv : ∀ M rs' o', Step c M π rs' o' →
      ∃ os, rs' = (xs.map fun e => (⟨Φ, e⟩ : Place)) ∧ Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os ∧
        strict os f = some o') :
    S1Body ctx heap c memo es place π := by
  obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (s1_places_of place.frame (alloc.vec.Vec.deref v))
  rw [s1_deref_val] at hrl
  have hps := s1_places_rep hfr hexp
  exact s1_stepAt_phase henv reads (by rw [hrl]; exact hps) f (S1FinishK heap kind)
    (by rw [hnode]; exact s1_strict_exec heap memo place kind _ reads hreads)
    (s1_hfin_of_gives f (S1FinishK heap kind) hg) hrule hinv

theorem s1_vals_of {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {vs : alloc.vec.Vec Usize} {ys : List Value}
    (h : List.Forall₂ (ValueRep nodes cells) (ids vs) ys) :
    ValuesRep nodes cells (alloc.vec.Vec.deref vs) ys := by
  simpa [ValuesRep, s1_deref_val, ids] using h

/-- The rule of `range`, `lower`, `upper` and `member`. -/
theorem StepRefines.strictOps_proof : StepRefines.strictOps := by
  rintro ctx heap c L memo es place π henv hπ hfam - - -
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  have penv := s1_penv henv
  cases e with
  | range x y =>
    cases hex with
    | @range _ a b _ _ hn hx hy =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_two_ids a b)
      refine s1_strict_rule henv hfr .Range v [x, y] (by rw [hvl]; exact .cons hx (.cons hy .nil))
        rangeOut ?_ (fun vs ys hvs => s1_range_out penv (alloc.vec.Vec.deref vs) ys (s1_vals_of hvs))
        (fun M os o hg ho => Step.range hg ho) (by
          intro M rs' o' hs
          cases hs with
          | range h ho => exact ⟨_, rfl, h, ho⟩)
      unfold eval.steps.step
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | lower x =>
    cases hex with
    | @lower _ a _ hn hx =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_id a)
      refine s1_strict_rule henv hfr .Lower v [x] (by rw [hvl]; exact .cons hx .nil)
        (endOut false) ?_ (fun vs ys hvs => s1_end_out penv false (alloc.vec.Vec.deref vs) ys
          (s1_vals_of hvs))
        (fun M os o hg ho => Step.lower hg ho) (by
          intro M rs' o' hs
          cases hs with
          | lower h ho => exact ⟨_, rfl, h, ho⟩)
      unfold eval.steps.step
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | upper x =>
    cases hex with
    | @upper _ a _ hn hx =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_id a)
      refine s1_strict_rule henv hfr .Upper v [x] (by rw [hvl]; exact .cons hx .nil)
        (endOut true) ?_ (fun vs ys hvs => s1_end_out penv true (alloc.vec.Vec.deref vs) ys
          (s1_vals_of hvs))
        (fun M os o hg ho => Step.upper hg ho) (by
          intro M rs' o' hs
          cases hs with
          | upper h ho => exact ⟨_, rfl, h, ho⟩)
      unfold eval.steps.step
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | member x r =>
    cases hex with
    | @member _ a b _ _ hn hx hy =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_two_ids a b)
      refine s1_strict_rule henv hfr .Member v [x, r] (by rw [hvl]; exact .cons hx (.cons hy .nil))
        memberOut ?_ (fun vs ys hvs => s1_member_out penv (alloc.vec.Vec.deref vs) ys
          (s1_vals_of hvs))
        (fun M os o hg ho => Step.member hg ho) (by
          intro M rs' o' hs
          cases hs with
          | member h ho => exact ⟨_, rfl, h, ho⟩)
      unfold eval.steps.step
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.strictOps])

end Lemma.Link
