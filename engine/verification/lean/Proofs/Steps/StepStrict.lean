module
public import Proofs.Steps.StepViolate
public import Proofs.CommonRust

/-! `range_out`, `end_out`, `member_out` with the growth of the heap, and the rule of
`range`, `lower`, `upper` and `member` (`StepRefines.strictOps`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_vs_one {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {x : Value} (h : List.Forall₂ (ValueRep nodes heap) (vs.val.map (·.val)) [x]) :
    ∃ a, vs.val = [a] ∧ ValueRep nodes heap a.val x := by
  rcases hv : vs.val with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [hv] at h
  · exact ⟨a, rfl, h⟩

theorem s1_ordered_range {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (a b : Usize) (x y : Value)
    (hx : ValueRep ctx.program.exprs.nodes.val heap a.val x)
    (hy : ValueRep ctx.program.exprs.nodes.val heap b.val y) :
    eval.orders.ordered_range heap a b ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap' r.val (Ir.orderedRange x y) ⦄ := by
  obtain ⟨_, _, hwf, _, hroom, hsm, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  unfold eval.orders.ordered_range
  rw [ho]
  simp only [bind_ok]
  have key : ∀ (p q : Usize) (u v : Value), ValueRep ctx.program.exprs.nodes.val heap p.val u →
      ValueRep ctx.program.exprs.nodes.val heap q.val v →
      eval.heap.Heap.intern heap (.Range p q) ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap' r.val (.range u v) ⦄ := by
    intro p q u v hp hq
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_range hwf hroom' p q u v hp hq
    rw [hi]
    simp only [spec_ok]
    exact ⟨hint.1, hint.2.1, hint.2.2.2.1, s1_small_of_interned hsm hint trivial,
      hrep⟩
  cases o with
  | none =>
    have : opCmp x y = none := by cases hh : opCmp x y <;> simp_all [KdOptOrd]
    simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key a b x y hx hy
  | some ord =>
    cases ord with
    | Less | Equal =>
      have : opCmp x y ≠ some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key a b x y hx hy
    | Greater =>
      have : opCmp x y = some .gt := by
        cases hh : opCmp x y <;> simp_all [KdOptOrd]
        rename_i p; cases p <;> simp_all [OrderingRep]
      simpa [Ir.orderedRange, eval.orders.endpoints, uncurry, this] using key b a y x hy hx

/-- What a pure function of the rules gives, with the growth of the heap. -/
def S1Gives (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (run : Result (Option eval.outcome.Outcome × eval.heap.Heap)) (l : Option Outcome) : Prop :=
  run ⦃ r heap' =>
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
    OptOutcomeRep ctx.program.exprs.nodes.val heap' r l ⦄

theorem s1_range_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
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
    exact ⟨HeapSpec.heapExtends_refl _, henv.2.2.1, by omega, henv.2.2.2.2.2.1, trivial⟩

theorem s1_end_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (u : Bool) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    S1Gives ctx heap (do let o ← eval.lists.end_out heap u vs; ok (o, heap)) (Ir.endOut u xs) := by
  unfold S1Gives eval.lists.end_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  have hfin : ∀ (o : Option eval.outcome.Outcome) (l : Option Outcome),
      OptOutcomeRep ctx.program.exprs.nodes.val heap o l →
      spec (ok (o, heap)) (uncurry' fun r heap' =>
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        OptOutcomeRep ctx.program.exprs.nodes.val heap' r l) := fun o l h =>
    (spec_ok _).2 ⟨HeapSpec.heapExtends_refl _, henv.2.2.1, by omega, henv.2.2.2.2.2.1, h⟩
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

private theorem compared_as {o : Option math.orders.Order} {a : Option Ordering}
    (h : KdOptOrd o a) : a = o.map kdToOrd := by
  cases o <;> cases a <;> simp [KdOptOrd,kd_orderingRep_iff] at *
  exact h.symm

private def included : Option math.orders.Order → Option math.orders.Order → Option Bool
  | some a, some b => some (kdToOrd a != .gt && kdToOrd b == .lt)
  | _, _ => none

/-- Membership reads both endpoints, even if comparison with the first
endpoint was undefined. All arithmetic inherits the caller's prior events. -/
theorem membership_checked {heap : eval.heap.Heap} {nodes : List ir.program.Node}
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep nodes heap vs xs) :
    ∃ holds events, ArithmeticCall (fun slot s => eval.lists.try_membership slot s heap vs) holds events ∧
      Ir.memberOut xs = holds.map (fun b => .val (.bool b)) := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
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
    cases hb with
    | @range _ lo' hi' lo hi hc hlo hhi =>
      obtain ⟨o,_,first,left⟩ := s1_op_cmp_checked _ _ _ _ _ _ hlo ha
      obtain ⟨p,_,second,right⟩ := s1_op_cmp_checked _ _ _ _ _ _ ha hhi
      refine ⟨included o p,_,⟨first.writes.append second.writes,?_⟩,?_⟩
      · intro M trace slot state prior fresh live
        rw [← List.append_assoc]
        simp only [eval.lists.try_membership,h2,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
          i1,given_index_cell heap b _ hc,bind_ok,i0]
        apply (first.call fresh live).thenCall
        · intro t call here
          simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          apply (second.call fresh here).map
          · intro u success
            simp only [success,uncurry,bind_ok]
            rcases o with _ | (_ | _ | _) <;> rcases p with _ | (_ | _ | _) <;> simp [included,kdToOrd]
          · intro u reason failure
            simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        · intro t reason failure
          simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [Ir.memberOut,compared_as left,compared_as right]
        cases o <;> cases p <;> rfl
    | _ =>
      refine ⟨none,[],.pure ?_,rfl⟩
      intros
      simp only [eval.lists.try_membership,h2,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
        i1,given_index_cell heap b _ ‹_›,bind_ok]
  · have hl : ¬ vs.val.length = 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    refine ⟨none,[],.pure (by intros; simp [eval.lists.try_membership,h2]),?_⟩
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [Ir.memberOut] at hlen ⊢
    omega

theorem s1_member_out {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    S1Gives ctx heap (eval.lists.member_out heap vs) (Ir.memberOut xs) := by
  obtain ⟨holds,_,checked,meaning⟩ := membership_checked hvs
  have call := checked.direct
  obtain ⟨_, _, hwf, _, hroom, hsm, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  simp only [eval.lists.member_out,call,uncurry,bind_ok,meaning]
  cases holds with
  | none => exact (spec_ok _).2 ⟨HeapSpec.heapExtends_refl _, hwf, by omega, hsm, trivial⟩
  | some hv =>
    obtain ⟨bv, heap1, h1, hint, hrep⟩ := s1_value_bool hwf hroom' hv
    simp only [h1,uncurry,bind_ok,S1Gives,spec_ok,uncurry']
    exact ⟨hint.1,hint.2.1,by have := hint.2.2.2.1; omega,
      s1_small_of_interned hsm hint trivial, OutcomeRep.val hrep⟩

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
      S1Phase memo reads heap (fun h => S1FinishK h kind) := by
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
    obtain ⟨s2, h0⟩ := s2
    cases s2 with
    | Values vs =>
      cases kind <;> simp [S1FinishK]
      all_goals rfl
    | Violation o => rfl
  | Need p => rfl

theorem s1_hfin_of_gives {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (f : List Value → Option Outcome)
    (finish : alloc.vec.Vec Usize → Result (Option eval.outcome.Outcome × eval.heap.Heap))
    (hg : ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs →
      S1Gives ctx heap (finish vs) (f xs)) :
    ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs →
      (∀ o heap', finish vs = ok (some o, heap') →
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        ∃ o', f xs = some o' ∧ OutcomeRep ctx.program.exprs.nodes.val heap' o o') ∧
      (∀ o', f xs = some o' → ∃ o heap', finish vs = ok (some o, heap') ∧
        OutcomeRep ctx.program.exprs.nodes.val heap' o o') := by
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

/-- The rules of the strict operators of ranges. -/
theorem s1_strict_rule {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    (henv : StepEnv ctx heap c memo es)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (kind : eval.steps.StrictKind) (v : alloc.vec.Vec Usize) (xs : List Expr)
    (hexp : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
      v.val xs)
    {π : Place}
    (f : List Value → Option Outcome)
    (hnode : eval.steps.step ctx heap memo place 0#usize =
      eval.steps.step_strict heap memo place kind (alloc.vec.Vec.deref v))
    (hg : ∀ (vs : alloc.vec.Vec Usize) (ys : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) ys →
      S1Gives ctx heap (S1FinishK heap kind vs) (f ys))
    (hrule : ∀ M os o, Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os → strict os f = some o →
      Step c M π (xs.map fun e => (⟨Φ, e⟩ : Place)) o)
    (hinv : ∀ M rs' o', Step c M π rs' o' →
      ∃ os, rs' = (xs.map fun e => (⟨Φ, e⟩ : Place)) ∧ Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os ∧
        strict os f = some o') :
    S1Body ctx heap c memo es place π := by
  obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (Lemma.Link.Lists.places_of_spec place.frame (alloc.vec.Vec.deref v))
  rw [Lemma.Proofs.deref_val] at hrl
  have hps := s1_places_rep hfr hexp
  exact s1_stepAt_phase henv reads (by rw [hrl]; exact hps) f (fun h => S1FinishK h kind)
    (by rw [hnode]; exact s1_strict_exec heap memo place kind _ reads hreads)
    (fun vs ys hvs _ => s1_hfin_of_gives f (S1FinishK heap kind) hg vs ys hvs) hrule hinv

theorem s1_vals_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : alloc.vec.Vec Usize} {ys : List Value}
    (h : List.Forall₂ (ValueRep nodes heap) (ids vs) ys) :
    ValuesRep nodes heap (alloc.vec.Vec.deref vs) ys := by
  simpa [ValuesRep, Lemma.Proofs.deref_val, ids] using h

/-- The rule of `range`, `lower`, `upper` and `member`. -/
theorem StepRefines.strictOps_proof : StepRefines.strictOps := by
  rintro ctx heap c memo es place π henv hπ hfam - - -
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  have penv := Lemma.Link.Lists.pureEnv_self' henv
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
      unfold eval.steps.step eval.steps.step_with_reads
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
      unfold eval.steps.step eval.steps.step_with_reads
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
      unfold eval.steps.step eval.steps.step_with_reads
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
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.strictOps])

end Lemma.Link
