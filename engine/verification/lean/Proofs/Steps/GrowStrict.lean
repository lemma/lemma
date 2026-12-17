module
public import Proofs.Steps.GrowPhase
public import Proofs.Steps.StepStrict
public import Proofs.Steps.StepViolate

/-! The cells of `range`, `lower`, `upper`, `member` (`StepRefinesGrow.strictOps`) and
`violate` (`StepRefinesGrow.violate`), relative to the objects of their outcome.

After the phase (`f1_phase_grow`): `range_out` interns the range (`ordered_range`), `end_out`
interns nothing, `member_out` interns the boolean (`value_bool`), and `violate` raises its
requirement (`raise`, `s1_raise_grow`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)

theorem s1Phase_eq_f1Phase (memo : eval.outcome.Memo) (reads : alloc.vec.Vec eval.outcome.Place)
    (heap : eval.heap.Heap)
    (finish : eval.heap.Heap → alloc.vec.Vec Usize →
      Result (Option eval.outcome.Outcome × eval.heap.Heap)) :
    S1Phase memo reads heap finish = F1Phase memo reads heap finish := rfl

/-- `ordered_range` interns the range of the two ends in order. -/
theorem ordered_range_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom' : heap.cells.val.length + 2 ≤ Usize.max) (a b : Usize) (x y : Value)
    (hx : ValueRep ctx.program.exprs.nodes.val heap a.val x)
    (hy : ValueRep ctx.program.exprs.nodes.val heap b.val y) :
    eval.orders.ordered_range heap a b ⦃ _ heap' => ∀ S : List SObj,
      SObj.val (Ir.orderedRange x y) ∈ S → Grow ctx.program.exprs.nodes.val S 0 heap heap' ⦄ := by
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  unfold eval.orders.ordered_range
  rw [ho]
  simp only [bind_ok]
  have key : ∀ (p q : Usize) (u v : Value), ValueRep ctx.program.exprs.nodes.val heap p.val u →
      ValueRep ctx.program.exprs.nodes.val heap q.val v →
      eval.heap.Heap.intern heap (.Range p q) ⦃ _ heap' => ∀ S : List SObj,
        SObj.val (.range u v) ∈ S → Grow ctx.program.exprs.nodes.val S 0 heap heap' ⦄ := by
    intro p q u v hp hq
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_range hwf hroom' p q u v hp hq
    rw [hi]
    simp only [spec_ok]
    exact fun S hS => grow_of_interned hint (o := .val (.range u v)) hrep hS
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

/-- `range_out` interns the range of its operands, if it is one. -/
theorem range_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {Φ : Frame}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.range_out heap vs ⦃ r => ∀ S : List SObj, (∀ x ∈ optObjs c Φ (Ir.rangeOut xs), x ∈ S) →
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.lists.range_out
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
    obtain ⟨i3, heap1, hr, hp⟩ := s1_spec_exists_pair (ordered_range_grow hwf hroom a b x y ha hb)
    rw [hr]
    simp only [bind_ok]
    exact (spec_ok _).2 fun S hS => hp S (hS _ (by simp [Ir.rangeOut, optObjs, outObjs, operandObjs]))
  · simp only [h2, ↓reduceIte, spec_ok]
    exact fun S _ => grow_refl _ _ _

/-- The membership of a value in a range: the boolean, if the ends compare. -/
theorem member_core_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {Φ : Frame}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom' : heap.cells.val.length + 2 ≤ Usize.max)
    (a lo' hi' : Usize) (x lo hi : Value)
    (ha : ValueRep ctx.program.exprs.nodes.val heap a.val x)
    (hlo : ValueRep ctx.program.exprs.nodes.val heap lo'.val lo)
    (hhi : ValueRep ctx.program.exprs.nodes.val heap hi'.val hi) :
    (do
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
          ok (some (eval.outcome.Outcome.Val i3), heap1)) ⦃ r => ∀ S : List SObj,
      (∀ y ∈ optObjs c Φ (Ir.memberOut [x, .range lo hi]), y ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hnone : ok ((none : Option eval.outcome.Outcome), heap) ⦃ r => ∀ S : List SObj,
      (∀ y ∈ optObjs c Φ (Ir.memberOut [x, .range lo hi]), y ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap lo' a lo x _ hlo ha)
  obtain ⟨o1, ho1, hoo1⟩ := s1_spec_exists (s1_op_cmp_spec heap a hi' x hi _ ha hhi)
  rw [ho, ho1]
  simp only [bind_ok]
  obtain ⟨bvT, heapT, hT1, hTi, hT6⟩ := s1_value_bool hwf hroom' true
  obtain ⟨bvF, heapF, hF1, hFi, hF6⟩ := s1_value_bool hwf hroom' false
  cases o with
  | none =>
    have : opCmp lo x = none := by cases hh : opCmp lo x <;> simp_all [KdOptOrd]
    simpa [Ir.memberOut, this] using hnone
  | some pa =>
    cases o1 with
    | none =>
      have : opCmp x hi = none := by cases hh : opCmp x hi <;> simp_all [KdOptOrd]
      cases hh : opCmp lo x <;> simpa [Ir.memberOut, this, hh] using hnone
    | some pb =>
      obtain ⟨qa, hqa, hra⟩ : ∃ qa, opCmp lo x = some qa ∧ OrderingRep pa qa := by
        cases hh : opCmp lo x <;> simp_all [KdOptOrd]
      obtain ⟨qb, hqb, hrb⟩ : ∃ qb, opCmp x hi = some qb ∧ OrderingRep pb qb := by
        cases hh : opCmp x hi <;> simp_all [KdOptOrd]
      cases pa <;> cases pb <;> cases qa <;> cases qb <;>
        first
        | (simp [OrderingRep] at hra; done)
        | (simp [OrderingRep] at hrb; done)
        | (simp [Ir.memberOut, hqa, hqb, hT1, hF1, optObjs, outObjs, operandObjs]
           first
           | exact fun S hS => grow_of_interned hTi (o := .val (.bool true)) hT6 hS
           | exact fun S hS => grow_of_interned hFi (o := .val (.bool false)) hF6 hS)

/-- `member_out` interns the boolean of the membership, if there is one. -/
theorem member_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {Φ : Frame}
    (henv : PureEnv ctx heap c) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.member_out heap vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (Ir.memberOut xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  unfold eval.lists.member_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  obtain ⟨_, _, hwf, _, hroom, -, -⟩ := henv
  have hroom' : heap.cells.val.length + 2 ≤ Usize.max := by have := hroom.slack; omega
  have hnone : ok ((none : Option eval.outcome.Outcome), heap) ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (Ir.memberOut xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _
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
      exact member_core_grow hwf hroom' a lo' hi' x lo hi ha hlo hhi
    | _ =>
      rw [given_index_cell heap b _ ‹_›]
      simp only [bind_ok]
      exact hnone
  · simp only [h2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    exact hnone

/-- The finish of a strict operator of ranges adds no cell besides the objects of its outcome. -/
theorem strict_finish_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {Φ : Frame}
    (henv : PureEnv ctx heap c) (kind : eval.steps.StrictKind) (f : List Value → Option Outcome)
    (hf : f = match kind with
      | .Range => Ir.rangeOut | .Lower => Ir.endOut false | .Upper => Ir.endOut true
      | .Member => Ir.memberOut)
    (vs : alloc.vec.Vec Usize) (xs : List Value)
    (hvs : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs) :
    ∀ r heap', S1FinishK heap kind vs = ok (r, heap') → ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (f xs), x ∈ S) → Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  subst hf
  cases kind with
  | Range =>
    obtain ⟨_, _, hwf, _, hroom, -, -⟩ := henv
    exact grow_of_spec (range_out_grow hwf (by have := hroom.slack; omega) _ xs
      (s1_vals_of hvs))
  | Member => exact grow_of_spec (member_out_grow henv _ xs (s1_vals_of hvs))
  | Lower =>
    intro r heap' hr S _
    exact grow_of_same (gv_bind_keep hr)
  | Upper =>
    intro r heap' hr S _
    exact grow_of_same (gv_bind_keep hr)

/-- **`StepRefinesGrow.strictOps`**: `range`, `lower`, `upper` and `member` add no cell besides the
objects of their outcome. -/
theorem stepGrow_strictOps : StepRefinesGrow.strictOps := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - - - s heap' hstep S hS
  have penv := s1_penv henv
  have key : ∀ (kind : eval.steps.StrictKind) (v : alloc.vec.Vec Usize) (xs : List Expr)
      (f : List Value → Option Outcome),
      f = (match kind with
        | .Range => Ir.rangeOut | .Lower => Ir.endOut false | .Upper => Ir.endOut true
        | .Member => Ir.memberOut) →
      List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep ctx.program.exprs.nodes.val x.val e)
        v.val xs →
      eval.steps.step ctx heap memo place 0#usize =
        eval.steps.step_strict heap memo place kind (alloc.vec.Vec.deref v) →
      (∀ M os o, Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os → strict os f = some o →
        Step c M ⟨Φ, e⟩ (xs.map fun e => (⟨Φ, e⟩ : Place)) o) →
      Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
    intro kind v xs f hf hexp hnode hrule
    obtain ⟨reads, hreads, hrl⟩ := s1_spec_exists (s1_places_of place.frame (alloc.vec.Vec.deref v))
    rw [s1_deref_val] at hrl
    have hps := s1_places_rep hfr hexp
    exact f1_phase_grow henv reads (by rw [hrl]; exact hps) (fun _ => True) f (fun _ _ _ _ => trivial)
      (fun h => S1FinishK h kind)
      (by rw [hnode, s1_strict_exec heap memo place kind _ reads hreads]; rfl)
      (fun vs ys hvs _ => strict_finish_grow penv kind f hf vs ys hvs) hrule s heap' hstep S hS
  cases e with
  | range x y =>
    cases hex with
    | @range _ a b _ _ hn hx hy =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_two_ids a b)
      refine key .Range v [x, y] rangeOut rfl (by rw [hvl]; exact .cons hx (.cons hy .nil)) ?_
        (fun M os o hg ho => Step.range hg ho)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | lower x =>
    cases hex with
    | @lower _ a _ hn hx =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_id a)
      refine key .Lower v [x] (endOut false) rfl (by rw [hvl]; exact .cons hx .nil) ?_
        (fun M os o hg ho => Step.lower hg ho)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | upper x =>
    cases hex with
    | @upper _ a _ hn hx =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_one_id a)
      refine key .Upper v [x] (endOut true) rfl (by rw [hvl]; exact .cons hx .nil) ?_
        (fun M os o hg ho => Step.upper hg ho)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | member x r =>
    cases hex with
    | @member _ a b _ _ hn hx hy =>
      obtain ⟨v, hv, hvl⟩ := s1_spec_exists (s1_two_ids a b)
      refine key .Member v [x, r] memberOut rfl (by rw [hvl]; exact .cons hx (.cons hy .nil)) ?_
        (fun M os o hg ho => Step.member hg ho)
      unfold eval.steps.step eval.steps.step_with_reads
      rw [s1_node_index ctx place _ hn]
      simp only [bind_ok]
      rw [hv]
      simp only [bind_ok]
  | _ => exact absurd hfam (by simp [Fam.strictOps])

/-- **`StepRefinesGrow.violate`**: `violate` adds no cell besides the objects of its raise, or of
the violation of its operands. -/
theorem stepGrow_violate : StepRefinesGrow.violate := by
  rintro ctx heap c L memo es place ⟨Φ, e⟩ henv ⟨hfr, hex⟩ hfam - - - s heap' hstep S hS
  cases e with
  | violate gl xs ty =>
    obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
    have hp : ProgramRep ctx.program c.prog := henv.1.1
    have hT : TablesRep ctx.program ctx.annotations ctx.tables := henv.2.1.2.2.2.2
    have hroom : heap.cells.val.length + 4 ≤ Usize.max := by
      have := henv.2.2.2.2.2.2.2.1; have := this.slack; omega
    cases hex with
    | @violate _ g v t _ _ _ hn hg he ht =>
      obtain ⟨reads, hreads, hrl⟩ :=
        s1_spec_exists (s1_places_of place.frame (alloc.vec.Vec.deref v))
      have hps := s1_places_rep hfr (l := v.val) (es := xs) (by
        simpa [ids, s1_forall₂_map_left] using he)
      rw [s1_deref_val] at hrl
      let finish : eval.heap.Heap → alloc.vec.Vec Usize →
          Result (Option eval.outcome.Outcome × eval.heap.Heap) :=
        fun h vs => do
          let (o, h1) ← eval.outcomes.raise ctx h place.frame (eval.heap.Requirement.Stated g vs)
          ok (some o, h1)
      refine f1_phase_grow henv reads (ps' := xs.map fun e => (⟨Φ, e⟩ : Place))
        (by rw [hrl]; exact hps) (fun _ => True) (fun vs => some (c.raise Φ (.stated gl vs)))
        (fun _ _ _ _ => trivial) finish ?_ ?_ ?_ s heap' hstep S hS
      · rw [s1_violate_node ctx heap memo place g v t hn, ← s1Phase_eq_f1Phase]
        unfold eval.steps.step_violate S1Phase
        rw [hreads]
        simp only [bind_ok, finish]
        simp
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
            show (do
                let (o, heap2) ← eval.outcomes.raise ctx h0 place.frame
                  (eval.heap.Requirement.Stated g vs)
                ok (eval.outcome.Stepped.Done reads o, heap2)) = _
            congr 1
            funext x
            obtain ⟨o1, h1⟩ := x
            simp
          | Violation o => rfl
        | Need p => rfl
      · intro vs xs' hvs _ r heap2 hr S' hS'
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.Stated g vs) (.stated gl xs') := ⟨hg, hvs⟩
        obtain ⟨o, heap3, hr3, hgrow⟩ := s1_spec_exists_pair
          (s1_raise_grow hp hT rfl hwf hwe hroom hfr hreq)
        simp only [finish] at hr
        rw [hr3] at hr
        simp only [bind_ok] at hr
        have h2 := congrArg Prod.snd (s1_ok_inj hr)
        simp only at h2
        subst h2
        exact hgrow S' fun x hx => hS' x (by simpa [optObjs, outObjs_raise] using hx)
      · intro M os o hgets ho
        exact Step.violate hgets ho
  | _ => exact absurd hfam (by simp [Fam.violate])

end Lemma.Link
