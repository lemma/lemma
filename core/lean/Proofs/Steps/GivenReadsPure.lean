module
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureOrders
public import Proofs.Steps.PureIntern
public import Proofs.Steps.GivenSpecs
public import Proofs.Math.LinkExact

/-! Package F2-C3: `range_out` with the growth of the heap (`GvRangeOut`), `fits` for a number of
a request (`GvFits`, `gvFitsWf_proof`) and `strict` for the readings of a supplied value, whose
environment (`GvPure`) has no room for the heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gvr_spec_exists_pair {α β : Type} {x : Result (α × β)} {p : α → β → Prop}
    (h : x ⦃ a b => p a b ⦄) : ∃ a b, x = ok (a, b) ∧ p a b := by
  obtain ⟨⟨a, b⟩, hr, hp⟩ := s1_spec_exists (p := uncurry' p) h
  exact ⟨a, b, hr, by simpa [uncurry'] using hp⟩

theorem gvr_vs_two {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {vs : Slice Usize}
    {x y : Value} (h : List.Forall₂ (ValueRep nodes cells) (vs.val.map (·.val)) [x, y]) :
    ∃ a b, vs.val = [a, b] ∧ ValueRep nodes cells a.val x ∧ ValueRep nodes cells b.val y := by
  rcases hv : vs.val with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> simp [hv] at h
  · exact ⟨a, b, rfl, h.1, h.2⟩

theorem gvFitsWf_proof : ∀ r : math.rationals.Rational, Rational.Wf r →
    ∃ b, math.rationals.fits r = .ok b ∧ (b = true ↔ Ir.Fits (Rational.toQ r)) :=
  fun _ h => rationals_fits_ok h

theorem gvFits_proof : GvFits := by
  intro r hr
  obtain ⟨b, hb, hiff⟩ := rationals_fits_ok hr.wf
  rw [hb]
  have : b = true := hiff.mpr hr.fits
  rw [this]

theorem gv_ordered_range {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : GvPure ctx heap c) (a b : Usize) (x y : Value)
    (hroom : heap.cells.val.length + 1 < Usize.max)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val a.val x)
    (hy : ValueRep ctx.program.exprs.nodes.val heap.cells.val b.val y) :
    eval.orders.ordered_range heap a b ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val r.val (Ir.orderedRange x y) ⦄ := by
  obtain ⟨_, hwe, hwf, _, hsm⟩ := henv
  have hroom' : heap.cells.val.length + 1 ≤ Usize.max := by omega
  obtain ⟨o, ho, hoo⟩ := s1_spec_exists (s1_op_cmp_spec heap a b x y _ hx hy)
  unfold eval.orders.ordered_range
  rw [ho]
  simp only [bind_ok]
  have key : ∀ (p q : Usize) (u v : Value),
      ValueRep ctx.program.exprs.nodes.val heap.cells.val p.val u →
      ValueRep ctx.program.exprs.nodes.val heap.cells.val q.val v →
      eval.heap.Heap.intern heap (.Range p q) ⦃ r heap' =>
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧ CellsSmall heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val r.val (.range u v) ⦄ := by
    intro p q u v hp hq
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_range hwf hwe hroom' p q u v hp hq
    rw [hi]
    simp only [spec_ok]
    exact ⟨hint.1, hint.2.1, hint.2.2.2.1, s1_small_of_interned hsm hint (by simp [S1CellSmall]), hrep⟩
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

theorem gvRangeOut_proof : GvRangeOut := by
  intro ctx heap c vs xs henv hvs hroom
  unfold GvGives eval.lists.range_out
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  by_cases h2 : Slice.len vs = 2#usize
  · have hl : vs.val.length = 2 := by
      have := congrArg UScalar.val h2
      simpa [Slice.len_val] using this
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen ▸ hl : xs.length = 2)
    obtain ⟨a, b, hab, ha, hb⟩ := gvr_vs_two hvs
    simp only [h2, ↓reduceIte]
    have e0 : vs.val[0]? = some a := by simp [hab]
    have e1 : vs.val[1]? = some b := by simp [hab]
    have i0 : Slice.index_usize vs 0#usize = ok a := by simp [Slice.index_usize, e0]
    have i1 : Slice.index_usize vs 1#usize = ok b := by simp [Slice.index_usize, e1]
    rw [i0, i1]
    simp only [bind_ok]
    obtain ⟨i3, heap1, hr, hp⟩ := gvr_spec_exists_pair (gv_ordered_range henv a b x y hroom ha hb)
    rw [hr]
    simp only [bind_ok]
    refine ⟨_, _, rfl, hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.1, ?_⟩
    simpa [Ir.rangeOut, OptOutcomeRep] using OutcomeRep.val hp.2.2.2.2
  · have hl : ¬ vs.val.length = 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h
    simp only [h2, ↓reduceIte]
    have : Ir.rangeOut xs = none := by
      rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [Ir.rangeOut] at hlen ⊢
      omega
    rw [this]
    exact ⟨_, _, rfl, List.prefix_refl _, by omega, henv.2.2.2.2, henv.2.2.1, trivial⟩

theorem gv_needed (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : GvPure ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.needed heap os = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Outcome.needed os') := by
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨all, hall, hsr⟩ := s1_spec_exists (s1_all_sources hwf os h)
  have hs := s1_sources_by_finality heap (alloc.vec.Vec.deref all) (s1_srcs_of (by
    rw [s1_deref_val]; exact s1_srcs_ids hsr)) true
  obtain ⟨out, hout, hp⟩ := s1_spec_exists hs
  have hids : List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (ids out)
      (Sources.needed (Sources.dedup (os'.flatMap Outcome.sources))) := by
    have := s1_srcs_ids hp
    simpa [Sources.needed, ids] using this
  have hv := s1_violation_of (nodes := ctx.program.exprs.nodes.val) (cells := heap.cells.val) out
    (ss := Sources.needed (Sources.dedup (os'.flatMap Outcome.sources)))
    (s1_srcs_of (by simpa [ids] using hids))
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists hv
  refine ⟨r, ?_, hrr⟩
  unfold eval.outcomes.needed
  simp only [hall, bind_ok]
  unfold eval.outcomes.sources_needed
  rw [hout]
  simp only [bind_ok]
  exact hr

theorem gv_strict (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome) (henv : GvPure ctx heap c)
    (h : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os') :
    ∃ r, eval.outcomes.strict heap os = .ok r ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val (some o) (Outcome.needed os') := by
  have henv' := henv
  obtain ⟨_, _, hwf, _⟩ := henv
  unfold eval.outcomes.strict
  obtain ⟨b, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
  rw [hbk]
  simp only [bind_ok]
  by_cases hbb : b = true
  · have hall : ∀ o ∈ os.val, S1IsVal o = true := hb.mp hbb
    simp only [hbb, ↓reduceIte]
    obtain ⟨values, hv, hvl⟩ := s1_spec_exists (s1_strict_loop os (alloc.vec.Vec.new Usize) 0#usize
      (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
    refine ⟨.Values values, by rw [hv]; simp only [bind_ok], ?_⟩
    obtain ⟨xs, hxs, hrep⟩ := s1_vals_rep h hall
    refine ⟨xs, hxs, ?_⟩
    have : ids values = (os.val.filterMap S1ValOf).map (·.val) := by
      simp [ids, hvl, alloc.vec.Vec.new]
    rw [this]
    exact hrep
  · have hnot : ¬ (∀ o ∈ os.val, S1IsVal o = true) := fun h' => hbb (hb.mpr h')
    have hnot' : ¬ os'.all Outcome.IsVal = true := fun h' => hnot ((s1_isval_rep h).mpr h')
    have hex : ∃ o ∈ os', ¬ Outcome.IsVal o = true := by
      by_contra hcon
      apply hnot'
      simpa using hcon
    obtain ⟨o, ho⟩ := s1_needed_some os' hex
    obtain ⟨r, hr, hrr⟩ := gv_needed ctx heap c os os' henv' h
    simp only [hbb, Bool.false_eq_true, ↓reduceIte]
    rw [hr]
    cases r with
    | none => simp [OptOutcomeRep, ho] at hrr
    | some o1 =>
      simp only [bind_ok]
      refine ⟨.Violation o1, rfl, hnot', hrr⟩

end Lemma.Link
