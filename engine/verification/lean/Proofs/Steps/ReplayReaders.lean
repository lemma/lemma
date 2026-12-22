module
public import Proofs.F1.OperandPair
public import Proofs.Steps.ReplayRun

/-! The readers of the heap and of the memo that `reads_elem` calls, as `Reads`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

variable {nodes : List ir.program.Node}

/-- One more step of an index below a bound decreases the distance to the bound. -/
theorem step_lt {i j : Usize} {n : Nat} (hi : i.val < n) (hj : i + 1#usize = ok j) :
    n - j.val < n - i.val := by
  have := (usize_add_eq_ok.mp hj).2
  have h1 : (1#usize).val = 1 := rfl
  omega

/-! ## Cells and arrays -/

theorem reads_rational (x : eval.heap.Number) (P : math.rationals.Rational → Prop) :
    Reads nodes (fun h => h.rational x) (fun h => h.rational x) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_rational hx H) P

theorem reads_frame_instance (f : Usize) (P : Usize → Prop) :
    Reads nodes (fun h => eval.cells.frame_instance h f) (fun h => eval.cells.frame_instance h f)
      P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_frame_instance hx H) P

theorem reads_frame_owner (f : Usize) (P : Option Usize → Prop) :
    Reads nodes (fun h => eval.cells.frame_owner h f) (fun h => eval.cells.frame_owner h f)
      P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_frame_owner hx H) P

theorem reads_instance_definition (i : Usize) (P : Usize → Prop) :
    Reads nodes (fun h => eval.cells.instance_definition h i)
      (fun h => eval.cells.instance_definition h i) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_instance_definition hx H) P

theorem reads_instance_path (i : Usize) (P : Usize → Prop) :
    Reads nodes (fun h => eval.cells.instance_path h i) (fun h => eval.cells.instance_path h i)
      P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_instance_path hx H) P

theorem reads_instance_of_value (v : Usize) (P : Option Usize → Prop) :
    Reads nodes (fun h => eval.cells.instance_of_value h v)
      (fun h => eval.cells.instance_of_value h v) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_instance_of_value hx H) P

theorem reads_instance_argument (i l : Usize) (P : Option Usize → Prop) :
    Reads nodes (fun h => eval.cells.instance_argument h i l)
      (fun h => eval.cells.instance_argument h i l) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_instance_argument hx H) P

theorem reads_num_of (v : Usize) (P : Option math.rationals.Rational → Prop) :
    Reads nodes (fun h => eval.cells.num_of h v) (fun h => eval.cells.num_of h v) P
      (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_num_of hx H) P

theorem reads_operand_of (v : Usize) (P : Option primitives.Operand → Prop) :
    Reads nodes (fun h => eval.cells.operand_of h v) (fun h => eval.cells.operand_of h v) P
      (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_operand_of hx H) P

/-- `op_cmp` reads cells, numbers and words in place: what it gives on a heap it gives on an
extension. -/
theorem rx_op_cmp {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {a b : Usize}
    {r : Option math.orders.Order} (H : eval.orders.op_cmp h0 a b = ok r) :
    eval.orders.op_cmp h a b = ok r := by
  exact (okTo_orders_op_cmp hx a b).run _ H

theorem reads_op_cmp (a b : Usize) (P : Option math.orders.Order → Prop) :
    Reads nodes (fun h => eval.orders.op_cmp h a b) (fun h => eval.orders.op_cmp h a b) P
      (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_op_cmp hx H) P

/-! ## Loops that walk parent cells -/

theorem cell_part_lt {h : eval.heap.Heap} (hw : WfHeap nodes h) {i : Usize} {c : eval.heap.Cell}
    (hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i =
      ok c) {j : Nat} (hj : j ∈ cellParts h c) : j < i.val :=
  hw.2.1 i.val c (index_ok_get hc) j hj

theorem rx_frame_binds {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) (hw : WfHeap nodes h)
    {f : Usize} {r : alloc.vec.Vec eval.heap.Bind} (H : eval.cells.frame_binds h0 f = ok r) :
    eval.cells.frame_binds h f = ok r := by
  unfold eval.cells.frame_binds eval.cells.frame_binds_loop at H ⊢
  refine loop_ext (fun x : alloc.vec.Vec eval.heap.Bind × Usize × Bool =>
    2 * x.2.1.val + (if x.2.2 then 0 else 1)) ?_ _ _ H
  rintro ⟨binds, cur, dn⟩ r H
  dsimp only at H ⊢
  unfold eval.cells.frame_binds_loop.body at H ⊢
  cases dn
  · simp only [Bool.false_eq_true, ↓reduceIte] at H ⊢
    obtain ⟨c, hcell, H⟩ := Lemma.Link.s1_bind_ok_inv H
    have hcell' := rx_cell hx hcell
    rw [hcell', bind_ok]
    cases c <;> dsimp only at H ⊢
    case FrameRoot j o =>
      refine ⟨H, ?_⟩
      rintro x' rfl
      simp only [ok.injEq, cont.injEq] at H
      subst H
      simp
    case Frame j o b parent =>
      refine ⟨H, ?_⟩
      obtain ⟨b1, -, H⟩ := Lemma.Link.s1_bind_ok_inv H
      rintro x' rfl
      simp only [ok.injEq, cont.injEq] at H
      subst H
      have := cell_part_lt hw hcell' (j := parent.val) (by simp [cellParts])
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    all_goals simp at H
  · simp only [↓reduceIte] at H ⊢
    refine ⟨H, ?_⟩
    rintro x' rfl
    simp at H

theorem reads_frame_enclosing (f : Usize) (P : alloc.vec.Vec eval.heap.Enclosing → Prop) :
    Reads nodes (fun h => eval.cells.frame_enclosing h f) (fun h => eval.cells.frame_enclosing h f)
      P (fun _ => True) := by
  intro h0 r H
  refine ⟨trivial, fun _ h hx hw => ?_⟩
  unfold eval.cells.frame_enclosing eval.cells.try_enclosing at H ⊢
  dsimp only at H ⊢
  obtain ⟨b, hb, H⟩ := Lemma.Link.s1_bind_ok_inv H
  suffices same : eval.cells.try_enclosing_loop
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) f h
        (alloc.vec.Vec.new eval.heap.Enclosing) () = ok b by
    rw [same, bind_ok]
    exact H
  unfold eval.cells.try_enclosing_loop at hb ⊢
  refine loop_ext (fun x : Usize × alloc.vec.Vec eval.heap.Enclosing × plan.occurrences.Direct =>
    x.1.val) ?_ _ _ hb
  rintro ⟨cur, rows, ⟨⟩⟩ r H
  dsimp only at H ⊢
  simp only [eval.cells.try_enclosing_loop.body,eval.cells.enclosing_parent,Std.bind_assoc] at H ⊢
  obtain ⟨c,hcell,H⟩ := Lemma.Link.s1_bind_ok_inv H
  have hcell' := rx_cell hx hcell
  rw [hcell', bind_ok]
  refine ⟨H, ?_⟩
  rintro x' rfl
  cases c <;> simp only [bind_ok,bind_fail] at H
  case Frame j o b parent =>
    obtain ⟨⟨decision,st,dst⟩,_,H⟩ := Lemma.Link.s1_bind_ok_inv H
    cases decision <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,uncurry] at H
    subst x'
    exact cell_part_lt hw hcell' (j := parent.val) (by simp [cellParts])
  all_goals simp at H

/-! ## Outcomes -/

end Lemma.Link.Replay

namespace Lemma.Link.Replay

open Lemma.Ir Lemma.Link HeapSpec

variable {nodes : List ir.program.Node}

/-- The distance of an index below a bound decreases when it steps. -/
theorem slice_step_lt {α : Type} {s : Slice α} {i j : Usize} {k : Nat}
    (hi : i < Slice.len s) (hj : i + 1#usize = ok j) :
    s.val.length + k - j.val < s.val.length + k - i.val := by
  have : i.val < s.val.length := by
    have := Slice.len_val s
    scalar_tac
  have := step_lt (n := s.val.length + k) (by omega) hj
  omega

theorem rx_heap_sources_of {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {v : Usize}
    {r : Slice Usize} (H : h0.sources_of v = ok r) : h.sources_of v = ok r := by
  unfold eval.heap.Heap.sources_of at H ⊢
  obtain ⟨c, hc, H⟩ := Lemma.Link.s1_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  case Violation s => exact rx_range hx.2.1 H
  all_goals exact H

theorem reads_sources_of (o : eval.outcome.Outcome) (P : Slice Usize → Prop) :
    Reads nodes (fun h => eval.outcomes.sources_of h o) (fun h => eval.outcomes.sources_of h o) P
      (fun _ => True) := by
  unfold eval.outcomes.sources_of
  cases o with
  | Val _ => rleaf
  | Violation v => exact reads_of (fun _ _ _ hx H => rx_heap_sources_of hx H) P

theorem reads_all_sources (os : Slice eval.outcome.Outcome) (P : alloc.vec.Vec Usize → Prop) :
    Reads nodes (fun h => eval.outcomes.all_sources h os) (fun h => eval.outcomes.all_sources h os)
      P (fun _ => True) := by
  unfold eval.outcomes.all_sources
  refine reads_bind (Pg := fun _ => True) (Qg := fun _ => True) ?_
    (fun p _ => ?_) (fun _ _ _ _ _ _ => trivial)
  · unfold eval.outcomes.try_sources eval.outcomes.try_sources_loop
    refine reads_pbind (fun init _ => reads_pbind (fun cf _ => ?_))
    cases cf
    · refine reads_loop
        (fun x : plan.occurrences.Direct × alloc.vec.Vec Usize × eval.table.KeyTable × Usize =>
          os.val.length + 0 - x.2.2.2.val)
        (fun x => ?_) _
      obtain ⟨token, all, seen, i⟩ := x
      dsimp only
      unfold eval.outcomes.try_sources_loop.body
      by_cases hi : i ≥ Slice.len os
      · simp only [hi, ↓reduceIte]
        rleaf
      · simp only [hi, ↓reduceIte]
        refine reads_pbind (fun o _ => reads_bind (reads_sources_of o (fun _ => True))
          (fun ss _ => reads_pbind (fun pair _ => reads_pbind (fun decide _ => ?_)))
          (fun _ _ _ _ _ _ => trivial))
        cases decide
        · refine reads_pbind (fun i3 hi3 => reads_end _ (fun r e => ?_))
          rw [← Result.ok_injective e]
          exact slice_step_lt (lt_of_not_ge hi) hi3
        · refine reads_pbind (fun r _ => ?_)
          rleaf
    · refine reads_pbind (fun r _ => ?_)
      rleaf
  · rleaf

theorem runs_violation_of (sources : Slice Usize)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.violation_of h sources)
      (fun h => eval.outcomes.violation_of h sources) G (fun _ => True) := by
  unfold eval.outcomes.violation_of
  refine runs_pbind (fun b _ => ?_)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact runs_mbind (Pg := fun _ => True) (runs_intern _ _)
      (fun _ => runs_ok (fun h => (_, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial))
      (fun _ _ _ _ _ => trivial)
  · exact runs_ok (fun h => (_, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial)

theorem runs_combined (os : Slice eval.outcome.Outcome)
    (G : Option eval.outcome.Outcome × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.combined h os) (fun h => eval.outcomes.combined h os) G
      (fun _ => True) := by
  unfold eval.outcomes.combined
  exact runs_rbind (reads_all_sources os (fun _ => True))
    (fun _ _ => runs_violation_of _ G) (fun _ _ _ _ _ _ => trivial)

theorem runs_strict (os : Slice eval.outcome.Outcome)
    (G : eval.outcomes.Strict × eval.heap.Heap → Prop) :
    Runs nodes (fun h => eval.outcomes.strict h os) (fun h => eval.outcomes.strict h os) G
      (fun _ => True) := by
  unfold eval.outcomes.strict
  refine runs_pbind (fun b _ => ?_)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine runs_mbind (Pg := fun _ => True) (runs_combined os _) (fun o => ?_)
      (fun _ _ _ _ _ => trivial)
    cases o with
    | none => exact runs_fail _ _ _ _
    | some o1 => exact runs_ok (fun h => (_, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial)
  · exact runs_pbind (fun _ _ =>
      runs_ok (fun h => (_, h)) (fun _ _ => ⟨rfl, rfl⟩) G _ (fun _ => trivial))

theorem reads_sizes_of (vs : Slice Usize) (count : Usize)
    (P : core.result.Result (Option (alloc.vec.Vec math.rationals.Rational)) eval.storage.Stop × Unit → Prop) :
    Reads nodes (fun h => eval.units.try_sizes_of
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) h vs count ()) (fun h => eval.units.try_sizes_of
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) h vs count ())
      P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => (okTo_sizes_of hx vs count).run _ H) P

theorem reads_applied_to (op : ir.syntax.Op) (vs : Slice Usize) (P : primitives.Applied → Prop) :
    Reads nodes (fun h => eval.outcomes.applied_to h op vs)
      (fun h => eval.outcomes.applied_to h op vs) P (fun _ => True) := by
  apply reads_of
  intro h0 h r hx H
  have replay : OkTo (eval.outcomes.applied_to h0 op vs)
      (eval.outcomes.applied_to h op vs) := by
    unfold eval.outcomes.applied_to eval.outcomes.try_applied_to eval.outcomes.try_read_pair
    okto [okTo_try_operand hx,okTo_cell hx,okTo_heap_Heap_words_of hx]
  exact replay.run _ H

/-! ## The memo -/

section Memo

variable {memo0 memo : eval.outcome.Memo} (hp : MemoExt memo0 memo)
include hp

theorem reads_get (p : eval.outcome.Place) :
    Reads nodes (fun _ => eval.reads.get memo0 p) (fun _ => eval.reads.get memo p)
      (fun o => o.isSome) (fun _ => True) := by
  intro h0 r H
  refine ⟨trivial, fun hs _ _ _ => ?_⟩
  cases r with
  | none => simp at hs
  | some o => exact rx_get hp H

theorem reads_gather (places : Slice eval.outcome.Place) :
    Reads nodes (fun _ => eval.reads.gather memo0 places) (fun _ => eval.reads.gather memo places)
      (fun g => ∃ x, g = .Got x) (fun _ => True) := by
  unfold eval.reads.gather eval.reads.try_gather eval.reads.try_gather_loop
  refine reads_bind (Pg := fun r => ∃ x, r = (.Ok (.Got x), ())) (reads_loop
    (fun x : plan.occurrences.Direct × alloc.vec.Vec eval.outcome.Outcome × Usize =>
      places.val.length - x.2.2.val) (fun x => ?_) _) (fun _ _ => fun _ _ H => ⟨trivial,fun _ _ _ _ => H⟩) ?_
  · obtain ⟨⟨⟩,os,i⟩ := x
    dsimp only
    unfold eval.reads.try_gather_loop.body
    by_cases hd : i ≥ Slice.len places
    · simp only [hd, ↓reduceIte]
      rleaf
    · have hi : i < Slice.len places := lt_of_not_ge hd
      simp only [hd, ↓reduceIte]
      refine reads_pbind (fun p _ => reads_bind (reads_get hp p) (fun o _ => ?_) ?_)
      · cases o with
        | none => rleaf
        | some o1 =>
          simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch,uncurry]
          exact reads_pbind (fun _ _ => reads_pbind (fun i3 hi3 =>
            reads_end _ (fun r e => by
              rw [← Result.ok_injective e]
              exact slice_step_lt (k := 0) hi hi3)))
      · intro o h r _ H hP
        cases o with
        | some _ => rfl
        | none =>
          simp only [ok.injEq] at H
          subst H
          obtain ⟨x, hx⟩ := hP
          cases hx
  · rintro ⟨a,⟨⟩⟩ h r _ eq ⟨x,rfl⟩
    cases a <;> simp [uncurry] at eq
    exact ⟨x,by rw [eq]⟩

end Memo

end Lemma.Link.Replay
