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

theorem reads_ids_of (s : eval.heap.Span) (P : Slice Usize → Prop) :
    Reads nodes (fun h => h.ids_of s) (fun h => h.ids_of s) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_ids_of hx H) P

theorem reads_words_of (s : eval.heap.Span) (P : Slice U32 → Prop) :
    Reads nodes (fun h => h.words_of s) (fun h => h.words_of s) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_words_of hx H) P

theorem reads_dims_of (s : eval.heap.Span) (P : Slice (Usize × I64) → Prop) :
    Reads nodes (fun h => h.dims_of s) (fun h => h.dims_of s) P (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_dims_of hx H) P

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

theorem rx_sc_of {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {v : Usize}
    {r : Option primitives.Sc} (H : eval.orders.sc_of h0 v = ok r) :
    eval.orders.sc_of h v = ok r := by
  unfold eval.orders.sc_of at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  case Num x =>
    obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
    rw [rx_rational hx ha, bind_ok]
    exact H
  case Amount x m =>
    cases m <;> dsimp only at H ⊢ <;>
    · obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
      rw [rx_rational hx ha, bind_ok]
      exact H
  case Text s =>
    obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
    rw [rx_words_of hx ha, bind_ok]
    exact H
  all_goals exact H

theorem rx_number_of {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {v : Usize} {ratio : Bool}
    {r : Option math.rationals.Rational} (H : eval.orders.number_of h0 v ratio = ok r) :
    eval.orders.number_of h v ratio = ok r := by
  unfold eval.orders.number_of at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok]
  cases c <;> dsimp only at H ⊢
  case Num x =>
    cases ratio <;> simp only [Bool.false_eq_true, ↓reduceIte] at H ⊢
    · obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
      rw [rx_rational hx ha, bind_ok]
      exact H
    · exact H
  case Amount x m =>
    cases m <;> cases ratio <;> simp only [Bool.false_eq_true, ↓reduceIte] at H ⊢ <;>
    first
    | exact H
    | (obtain ⟨a, ha, H⟩ := gvr_bind_ok_inv H
       rw [rx_rational hx ha, bind_ok]
       exact H)
  all_goals exact H

/-- `op_cmp` reads cells, numbers and words in place: what it gives on a heap it gives on an
extension. -/
theorem rx_op_cmp {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) {a b : Usize}
    {r : Option math.orders.Order} (H : eval.orders.op_cmp h0 a b = ok r) :
    eval.orders.op_cmp h a b = ok r := by
  unfold eval.orders.op_cmp at H ⊢
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
  obtain ⟨c1, hc1, H⟩ := gvr_bind_ok_inv H
  rw [rx_cell hx hc, bind_ok, rx_cell hx hc1, bind_ok]
  cases c
  all_goals (try cases ‹eval.heap.Measure›)
  all_goals cases c1
  all_goals simp only [bind_ok] at H ⊢
  all_goals repeat (first
    | exact H
    | (obtain ⟨_, ho, H⟩ := gvr_bind_ok_inv H
       first
       | rw [rx_number_of hx ho, bind_ok]
       | rw [rx_words_of hx ho, bind_ok]))

theorem reads_op_cmp (a b : Usize) (P : Option math.orders.Order → Prop) :
    Reads nodes (fun h => eval.orders.op_cmp h a b) (fun h => eval.orders.op_cmp h a b) P
      (fun _ => True) :=
  reads_of (fun _ _ _ hx H => rx_op_cmp hx H) P

/-! ## Loops that walk parent cells -/

theorem cell_part_lt {h : eval.heap.Heap} (hw : WfHeap nodes h) {i : Usize} {c : eval.heap.Cell}
    (hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) h.cells i =
      ok c) {j : Nat} (hj : j ∈ cellParts h c) : j < i.val :=
  hw.2.1 i.val c (index_ok_get hc) j hj

theorem rx_path_segments {h0 h : eval.heap.Heap} (hx : HeapExtends h0 h) (hw : WfHeap nodes h)
    {p : Usize} {r : alloc.vec.Vec eval.heap.Seg} (H : eval.cells.path_segments h0 p = ok r) :
    eval.cells.path_segments h p = ok r := by
  unfold eval.cells.path_segments eval.cells.path_segments_loop0 at H ⊢
  obtain ⟨b, hb, H⟩ := gvr_bind_ok_inv H
  rw [loop_ext (fun x : alloc.vec.Vec eval.heap.Seg × Usize => x.2.val) ?_ _ _ hb, bind_ok]
  · exact H
  rintro ⟨back, cur⟩ r H
  dsimp only at H ⊢
  unfold eval.cells.path_segments_loop0.body at H ⊢
  by_cases hc : cur != 0#usize
  · simp only [hc, ↓reduceIte] at H ⊢
    obtain ⟨c, hcell, H⟩ := gvr_bind_ok_inv H
    have hcell' := rx_cell hx hcell
    rw [hcell', bind_ok]
    cases c <;> dsimp only at H ⊢
    case PathPush before seg =>
      refine ⟨H, ?_⟩
      obtain ⟨b1, -, H⟩ := gvr_bind_ok_inv H
      rintro x' rfl
      simp only [ok.injEq, cont.injEq] at H
      subst H
      exact cell_part_lt hw hcell' (by simp [cellParts])
    all_goals simp at H
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at H ⊢
    refine ⟨H, ?_⟩
    rintro x' rfl
    simp at H

theorem reads_path_segments (p : Usize) (P : alloc.vec.Vec eval.heap.Seg → Prop) :
    Reads nodes (fun h => eval.cells.path_segments h p) (fun h => eval.cells.path_segments h p)
      P (fun _ => True) :=
  fun _ _ H => ⟨trivial, fun _ _ hx hw => rx_path_segments hx hw H⟩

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
    obtain ⟨c, hcell, H⟩ := gvr_bind_ok_inv H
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
      obtain ⟨b1, -, H⟩ := gvr_bind_ok_inv H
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
  unfold eval.cells.frame_enclosing at H ⊢
  dsimp only at H ⊢
  obtain ⟨b, hb, H⟩ := gvr_bind_ok_inv H
  rw [rx_frame_binds hx hw hb, bind_ok]
  exact H

/-! ## The context -/

theorem reads_site (ctx : eval.context.Ctx) (p : Usize) (P : Option Usize → Prop) :
    Reads nodes (fun h => ctx.site h p) (fun h => ctx.site h p) P (fun _ => True) := by
  unfold eval.context.Ctx.site
  exact reads_bind (reads_path_segments p _) (fun _ _ => reads_end _ (fun _ _ => trivial))
    (fun _ _ _ _ _ _ => trivial)

theorem reads_sealed (ctx : eval.context.Ctx) (p l : Usize) (P : Bool → Prop) :
    Reads nodes (fun h => ctx.sealed h p l) (fun h => ctx.sealed h p l) P (fun _ => True) := by
  unfold eval.context.Ctx.sealed
  refine reads_bind (reads_cell p (fun _ => True)) (fun c _ => ?_) (fun _ _ _ _ _ _ => trivial)
  cases c <;> dsimp only
  case PathPush before s =>
    cases s <;> dsimp only
    case Application n =>
      exact reads_bind (reads_site ctx before _) (fun _ _ => reads_end _ (fun _ _ => trivial))
        (fun _ _ _ _ _ _ => trivial)
    all_goals exact reads_ok _ P _ trivial
  all_goals exact reads_ok _ P _ trivial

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
  obtain ⟨c, hc, H⟩ := gvr_bind_ok_inv H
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
  unfold eval.outcomes.all_sources eval.outcomes.all_sources_loop0
  refine reads_pbind (fun seen _ => ?_)
  refine reads_loop
    (fun x : alloc.vec.Vec Usize × eval.table.KeyTable × Usize => os.val.length + 0 - x.2.2.val)
    (fun x => ?_) _
  obtain ⟨all, seen1, i⟩ := x
  dsimp only
  unfold eval.outcomes.all_sources_loop0.body
  by_cases hi : i < Slice.len os
  · simp only [hi, ↓reduceIte]
    refine reads_pbind (fun o _ => reads_bind (reads_sources_of o (fun _ => True))
      (fun ss _ => reads_pbind (fun p2 _ => reads_pbind (fun i3 hi3 =>
        reads_end _ (fun r e => ?_)))) (fun _ _ _ _ _ _ => trivial))
    rw [← Result.ok_injective e]
    exact slice_step_lt hi hi3
  · simp only [hi, ↓reduceIte]
    rleaf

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
    (P : Option (alloc.vec.Vec math.rationals.Rational) → Prop) :
    Reads nodes (fun h => eval.units.sizes_of h vs count) (fun h => eval.units.sizes_of h vs count)
      P (fun _ => True) := by
  unfold eval.units.sizes_of eval.units.sizes_of_loop
  refine reads_bind (Qg := fun _ => True)
    (reads_loop (fun x : alloc.vec.Vec math.rationals.Rational × Bool × Usize =>
      if x.2.1 then vs.val.length + 1 - x.2.2.val else 0) (fun x => ?_) _)
    (fun _ _ => reads_end _ (fun _ _ => trivial)) (fun _ _ _ _ _ _ => trivial)
  obtain ⟨sizes, ok1, i⟩ := x
  dsimp only
  unfold eval.units.sizes_of_loop.body
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rleaf
  · simp only [↓reduceIte]
    by_cases hi : i < Slice.len vs
    · simp only [hi, ↓reduceIte]
      refine reads_pbind (fun i2 _ => reads_bind (reads_num_of i2 (fun _ => True))
        (fun o _ => reads_pbind (fun p _ => reads_pbind (fun i3 hi3 =>
          reads_end _ (fun r e => ?_)))) (fun _ _ _ _ _ _ => trivial))
      rw [← Result.ok_injective e]
      have := slice_step_lt (k := 1) hi hi3
      dsimp only [ContLt]
      split <;> omega
    · simp only [hi, ↓reduceIte]
      rleaf

theorem reads_operands_of (vs : Slice Usize) (P : Option (alloc.vec.Vec primitives.Operand) → Prop) :
    Reads nodes (fun h => eval.outcomes.operands_of h vs) (fun h => eval.outcomes.operands_of h vs)
      P (fun _ => True) := by
  unfold eval.outcomes.operands_of eval.outcomes.operands_of_loop
  refine reads_loop (fun x : alloc.vec.Vec primitives.Operand × Usize =>
    vs.val.length + 0 - x.2.val) (fun x => ?_) _
  obtain ⟨operands, i⟩ := x
  dsimp only
  unfold eval.outcomes.operands_of_loop.body
  by_cases hi : i < Slice.len vs
  · simp only [hi, ↓reduceIte]
    refine reads_pbind (fun i2 _ => reads_bind (reads_operand_of i2 (fun _ => True))
      (fun o _ => ?_) (fun _ _ _ _ _ _ => trivial))
    cases o <;> dsimp only
    · rleaf
    · exact reads_pbind (fun _ _ => reads_pbind (fun i3 hi3 => reads_end _ (fun r e => by
        rw [← Result.ok_injective e]
        exact slice_step_lt hi hi3)))
  · simp only [hi, ↓reduceIte]
    rleaf

theorem reads_applied_to (op : ir.syntax.Op) (vs : Slice Usize) (P : primitives.Applied → Prop) :
    Reads nodes (fun h => eval.outcomes.applied_to h op vs)
      (fun h => eval.outcomes.applied_to h op vs) P (fun _ => True) := by
  simp only [Lemma.Link.applied_to_eq]
  refine reads_bind (reads_operands_of vs (fun _ => True)) (fun o _ => ?_)
    (fun _ _ _ _ _ _ => trivial)
  cases o <;> dsimp only
  · rleaf
  · rleaf

theorem reads_units_ok (ctx : eval.context.Ctx) (s : eval.given.Sup)
    (fs : Slice eval.request.ReqFactor) (P : Bool → Prop) :
    Reads nodes (fun h => eval.given.units_ok ctx h s fs) (fun h => eval.given.units_ok ctx h s fs)
      P (fun _ => True) := by
  unfold eval.given.units_ok eval.given.units_ok_loop
  refine reads_loop (fun x : eval.given.Sup × Bool × Usize =>
    if x.2.1 then fs.val.length + 1 - x.2.2.val else 0) (fun x => ?_) _
  obtain ⟨s, ok1, i⟩ := x
  dsimp only
  unfold eval.given.units_ok_loop.body
  cases ok1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rleaf
  · simp only [↓reduceIte]
    by_cases hi : i < Slice.len fs
    · simp only [hi, ↓reduceIte]
      refine reads_pbind (fun rf _ => reads_bind (reads_site ctx rf.path (fun _ => True))
        (fun o _ => reads_pbind (fun p _ => reads_pbind (fun i3 hi3 =>
          reads_end _ (fun r e => ?_)))) (fun _ _ _ _ _ _ => trivial))
      rw [← Result.ok_injective e]
      have := slice_step_lt (k := 1) hi hi3
      dsimp only [ContLt]
      split <;> omega
    · simp only [hi, ↓reduceIte]
      rleaf

theorem reads_may_yet_be_given (ctx : eval.context.Ctx) (before label : Usize) (P : Bool → Prop) :
    Reads nodes (fun h => eval.given.may_yet_be_given ctx h before label)
      (fun h => eval.given.may_yet_be_given ctx h before label) P (fun _ => True) := by
  unfold eval.given.may_yet_be_given
  refine reads_bind (reads_site ctx before _) (fun o _ => ?_) (fun _ _ _ _ _ _ => trivial)
  cases o with
  | none => rleaf
  | some d =>
    dsimp only
    refine reads_pbind (fun o1 ho1 => ?_)
    clear ho1
    cases o1 with
    | none => rleaf
    | some m =>
      dsimp only
      refine reads_pbind (fun n hn => ?_)
      clear hn
      cases n <;> dsimp only
      case Given l o2 =>
        cases o2 with
        | some _ => rleaf
        | none =>
          dsimp only
          by_cases hl : l = label
          · simp only [hl, ↓reduceIte]
            exact reads_bind (reads_sealed ctx before label _)
              (fun _ _ => reads_end _ (fun _ _ => trivial)) (fun _ _ _ _ _ _ => trivial)
          · simp only [hl, ↓reduceIte]
            rleaf
      all_goals rleaf

theorem reads_shape_leaf (ctx : eval.context.Ctx) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (rv : eval.request.ReqVal) (P : Bool → Prop) :
    Reads nodes (fun h => eval.given.shape_leaf ctx h s e rv)
      (fun h => eval.given.shape_leaf ctx h s e rv) P (fun _ => True) := by
  unfold eval.given.shape_leaf
  cases e <;> cases rv <;> dsimp only
  case Measure.Amount m n fs =>
    cases m with
    | Ratio => rleaf
    | Dimension dim =>
      dsimp only
      refine reads_pbind (fun b _ => ?_)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rleaf
      refine reads_pbind (fun b1 _ => ?_)
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine reads_bind (reads_units_ok ctx s _ _) (fun b2 _ => ?_) (fun _ _ _ _ _ _ => trivial)
        cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rleaf
        · rleaf
      · rleaf
  all_goals rleaf

theorem reads_shape_elem (ctx : eval.context.Ctx) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (rv : eval.request.ReqVal) (P : Bool → Prop) :
    Reads nodes (fun h => eval.given.shape_elem ctx h s e rv)
      (fun h => eval.given.shape_elem ctx h s e rv) P (fun _ => True) := by
  unfold eval.given.shape_elem
  cases e <;> dsimp only
  case Range r =>
    cases rv <;> dsimp only
    case Range a b =>
      refine reads_pbind (fun en _ => reads_pbind (fun rv1 _ =>
        reads_bind (reads_shape_leaf ctx s en rv1 _) (fun b1 _ => ?_) (fun _ _ _ _ _ _ => trivial)))
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rleaf
      · exact reads_pbind (fun rv2 _ => reads_shape_leaf ctx s en rv2 P)
    all_goals rleaf
  all_goals exact reads_shape_leaf ctx s _ rv P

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

theorem reads_force (t : Usize) :
    Reads nodes (fun h => eval.reads.force h memo0 t) (fun h => eval.reads.force h memo t)
      (fun f => ∃ rs o, f = .Got rs o) (fun _ => True) := by
  intro h0 r H
  refine ⟨trivial, fun ⟨rs, o, e⟩ _ hx _ => ?_⟩
  subst e
  exact rx_force hx hp H

theorem reads_gather (places : Slice eval.outcome.Place) :
    Reads nodes (fun _ => eval.reads.gather memo0 places) (fun _ => eval.reads.gather memo places)
      (fun g => ∃ x, g = .Got x) (fun _ => True) := by
  unfold eval.reads.gather eval.reads.gather_loop
  refine reads_loop (fun x : alloc.vec.Vec eval.outcome.Outcome × Usize => places.val.length + 0 - x.2.val)
    (fun x => ?_) _
  obtain ⟨os, i⟩ := x
  dsimp only
  unfold eval.reads.gather_loop.body
  by_cases hi : i < Slice.len places
  · simp only [hi, ↓reduceIte]
    refine reads_pbind (fun p _ => reads_bind (reads_get hp p) (fun o _ => ?_) ?_)
    · cases o with
      | none => rleaf
      | some o1 =>
        exact reads_pbind (fun _ _ => reads_pbind (fun i3 hi3 =>
          reads_end _ (fun r e => by
            rw [← Result.ok_injective e]
            exact slice_step_lt hi hi3)))
    · intro o h r _ H hP
      cases o with
      | some _ => rfl
      | none =>
        simp only [ok.injEq] at H
        subst H
        obtain ⟨x, hx⟩ := hP
        cases hx
  · simp only [hi, ↓reduceIte]
    rleaf

end Memo

end Lemma.Link.Replay
