module
public import Proofs.Heap.RepInj
public import Proofs.Heap.Mono
public import Proofs.Heap.Complete

/-! What a well formed heap and a representation give: an id stands for one value. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lean Elab Tactic Meta in
/-- Case analysis on the last hypothesis. -/
elab "cases_last" : tactic => do
  let g ← getMainGoal
  let decl := (← g.getDecl).lctx.lastDecl.get!
  let subgoals ← g.cases decl.fvarId
  replaceMainGoal (subgoals.map (·.mvarId)).toList

open Lemma.Ir Lemma.Link Lemma.Link.Lists

theorem natRep_fun {u : Usize} {a b : Nat} (ha : NatRep u a) (hb : NatRep u b) : a = b :=
  ha.1.symm.trans hb.1

theorem optNatRep_fun {o : Option Usize} {a b : Option Nat} (ha : OptNatRep o a)
    (hb : OptNatRep o b) : a = b := by
  cases o <;> cases a <;> cases b <;> simp only [OptNatRep] at ha hb
  all_goals first | rfl | exact congrArg some (natRep_fun ha hb)

theorem segRep_fun {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g) (h' : SegRep s g') :
    g = g' := by
  cases s <;> cases g <;> cases g' <;> simp only [SegRep] at h h'
  all_goals (congr 1; exact natRep_fun h h')

theorem pathRep_fun {cells : List eval.heap.Cell} {i : Nat} {k : Key} (h : PathRep cells i k) :
    ∀ {k' : Key}, PathRep cells i k' → k = k' := by
  induction h with
  | nil h0 =>
    intro k' h'
    rcases path_inv h' with ⟨_, rfl⟩ | ⟨p', s', k0', g', h0', _, _, rfl⟩
    · rfl
    · rw [h0] at h0'; cases h0'
  | push h0 hp hs ih =>
    intro k' h'
    rcases path_inv h' with ⟨h0', rfl⟩ | ⟨p', s', k0', g', h0', hp', hs', rfl⟩
    · rw [h0] at h0'; cases h0'
    · rw [h0] at h0'
      cases h0'
      rw [ih hp', segRep_fun hs hs']

theorem dim_fun {v : List (Usize × I64)} {d e : Dimension} (hd : DimListRep v d)
    (he : DimListRep v e) : d = e := (dim_inj hd he).mp rfl

theorem meas_fun {m : ir.syntax.Meas} {a b : Meas} (ha : MeasRep m a) (hb : MeasRep m b) : a = b :=
  (meas_inj ha hb).mp rfl

open Lean Elab Tactic Meta in
/-- The remaining goals of the functional lemmas: conjunctions of equalities that the hypotheses
of the derivation, or `hexpr`, give. -/
macro "fun_close " e:term : tactic => `(tactic| (
  try (repeat' apply And.intro)
  all_goals first
    | assumption
    | (apply $e <;> assumption)
    | (apply meas_fun <;> assumption)
    | (apply natRep_fun <;> assumption)
    | (apply optNatRep_fun <;> assumption)
    | (apply pathRep_fun <;> assumption)
    | (apply_assumption; assumption)
    | (apply_assumption; apply_assumption; assumption)))

theorem heapRep_functional {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hexpr : ∀ i e e', ExprRep nodes i e → ExprRep nodes i e' → e = e') :
    (∀ i v, ValueRep nodes cells i v → ∀ v', ValueRep nodes cells i v' → v = v') ∧
    (∀ i v, ThunkRep nodes cells i v → ∀ v', ThunkRep nodes cells i v' → v = v') ∧
    (∀ i v, InstanceRep nodes cells i v → ∀ v', InstanceRep nodes cells i v' → v = v') ∧
    (∀ i v, FrameRep nodes cells i v → ∀ v', FrameRep nodes cells i v' → v = v') := by
  refine ⟨fun i v h => ?_, fun i v h => ?_, fun i v h => ?_, fun i v h => ?_⟩
  · refine ValueRep.rec
        (motive_1 := fun i v _ => ∀ v', ValueRep nodes cells i v' → v = v')
        (motive_2 := fun i v _ => ∀ v', ThunkRep nodes cells i v' → v = v')
        (motive_3 := fun i v _ => ∀ v', InstanceRep nodes cells i v' → v = v')
        (motive_4 := fun i v _ => ∀ v', FrameRep nodes cells i v' → v = v')
        (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cells a b' → b = b')
        (motive_6 := fun a b _ => ∀ b', BindsRep nodes cells a b' → b = b')
        (motive_7 := fun a b _ => ∀ b', RowsRep nodes cells a b' → b = b')
        (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cells) a b' → b = b')
        (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cells) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
      intros <;> cases_last <;> simp_all <;> fun_close hexpr
  · refine ThunkRep.rec
        (motive_1 := fun i v _ => ∀ v', ValueRep nodes cells i v' → v = v')
        (motive_2 := fun i v _ => ∀ v', ThunkRep nodes cells i v' → v = v')
        (motive_3 := fun i v _ => ∀ v', InstanceRep nodes cells i v' → v = v')
        (motive_4 := fun i v _ => ∀ v', FrameRep nodes cells i v' → v = v')
        (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cells a b' → b = b')
        (motive_6 := fun a b _ => ∀ b', BindsRep nodes cells a b' → b = b')
        (motive_7 := fun a b _ => ∀ b', RowsRep nodes cells a b' → b = b')
        (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cells) a b' → b = b')
        (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cells) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
      intros <;> cases_last <;> simp_all <;> fun_close hexpr
  · refine InstanceRep.rec
        (motive_1 := fun i v _ => ∀ v', ValueRep nodes cells i v' → v = v')
        (motive_2 := fun i v _ => ∀ v', ThunkRep nodes cells i v' → v = v')
        (motive_3 := fun i v _ => ∀ v', InstanceRep nodes cells i v' → v = v')
        (motive_4 := fun i v _ => ∀ v', FrameRep nodes cells i v' → v = v')
        (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cells a b' → b = b')
        (motive_6 := fun a b _ => ∀ b', BindsRep nodes cells a b' → b = b')
        (motive_7 := fun a b _ => ∀ b', RowsRep nodes cells a b' → b = b')
        (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cells) a b' → b = b')
        (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cells) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
      intros <;> cases_last <;> simp_all <;> fun_close hexpr
  · refine FrameRep.rec
        (motive_1 := fun i v _ => ∀ v', ValueRep nodes cells i v' → v = v')
        (motive_2 := fun i v _ => ∀ v', ThunkRep nodes cells i v' → v = v')
        (motive_3 := fun i v _ => ∀ v', InstanceRep nodes cells i v' → v = v')
        (motive_4 := fun i v _ => ∀ v', FrameRep nodes cells i v' → v = v')
        (motive_5 := fun a b _ => ∀ b', InstArgsRep nodes cells a b' → b = b')
        (motive_6 := fun a b _ => ∀ b', BindsRep nodes cells a b' → b = b')
        (motive_7 := fun a b _ => ∀ b', RowsRep nodes cells a b' → b = b')
        (motive_8 := fun a b _ => ∀ b', List.Forall₂ (ThunkRep nodes cells) a b' → b = b')
        (motive_9 := fun a b _ => ∀ b', List.Forall₂ (ValueRep nodes cells) a b' → b = b') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
      intros <;> cases_last <;> simp_all <;> fun_close hexpr

/-! ## The new heap -/

theorem heap_new_spec (nodes : List ir.program.Node) :
    ∃ heap : eval.heap.Heap, eval.heap.Heap.new = Result.ok heap ∧
      heap.cells.val = [eval.heap.Cell.PathEnd] ∧
      WfHeap nodes heap.cells.val ∧ PathRep heap.cells.val 0 [] := by
  unfold eval.heap.Heap.new
  have hlen : (alloc.vec.Vec.new eval.heap.Cell).val.length < Usize.max := by
    simp [alloc.vec.Vec.new]
    scalar_tac
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new eval.heap.Cell)
    eval.heap.Cell.PathEnd hlen)
  rw [hv]
  have hc : v.val = [eval.heap.Cell.PathEnd] := by simpa [alloc.vec.Vec.new] using hvv
  have hone : ∀ (i : Nat) (c : eval.heap.Cell), [eval.heap.Cell.PathEnd][i]? = some c →
      i = 0 ∧ c = eval.heap.Cell.PathEnd := by
    intro i c h
    cases i with
    | zero => simpa using h.symm
    | succ i => simp at h
  have hpath : ∀ i k, PathRep [eval.heap.Cell.PathEnd] i k → i = 0 ∧ k = [] := by
    intro i k h
    rcases path_inv h with ⟨h0, rfl⟩ | ⟨p, s, k0, g, h0, _, _, rfl⟩
    · exact ⟨(hone _ _ h0).1, rfl⟩
    · exact absurd (hone _ _ h0).2 (by simp)
  have hnone : ∀ (i : Nat) (c : eval.heap.Cell), [eval.heap.Cell.PathEnd][i]? = some c →
      c = eval.heap.Cell.PathEnd := fun i c h => (hone i c h).2
  refine ⟨⟨v⟩, by simp, hc, ?_, ?_⟩
  · show WfHeap nodes v.val
    rw [hc]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c hic j hj
      rw [hnone i c hic] at hj
      simp [cellParts] at hj
    · intro i j k hi hj
      rw [(hpath _ _ hi).1, (hpath _ _ hj).1]
    · intro i j v h; cases h <;> exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i j v h; cases h <;> exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i j v h; cases h; exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i j v h; cases h; exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i j v h; cases h; exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i j v h; cases h; exact absurd (hnone _ _ ‹_›) (by simp)
    · intro i c hic; rw [hnone i c hic]; trivial
    · intro i c hic; rw [hnone i c hic]; trivial
  · show PathRep v.val 0 []
    rw [hc]
    exact .nil rfl

/-! ## Extending the heap -/

theorem nodesMono_refl (nodes : List ir.program.Node) : NodesMono nodes nodes := fun _ _ h => h

theorem partsBelow_prefix {cs t : List eval.heap.Cell} (hb : PartsBelow (cs ++ t)) :
    PartsBelow cs := by
  intro i c hic
  have hi := (List.getElem?_eq_some_iff.mp hic).1
  exact hb i c (by rw [List.getElem?_append_left hi]; exact hic)

/-- Reading an extension of the heap at an old id is reading the heap. -/
theorem value_trunc {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (t : List eval.heap.Cell)
    (hb : PartsBelow (cs ++ t)) {i : Nat} {v : Value} (h : ValueRep nodes (cs ++ t) i v)
    (hi : i < cs.length) : ValueRep nodes cs i v := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t c ih =>
    rw [← List.append_assoc] at h hb
    have hb' : PartsBelow (cs ++ t) := partsBelow_prefix hb
    exact ih hb' (repDown hb' h (by simp; omega)) |> fun x => x

theorem thunk_trunc {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (t : List eval.heap.Cell)
    (hb : PartsBelow (cs ++ t)) {i : Nat} {v : Ir.Thunk} (h : ThunkRep nodes (cs ++ t) i v)
    (hi : i < cs.length) : ThunkRep nodes cs i v := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t c ih =>
    rw [← List.append_assoc] at h hb
    have hb' : PartsBelow (cs ++ t) := partsBelow_prefix hb
    exact ih hb' (thunkDown hb' h (by simp; omega))

theorem instance_trunc {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (t : List eval.heap.Cell)
    (hb : PartsBelow (cs ++ t)) {i : Nat} {v : Instance} (h : InstanceRep nodes (cs ++ t) i v)
    (hi : i < cs.length) : InstanceRep nodes cs i v := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t c ih =>
    rw [← List.append_assoc] at h hb
    have hb' : PartsBelow (cs ++ t) := partsBelow_prefix hb
    exact ih hb' (instanceDown hb' h (by simp; omega))

theorem frame_trunc {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (t : List eval.heap.Cell)
    (hb : PartsBelow (cs ++ t)) {i : Nat} {v : Frame} (h : FrameRep nodes (cs ++ t) i v)
    (hi : i < cs.length) : FrameRep nodes cs i v := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t c ih =>
    rw [← List.append_assoc] at h hb
    have hb' : PartsBelow (cs ++ t) := partsBelow_prefix hb
    exact ih hb' (frameDown hb' h (by simp; omega))

theorem path_trunc {cs : List eval.heap.Cell} (t : List eval.heap.Cell)
    (hb : PartsBelow (cs ++ t)) {i : Nat} {k : Key} (h : PathRep (cs ++ t) i k)
    (hi : i < cs.length) : PathRep cs i k := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t c ih =>
    rw [← List.append_assoc] at h hb
    have hb' : PartsBelow (cs ++ t) := partsBelow_prefix hb
    exact ih hb' (pathDown hb' h (by simp; omega))

/-- The representations are kept when the heap is extended (`HeapExtends`). -/
theorem heapExtends_value {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Value} (hv : ValueRep nodes h.cells.val i v) :
    ValueRep nodes h'.cells.val i v :=
  valueRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_thunk {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Ir.Thunk} (hv : ThunkRep nodes h.cells.val i v) :
    ThunkRep nodes h'.cells.val i v :=
  thunkRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_instance {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Instance} (hv : InstanceRep nodes h.cells.val i v) :
    InstanceRep nodes h'.cells.val i v :=
  instanceRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_frame {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Frame} (hv : FrameRep nodes h.cells.val i v) :
    FrameRep nodes h'.cells.val i v :=
  frameRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_path {h h' : eval.heap.Heap} (hext : HeapExtends h h') {i : Nat} {k : Key}
    (hp : PathRep h.cells.val i k) : PathRep h'.cells.val i k :=
  pathRep_mono (CellsMono.of_prefix hext) hp

theorem heapExtends_subject {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Subject} (hv : SubjectRep nodes h.cells.val i v) :
    SubjectRep nodes h'.cells.val i v :=
  subjectRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_source {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {i : Nat} {v : Source} (hv : SourceRep nodes h.cells.val i v) :
    SourceRep nodes h'.cells.val i v :=
  sourceRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_outcome {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {o : eval.outcome.Outcome} {p : Outcome}
    (hv : OutcomeRep nodes h.cells.val o p) : OutcomeRep nodes h'.cells.val o p :=
  outcomeRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_place {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {o : eval.outcome.Place} {p : Place}
    (hv : PlaceRep nodes h.cells.val o p) : PlaceRep nodes h'.cells.val o p :=
  placeRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_memo {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hext : HeapExtends h h') {m : eval.outcome.Memo} {es : List Entry}
    (hv : MemoRep nodes h.cells.val m es) : MemoRep nodes h'.cells.val m es :=
  memoRep_mono (nodesMono_refl nodes) (CellsMono.of_prefix hext) hv

theorem heapExtends_refl (h : eval.heap.Heap) : HeapExtends h h := List.prefix_refl _

theorem heapExtends_trans {h h' h'' : eval.heap.Heap} (a : HeapExtends h h') (b : HeapExtends h' h'') :
    HeapExtends h h'' := List.IsPrefix.trans a b

/-- Ids are equal exactly when the values are (on a well formed heap). -/
theorem wfHeap_value_iff {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (hwf : WfHeap nodes cs) {i j : Nat} {v w : Value} (hi : ValueRep nodes cs i v)
    (hj : ValueRep nodes cs j w) (hexpr : ∀ i e e', ExprRep nodes i e → ExprRep nodes i e' → e = e') :
    i = j ↔ v = w := by
  constructor
  · rintro rfl; exact (heapRep_functional hexpr).1 _ _ hi _ hj
  · rintro rfl; exact hwf.2.2.2.1 _ _ _ hi hj

end Lemma.Link.HeapSpec
