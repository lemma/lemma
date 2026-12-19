module
public import Proofs.Steps.ListsIntern
public import Proofs.Math.LinkExact
public import Proofs.Encode.TyReps

/-! `Heap::intern` for numbers, amounts and frames, and `frame_extend`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Lemma.Ir

theorem value_num_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (q : ℚ) (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hv : Rational.Valid r)
    (hq : Rational.toQ r = q) :
    eval.cells.value_num heap r ⦃ s => Grew nodes heap s.2 1 ∧
      ValueRep nodes s.2 s.1.val (.num q) ⦄ := by
  unfold eval.cells.value_num
  rw [number_draft_eq, bind_ok]
  apply spec_mono (intern_grew heap (.Num (numDraft r)) hwf (fun h => False.elim h) hroom
    (by simp [draftParts]) ⟨r, rfl, hv⟩ trivial trivial trivial)
  rintro s ⟨hg, c, hc, hv'⟩
  exact ⟨hg, (valueRep_iff_view hc hv').mpr ⟨r, rfl, hv, hq⟩⟩

/-- An amount of a number and a measure (`.Amount (number_draft r) md`, as the rules intern it). -/
theorem amount_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (r : math.rationals.Rational) (md : eval.heap.MeasDraft) (q : ℚ) (n : Meas)
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : MeasDraftRep md n) :
    eval.heap.Heap.intern heap (.Amount (numDraft r) md) ⦃ s => Grew nodes heap s.2 1 ∧
      ValueRep nodes s.2 s.1.val (.amt q n) ⦄ := by
  have hs : DraftSmall heap.cells.val.length (.Amount (numDraft r) md) := by
    cases md <;> cases n <;> simp only [MeasDraftRep] at hm
    · trivial
    · exact (dimListRep_length hm).trans measureLimit_le
  apply spec_mono (intern_grew heap (.Amount (numDraft r) md) hwf (fun h => False.elim h) hroom
    (by simp [draftParts]) ⟨r, rfl, hv⟩ trivial trivial hs)
  rintro s ⟨hg, c, hc, hv'⟩
  exact ⟨hg, (valueRep_iff_view hc hv').mpr ⟨⟨r, rfl, hv, hq⟩, hm⟩⟩

theorem optNat_inj {a b : Option Usize} {l : Option Nat} (ha : OptNatRep a l) (hb : OptNatRep b l) :
    a = b := by
  cases a <;> cases b <;> cases l <;> simp_all [OptNatRep]
  exact natRep_inj ha hb

/-- The instance and the owner of the cell of a frame. -/
theorem frame_instance_owner {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {frame : Usize} {I : Instance} {bl : List ((Ir.Thunk × Nat) × Expr)} {ol : Option Nat}
    (hΦ : FrameRep nodes heap frame.val (.mk I bl ol)) :
    ∃ i o, eval.cells.frame_instance heap frame = ok i ∧
      eval.cells.frame_owner heap frame = ok o ∧ InstanceRep nodes heap i.val I ∧
      OptNatRep o ol := by
  cases hΦ with
  | @root _ i o _ _ h hj ho =>
    refine ⟨i, o, given_frame_root_instance heap frame i o h, ?_, hj, ho⟩
    unfold eval.cells.frame_owner
    rw [given_index_cell heap frame _ h, bind_ok]
  | @cons _ i p o b _ _ _ _ _ _ h hj ho =>
    refine ⟨i, o, given_frame_instance heap frame i o b p h, ?_, hj, ho⟩
    unfold eval.cells.frame_owner
    rw [given_index_cell heap frame _ h, bind_ok]

/-- A frame with a binder more holds the thunk of the binder. -/
theorem frameRep_extend_thunk {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Nat}
    {Φ : Frame} {op : Expr} {t : Ir.Thunk} {j : Nat} (h : FrameRep nodes heap f (Φ.extend op t j)) :
    ∃ t0, ThunkRep nodes heap t0 t := by
  cases h with
  | cons _ _ _ ht _ _ _ => exact ⟨_, ht⟩

/-- `frame_extend`: the frame with one binder more, one cell at most. -/
theorem frame_extend_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (frame operator thunk j : Usize) (Φ : Frame) (op : Expr) (t : Ir.Thunk) (jl : Nat)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : WordRep j jl) :
    eval.cells.frame_extend heap frame operator thunk j ⦃ r => Grew nodes heap r.2 1 ∧
      FrameRep nodes r.2 r.1.val (Φ.extend op t jl) ⦄ := by
  obtain ⟨I, bl, ol⟩ := Φ
  obtain ⟨i, o, hfi, hfo, hI, ho⟩ := frame_instance_owner hΦ
  unfold eval.cells.frame_extend
  rw [hfi, bind_ok, hfo, bind_ok]
  apply spec_mono (intern_grew heap (.Frame i o { thunk, position := j, operator } frame) hwf
    (fun _ => hprog) hroom
    (by
      intro x hx
      simp only [draftParts, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact instance_lt hI
      · exact thunk_lt ht
      · exact frame_lt hΦ)
    trivial (expr_lt hop) trivial trivial)
  rintro r ⟨hg, c, hc, hv⟩
  exact ⟨hg, (frameRep_iff_view hc hv).mpr
    ⟨instanceMono hg.1 hI, ho, thunkMono hg.1 ht, hj, hop, frameMono hg.1 hΦ⟩⟩

end Lemma.Link.Lists
