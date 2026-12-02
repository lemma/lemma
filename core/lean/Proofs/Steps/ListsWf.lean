module
public import Proofs.Steps.ListsDown

/-! Package S3: a cell that no old cell equals can be added to a well formed heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem inj_push {α : Type} {R' R : Nat → α → Prop} {n : Nat}
    (hlt : ∀ i x, R' i x → i < n + 1) (hdown : ∀ i x, i < n → R' i x → R i x)
    (hinj : ∀ i j x, R i x → R j x → i = j) (hnew : ∀ j x, j < n → R' n x → R' j x → False) :
    ∀ i j x, R' i x → R' j x → i = j := by
  intro i j x hi hj
  have hi' := hlt i x hi
  have hj' := hlt j x hj
  by_cases a : i < n <;> by_cases b : j < n
  · exact hinj i j x (hdown i x a hi) (hdown j x b hj)
  · have : j = n := by omega
    subst this
    exact (hnew i x a hj hi).elim
  · have : i = n := by omega
    subst this
    exact (hnew j x b hi hj).elim
  · omega

theorem path_lt {cs : List eval.heap.Cell} {i : Nat} {k : Key} (h : PathRep cs i k) :
    i < cs.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem value_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat} {v : Value}
    (h : ValueRep nodes cs i v) : i < cs.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem thunk_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {v : Ir.Thunk} (h : ThunkRep nodes cs i v) : i < cs.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem instance_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {v : Instance} (h : InstanceRep nodes cs i v) : i < cs.length := by
  cases h
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem frame_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {v : Frame} (h : FrameRep nodes cs i v) : i < cs.length := by
  cases h
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem subject_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {v : Subject} (h : SubjectRep nodes cs i v) : i < cs.length := by
  cases h
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem source_lt {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {i : Nat}
    {v : Source} (h : SourceRep nodes cs i v) : i < cs.length := by
  cases h
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

/-- A cell that is added to a well formed heap, no cell of which is equal to it, with the uniqueness
of its representations. -/
theorem wf_push {nodes : List ir.program.Node} {cs : List eval.heap.Cell} {cell : eval.heap.Cell}
    (hwf : WfHeap nodes cs) (hparts : ∀ j ∈ cellParts cell, j < cs.length)
    (hvalid : CellValid cell) (hrange : CellInRange nodes.length cell)
    (hpath : ∀ j k, j < cs.length → PathRep (cs ++ [cell]) cs.length k →
      PathRep (cs ++ [cell]) j k → False)
    (hval : ∀ j v, j < cs.length → ValueRep nodes (cs ++ [cell]) cs.length v →
      ValueRep nodes (cs ++ [cell]) j v → False)
    (hthunk : ∀ j t, j < cs.length → ThunkRep nodes (cs ++ [cell]) cs.length t →
      ThunkRep nodes (cs ++ [cell]) j t → False)
    (hinst : ∀ j I, j < cs.length → InstanceRep nodes (cs ++ [cell]) cs.length I →
      InstanceRep nodes (cs ++ [cell]) j I → False)
    (hframe : ∀ j Φ, j < cs.length → FrameRep nodes (cs ++ [cell]) cs.length Φ →
      FrameRep nodes (cs ++ [cell]) j Φ → False)
    (hsubj : ∀ j s, j < cs.length → SubjectRep nodes (cs ++ [cell]) cs.length s →
      SubjectRep nodes (cs ++ [cell]) j s → False)
    (hsrc : ∀ j s, j < cs.length → SourceRep nodes (cs ++ [cell]) cs.length s →
      SourceRep nodes (cs ++ [cell]) j s → False) :
    WfHeap nodes (cs ++ [cell]) := by
  obtain ⟨h0, hb, hp, hv, ht, hi, hf, hs, hr, hva, hra⟩ := hwf
  have hlen : (cs ++ [cell]).length = cs.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by
      obtain ⟨c, hc⟩ : ∃ c, cs[0]? = some c := ⟨_, h0⟩
      exact (List.getElem?_eq_some_iff.mp hc).1)]
    exact h0
  · intro i c hic j hj
    by_cases hlt : i < cs.length
    · exact hb i c (getElem?_old hlt hic) j hj
    · have hi' := (List.getElem?_eq_some_iff.mp hic).1
      have : i = cs.length := by omega
      subst this
      have : (cs ++ [cell])[cs.length]? = some cell := by simp
      rw [this] at hic
      cases hic
      exact hparts j hj
  · exact inj_push (R' := fun i k => PathRep (cs ++ [cell]) i k) (R := fun i k => PathRep cs i k)
      (fun i x h => by have := path_lt h; omega) (fun i x hi h => pathDown hb h hi) hp
      (fun j x hj h1 h2 => hpath j x hj h1 h2)
  · exact inj_push (R' := fun i k => ValueRep nodes (cs ++ [cell]) i k)
      (R := fun i k => ValueRep nodes cs i k)
      (fun i x h => by have := value_lt h; omega) (fun i x hi h => repDown hb h hi) hv hval
  · exact inj_push (R' := fun i k => ThunkRep nodes (cs ++ [cell]) i k)
      (R := fun i k => ThunkRep nodes cs i k)
      (fun i x h => by have := thunk_lt h; omega) (fun i x hi h => thunkDown hb h hi) ht hthunk
  · exact inj_push (R' := fun i k => InstanceRep nodes (cs ++ [cell]) i k)
      (R := fun i k => InstanceRep nodes cs i k)
      (fun i x h => by have := instance_lt h; omega) (fun i x hi h => instanceDown hb h hi) hi hinst
  · exact inj_push (R' := fun i k => FrameRep nodes (cs ++ [cell]) i k)
      (R := fun i k => FrameRep nodes cs i k)
      (fun i x h => by have := frame_lt h; omega) (fun i x hi h => frameDown hb h hi) hf hframe
  · exact inj_push (R' := fun i k => SubjectRep nodes (cs ++ [cell]) i k)
      (R := fun i k => SubjectRep nodes cs i k)
      (fun i x h => by have := subject_lt h; omega) (fun i x hi h => subjectDown hb h hi) hs hsubj
  · exact inj_push (R' := fun i k => SourceRep nodes (cs ++ [cell]) i k)
      (R := fun i k => SourceRep nodes cs i k)
      (fun i x h => by have := source_lt h; omega) (fun i x hi h => sourceDown hb h hi) hr hsrc
  · intro i c hic
    by_cases hlt : i < cs.length
    · exact hva i c (getElem?_old hlt hic)
    · have hi' := (List.getElem?_eq_some_iff.mp hic).1
      have : i = cs.length := by omega
      subst this
      have : (cs ++ [cell])[cs.length]? = some cell := by simp
      rw [this] at hic
      cases hic
      exact hvalid
  · intro i c hic
    by_cases hlt : i < cs.length
    · exact hra i c (getElem?_old hlt hic)
    · have hi' := (List.getElem?_eq_some_iff.mp hic).1
      have : i = cs.length := by omega
      subst this
      have : (cs ++ [cell])[cs.length]? = some cell := by simp
      rw [this] at hic
      cases hic
      exact hrange

end Lemma.Link.Lists
