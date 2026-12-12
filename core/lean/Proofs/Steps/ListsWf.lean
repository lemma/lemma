module
public import Proofs.Steps.ListsDown

/-! Package S3: a cell that no old cell equals can be added to a well formed heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link.HeapSpec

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

theorem path_lt {h : eval.heap.Heap} {i : Nat} {k : Key} (hk : PathRep h i k) :
    i < h.cells.val.length := by
  cases hk <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem value_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat} {v : Value}
    (hv : ValueRep nodes h i v) : i < h.cells.val.length := by
  cases hv <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem thunk_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat}
    {v : Ir.Thunk} (hv : ThunkRep nodes h i v) : i < h.cells.val.length := by
  cases hv <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem instance_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat}
    {v : Instance} (hv : InstanceRep nodes h i v) : i < h.cells.val.length := by
  cases hv
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem frame_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat}
    {v : Frame} (hv : FrameRep nodes h i v) : i < h.cells.val.length := by
  cases hv <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem subject_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat}
    {v : Subject} (hv : SubjectRep nodes h i v) : i < h.cells.val.length := by
  cases hv
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem source_lt {nodes : List ir.program.Node} {h : eval.heap.Heap} {i : Nat}
    {v : Source} (hv : SourceRep nodes h i v) : i < h.cells.val.length := by
  cases hv
  exact (List.getElem?_eq_some_iff.mp ‹_›).1

section Extend

variable {h h' : eval.heap.Heap} (he : HeapExtends h h')

include he

/-- The parts of a cell whose ranges lie in chunks are the same in an extension of the heap. -/
theorem cellParts_extend {c : eval.heap.Cell} (hc : CellSpans h c) :
    cellParts h' c = cellParts h c := by
  cases c <;> simp only [cellParts, CellSpans] at hc ⊢
  · rw [he.spanIds hc]
  · rw [he.spanIds hc.2, spanOf_extend he.rows hc.1]
  · rw [spanOf_extend he.args hc]
  · rename_i r
    cases r <;> simp only [reqParts, ReqSpans] at hc ⊢
    all_goals rw [he.spanIds hc]
  · rw [he.spanIds hc]

theorem keyedLayout_extend {o : Nat} {rs : List eval.heap.Row} {vs : List Nat}
    (hk : KeyedLayout h o rs vs) : KeyedLayout h' o rs vs := by
  induction rs generalizing o vs with
  | nil => exact hk
  | cons r rs ih =>
    cases vs with
    | nil => exact hk
    | cons v vs =>
      obtain ⟨h1, h2, h3, h4⟩ := hk
      exact ⟨he.cell h1, h2, h3, ih h4⟩

/-- A valid cell whose ranges lie in chunks is valid in an extension of the heap. -/
theorem cellValid_extend {c : eval.heap.Cell} (hc : CellSpans h c) (hv : CellValid h c) :
    CellValid h' c := by
  cases c <;> simp only [CellValid, CellSpans] at hc hv ⊢
  · obtain ⟨r, hr, hr'⟩ := hv
    exact ⟨r, numberRep_extend he hr, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := hv
    exact ⟨r, numberRep_extend he hr, hr'⟩
  · rw [he.spanIds hc.2, spanOf_extend he.rows hc.1]
    exact keyedLayout_extend he hv
  · rename_i r
    cases r <;> simp only at hv ⊢
    obtain ⟨q, hq, hq'⟩ := hv
    exact ⟨q, numberRep_extend he hq, hq'⟩

/-- A cell in range whose ranges lie in chunks is in range in an extension of the heap. -/
theorem cellInRange_extend {n : Nat} {c : eval.heap.Cell} (hc : CellSpans h c)
    (hr : CellInRange h n c) : CellInRange h' n c := by
  cases c <;> simp only [CellInRange, CellSpans] at hc hr ⊢
  · exact hr
  · exact hr
  · rw [spanOf_extend he.enclosings hc]
    exact hr

end Extend

/-- A cell that is added to a well formed heap, no cell of which is equal to it, with the uniqueness
of its representations: the heap that it is added to is extended by the cell and by the ranges of
the cell, the index of the new heap agrees with its cells, its arrays have few chunks, and every
table with keys has its index. -/
theorem wf_push {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {cell : eval.heap.Cell}
    (hwf : WfHeap nodes h) (he : HeapExtends h h')
    (hcells : h'.cells.val = h.cells.val ++ [cell])
    (hparts : ∀ j ∈ cellParts h' cell, j < h.cells.val.length)
    (hvalid : CellValid h' cell) (hrange : CellInRange h' nodes.length cell)
    (hidx : IndexAgrees h') (hfew : ChunksFew h') (hlook : LookupsAgree h') (hsized : HeapSized h')
    (hview : ∀ (j : Nat) (c : eval.heap.Cell), h.cells.val[j]? = some c →
      eval.heap.view h' c ≠ eval.heap.view h' cell)
    (hpath : ∀ j k, j < h.cells.val.length → PathRep h' h.cells.val.length k →
      PathRep h' j k → False)
    (hval : ∀ j v, j < h.cells.val.length → ValueRep nodes h' h.cells.val.length v →
      ValueRep nodes h' j v → False)
    (hthunk : ∀ j t, j < h.cells.val.length → ThunkRep nodes h' h.cells.val.length t →
      ThunkRep nodes h' j t → False)
    (hinst : ∀ j I, j < h.cells.val.length → InstanceRep nodes h' h.cells.val.length I →
      InstanceRep nodes h' j I → False)
    (hframe : ∀ j Φ, j < h.cells.val.length → FrameRep nodes h' h.cells.val.length Φ →
      FrameRep nodes h' j Φ → False)
    (hsubj : ∀ j s, j < h.cells.val.length → SubjectRep nodes h' h.cells.val.length s →
      SubjectRep nodes h' j s → False)
    (hsrc : ∀ j s, j < h.cells.val.length → SourceRep nodes h' h.cells.val.length s →
      SourceRep nodes h' j s → False)
    (hsrcs : ∀ j ss, j < h.cells.val.length → SourcesRep nodes h' h.cells.val.length ss →
      SourcesRep nodes h' j ss → False) :
    WfHeap nodes h' := by
  have hs := spansIn_of_wf hwf
  obtain ⟨h0, hb, hp, hv, ht, hi, hf, hsj, hr, hrs, hva, hra, hix0, -, hvw, -, -⟩ := hwf
  have hlen : h'.cells.val.length = h.cells.val.length + 1 := by simp [hcells]
  have hnew : ∀ (i : Nat) (c : eval.heap.Cell), h'.cells.val[i]? = some c →
      ¬ i < h.cells.val.length → c = cell := by
    intro i c hic hlt
    have hi' := (List.getElem?_eq_some_iff.mp hic).1
    have : i = h.cells.val.length := by omega
    subst this
    rw [hcells] at hic
    simpa using hic.symm
  refine ⟨he.cell h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hidx, hfew, ?_, hlook, hsized⟩
  · intro i c hic j hj
    by_cases hlt : i < h.cells.val.length
    · have c0 := getElem?_old he.cells hlt hic
      rw [cellParts_extend he (hs _ _ c0)] at hj
      exact hb i c c0 j hj
    · have hi' := (List.getElem?_eq_some_iff.mp hic).1
      cases hnew i c hic hlt
      have := hparts j hj
      omega
  · exact inj_push (R' := fun i k => PathRep h' i k) (R := fun i k => PathRep h i k)
      (fun i x hx => by have := path_lt hx; omega) (fun i x hlt hx => pathDown he hb hx hlt) hp
      (fun j x hj h1 h2 => hpath j x hj h1 h2)
  · exact inj_push (R' := fun i k => ValueRep nodes h' i k) (R := fun i k => ValueRep nodes h i k)
      (fun i x hx => by have := value_lt hx; omega) (fun i x hlt hx => repDown he hb hs hx hlt) hv
      hval
  · exact inj_push (R' := fun i k => ThunkRep nodes h' i k) (R := fun i k => ThunkRep nodes h i k)
      (fun i x hx => by have := thunk_lt hx; omega) (fun i x hlt hx => thunkDown he hb hs hx hlt)
      ht hthunk
  · exact inj_push (R' := fun i k => InstanceRep nodes h' i k)
      (R := fun i k => InstanceRep nodes h i k)
      (fun i x hx => by have := instance_lt hx; omega)
      (fun i x hlt hx => instanceDown he hb hs hx hlt) hi hinst
  · exact inj_push (R' := fun i k => FrameRep nodes h' i k) (R := fun i k => FrameRep nodes h i k)
      (fun i x hx => by have := frame_lt hx; omega) (fun i x hlt hx => frameDown he hb hs hx hlt)
      hf hframe
  · exact inj_push (R' := fun i k => SubjectRep nodes h' i k)
      (R := fun i k => SubjectRep nodes h i k)
      (fun i x hx => by have := subject_lt hx; omega)
      (fun i x hlt hx => subjectDown he hb hs hx hlt) hsj hsubj
  · exact inj_push (R' := fun i k => SourceRep nodes h' i k)
      (R := fun i k => SourceRep nodes h i k)
      (fun i x hx => by have := source_lt hx; omega)
      (fun i x hlt hx => sourceDown he hb hs hx hlt) hr hsrc
  · exact inj_push (R' := fun i k => SourcesRep nodes h' i k)
      (R := fun i k => SourcesRep nodes h i k)
      (fun i x hx => by
        obtain ⟨s, hs0, -⟩ := hx
        have := (List.getElem?_eq_some_iff.mp hs0).1
        omega)
      (fun i x hlt hx => sourcesDown he hb hs hx hlt) hrs hsrcs
  · intro i c hic
    by_cases hlt : i < h.cells.val.length
    · have c0 := getElem?_old he.cells hlt hic
      exact cellValid_extend he (hs _ _ c0) (hva i c c0)
    · cases hnew i c hic hlt
      exact hvalid
  · intro i c hic
    by_cases hlt : i < h.cells.val.length
    · have c0 := getElem?_old he.cells hlt hic
      exact cellInRange_extend he (hs _ _ c0) (hra i c c0)
    · cases hnew i c hic hlt
      exact hrange
  · intro i j ci cj hci hcj hij
    by_cases hi : i < h.cells.val.length <;> by_cases hj : j < h.cells.val.length
    · have c0 := getElem?_old he.cells hi hci
      have c1 := getElem?_old he.cells hj hcj
      obtain ⟨di, hdi⟩ := hash_cell_ok_iff.mp (let ⟨x, hx, _⟩ := hix0.2.2.2 i ci c0; ⟨x, hx⟩)
      obtain ⟨dj, hdj⟩ := hash_cell_ok_iff.mp (let ⟨x, hx, _⟩ := hix0.2.2.2 j cj c1; ⟨x, hx⟩)
      refine hvw i j ci cj c0 c1 ?_
      rw [HeapSpec.view_extend he hdi, HeapSpec.view_extend he hdj] at hij
      rw [hdi, hdj, hij]
    · cases hnew j cj hcj hj
      exact (hview i ci (getElem?_old he.cells hi hci) hij).elim
    · cases hnew i ci hci hi
      exact (hview j cj (getElem?_old he.cells hj hcj) hij.symm).elim
    · have := (List.getElem?_eq_some_iff.mp hci).1
      have := (List.getElem?_eq_some_iff.mp hcj).1
      omega

end Lemma.Link.Lists
