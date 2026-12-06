module
public import Proofs.Steps.PureLoops

/-! Package S1: `dedup` against the Lean (`Sources.dedup`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_forall₂_any {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    l.any p = m.any q := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hx _ ih =>
    simp only [List.any_cons, hpq a b hx, ih]

theorem s1_forall₂_map_left {α β γ : Type} {R : γ → β → Prop} (f : α → γ) {l : List α}
    {m : List β} : List.Forall₂ R (l.map f) m ↔ List.Forall₂ (fun a b => R (f a) b) l m :=
  List.forall₂_map_left_iff

/-- A source id of a related list has a source. -/
theorem s1_forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {x : α} (hx : x ∈ l) : ∃ y, R x y := by
  induction h with
  | nil => simp at hx
  | @cons a b _ _ hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hr⟩
    · exact ih hx

/-- The sources that a rule reads, as the ids and the sources of the Lean. -/
def S1Srcs (nodes : List ir.program.Node) (heap : eval.heap.Heap) (vs : List Usize)
    (ss : List Source) : Prop :=
  List.Forall₂ (fun (x : Usize) (s : Source) => SourceRep nodes heap x.val s) vs ss

theorem s1_srcs_of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Usize}
    {ss : List Source} (h : List.Forall₂ (SourceRep nodes heap) (vs.map (·.val)) ss) :
    S1Srcs nodes heap vs ss := (s1_forall₂_map_left _).mp h

theorem s1_srcs_ids {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : List Usize}
    {ss : List Source} (h : S1Srcs nodes heap vs ss) :
    List.Forall₂ (SourceRep nodes heap) (vs.map (·.val)) ss := (s1_forall₂_map_left _).mpr h

open Classical in
/-- The fold of `Sources.dedup`, from an accumulator. -/
noncomputable def S1DedupFold (acc : List Source) (ss : List Source) : List Source :=
  ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) acc

theorem s1_dedup_fold_eq (ss : List Source) : Sources.dedup ss = S1DedupFold [] ss := rfl

/-- Membership of related items in related lists. -/
theorem s1_mem_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hinj : ∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j)
    {accU : List Usize} {accS : List Source} (hacc : S1Srcs nodes heap accU accS)
    {x : Usize} {s : Source} (hx : SourceRep nodes heap x.val s) : x ∈ accU ↔ s ∈ accS := by
  induction hacc with
  | nil => simp
  | @cons a b _ _ hr _ ih =>
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl (Lists.sourceFun hx hr)
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl (UScalar.eq_of_val_eq (hinj _ _ _ hx hr))
      · exact Or.inr (ih.mpr h)

theorem s1_dedup_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hinj : ∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j)
    {vs : List Usize} {ss : List Source} (h : S1Srcs nodes heap vs ss) :
    ∀ {accU : List Usize} {accS : List Source}, S1Srcs nodes heap accU accS →
      S1Srcs nodes heap (vs.foldl S1Keep accU) (S1DedupFold accS ss) := by
  induction h with
  | nil => intro accU accS hacc; exact hacc
  | @cons x s _ _ hr _ ih =>
    intro accU accS hacc
    simp only [List.foldl_cons, S1DedupFold, S1Keep]
    by_cases hm : x ∈ accU
    · have hm' : s ∈ accS := (s1_mem_iff hinj hacc hr).mp hm
      simp only [hm, hm', ↓reduceIte]
      exact ih hacc
    · have hm' : s ∉ accS := fun h' => hm ((s1_mem_iff hinj hacc hr).mpr h')
      simp only [hm, hm', ↓reduceIte]
      refine ih ?_
      exact List.rel_append hacc (.cons hr .nil)

theorem s1_wf_source_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : WfHeap nodes heap) :
    ∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j := by
  obtain ⟨_, _, _, _, _, _, _, _, hr, _, _⟩ := h
  exact hr

theorem s1_dedup_spec (vs : Slice Usize) (N : Nat) (hN : N + 2 ≤ Usize.max)
    (hsrc : ∀ x ∈ vs.val, x.val < N) :
    eval.outcomes.dedup vs ⦃ r => r.val = vs.val.foldl S1Keep [] ⦄ := by
  unfold eval.outcomes.dedup
  step with s1_seen_new as ⟨seen, hseen⟩
  have := s1_dedup_loop vs (alloc.vec.Vec.new Usize) seen 0#usize N hN hsrc (by simp)
    (by simpa [alloc.vec.Vec.new] using hseen) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  exact spec_mono this (fun r hr => by simpa [alloc.vec.Vec.new] using hr)

theorem pure_dedup : Pure.dedup := by
  intro ctx heap c vs ss henv h
  obtain ⟨_, _, hwf, _, hroom, _⟩ := henv
  have hsrc : ∀ x ∈ vs.val, x.val < heap.cells.val.length := fun x hx => by
    obtain ⟨s, hs⟩ := s1_forall₂_mem (s1_srcs_of h) hx
    exact Lists.source_lt hs
  obtain ⟨out, hout, hp⟩ := s1_spec_exists
    (s1_dedup_spec vs heap.cells.val.length (by unfold HeapRoom at hroom; omega) hsrc)
  refine ⟨out, hout, ?_⟩
  have hr := s1_dedup_rep (s1_wf_source_inj hwf) (s1_srcs_of h) (accU := []) (accS := []) .nil
  rw [s1_dedup_fold_eq]
  have := s1_srcs_ids hr
  rw [← hp] at this
  simpa [ids] using this

end Lemma.Link
