module
public import Proofs.Steps.PureLoops

/-! Package S1: `dedup`, `sources_needed`, `sources_may_yet` against the Lean (`Sources.dedup`,
`Sources.needed`, `Sources.mayYet`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- Filtering related lists by predicates that agree on related items. -/
theorem s1_forall₂_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    List.Forall₂ R (l.filter p) (m.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ hx _ ih =>
    simp only [List.filter_cons, hpq a b hx]
    split
    · exact .cons hx ih
    · exact ih

theorem s1_forall₂_any {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    l.any p = m.any q := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hx _ ih =>
    simp only [List.any_cons, hpq a b hx, ih]

/-- The finality of the source cell `x` of a heap. -/
def S1Final (cells : List eval.heap.Cell) (x : Usize) : Bool :=
  match cells[x.val]? with
  | some (.Source _ .Present) => false
  | some (.Source _ _) => true
  | _ => false

theorem s1_is_final_cell (heap : eval.heap.Heap) (x j : Usize) (r : eval.heap.Req)
    (h : heap.cells.val[x.val]? = some (.Source j r)) :
    eval.outcomes.is_final heap x = ok (S1Final heap.cells.val x) := by
  unfold eval.outcomes.is_final
  rw [given_index_cell heap x _ h]
  simp only [bind_ok]
  cases r <;> simp [S1Final, h]

theorem s1_final_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {x : Usize}
    {s : Source} (h : SourceRep nodes cells x.val s) : S1Final cells x = s.IsFinal := by
  cases h with
  | @mk j r sj q hc hs hr =>
    cases r <;> cases q <;> simp_all [S1Final, Source.IsFinal, ReqRep]

theorem s1_is_final_rep (heap : eval.heap.Heap) {nodes : List ir.program.Node} {x : Usize}
    {s : Source} (h : SourceRep nodes heap.cells.val x.val s) :
    eval.outcomes.is_final heap x = ok s.IsFinal := by
  have hf := s1_final_rep h
  cases h with
  | @mk j r sj q hc hs hr =>
    rw [s1_is_final_cell heap x j r hc, hf]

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
def S1Srcs (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (vs : List Usize)
    (ss : List Source) : Prop :=
  List.Forall₂ (fun (x : Usize) (s : Source) => SourceRep nodes cells x.val s) vs ss

theorem s1_srcs_of {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {vs : List Usize}
    {ss : List Source} (h : List.Forall₂ (SourceRep nodes cells) (vs.map (·.val)) ss) :
    S1Srcs nodes cells vs ss := (s1_forall₂_map_left _).mp h

theorem s1_srcs_ids {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {vs : List Usize}
    {ss : List Source} (h : S1Srcs nodes cells vs ss) :
    List.Forall₂ (SourceRep nodes cells) (vs.map (·.val)) ss := (s1_forall₂_map_left _).mpr h

theorem s1_is_final_all (heap : eval.heap.Heap) {nodes : List ir.program.Node} {vs : List Usize}
    {ss : List Source} (h : S1Srcs nodes heap.cells.val vs ss) :
    ∀ x ∈ vs, eval.outcomes.is_final heap x = ok (S1Final heap.cells.val x) := by
  intro x hx
  obtain ⟨s, hs⟩ := s1_forall₂_mem h hx
  rw [s1_is_final_rep heap hs, s1_final_rep hs]

theorem s1_sources_by_finality (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (vs : Slice Usize) {ss : List Source} (h : S1Srcs nodes heap.cells.val vs.val ss)
    (fin : Bool) :
    (do
      let b ← eval.outcomes.some_source_with_finality heap vs fin
      if b then eval.outcomes.sources_with_finality heap vs fin else eval.copies.copy_ids vs)
    ⦃ out => S1Srcs nodes heap.cells.val out.val
      (if ss.any (fun s => s.IsFinal == fin) then ss.filter (fun s => s.IsFinal == fin) else ss) ⦄ := by
  have hP := s1_is_final_all heap h
  have hany : vs.val.any (fun x => S1Final heap.cells.val x == fin) =
      ss.any (fun s => s.IsFinal == fin) :=
    s1_forall₂_any (fun a b hab => by rw [s1_final_rep hab]) h
  have hsome := s1_some_source_loop heap vs fin (S1Final heap.cells.val) hP false 0#usize (by simp)
  unfold eval.outcomes.some_source_with_finality
  step with hsome as ⟨b, hb⟩
  by_cases hbb : b = true
  · have hex : vs.val.any (fun x => S1Final heap.cells.val x == fin) = true := by
      have := hb.mp hbb
      simp at this
      obtain ⟨x, hx, hxp⟩ := this
      simp only [List.any_eq_true, beq_iff_eq]
      exact ⟨x, hx, hxp⟩
    rw [hany] at hex
    simp only [hbb, ↓reduceIte, hex]
    unfold eval.outcomes.sources_with_finality
    have hl := s1_with_finality_loop heap vs fin (S1Final heap.cells.val) hP
      (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with hl as ⟨out, hout⟩
    have hnew : (alloc.vec.Vec.new Usize).val = [] := rfl
    rw [hnew] at hout
    rw [hout]
    simp only [List.nil_append, List.drop_zero]
    unfold S1Srcs
    exact s1_forall₂_filter (fun a b hab => by
      rw [s1_final_rep hab]; cases b.IsFinal <;> cases fin <;> rfl) h
  · have hex : ss.any (fun s => s.IsFinal == fin) = false := by
      rw [← hany]
      by_contra hcon
      have hcon' : vs.val.any (fun x => S1Final heap.cells.val x == fin) = true := by simpa using hcon
      simp only [List.any_eq_true, beq_iff_eq] at hcon'
      obtain ⟨x, hx, hxp⟩ := hcon'
      exact hbb (hb.mpr (Or.inr ⟨x, by simpa using hx, hxp⟩))
    simp only [hbb, Bool.false_eq_true, ↓reduceIte, hex]
    step with s1_copy_ids vs as ⟨out, hout⟩
    unfold S1Srcs
    rw [hout]
    exact h

theorem pure_sourcesNeeded : Pure.sourcesNeeded := by
  intro ctx heap c vs ss _ h
  have hs := s1_sources_by_finality heap vs (s1_srcs_of h) true
  obtain ⟨out, hout, hp⟩ := s1_spec_exists hs
  refine ⟨out, ?_, ?_⟩
  · unfold eval.outcomes.sources_needed
    exact hout
  · have := s1_srcs_ids hp
    simpa [Sources.needed, ids] using this

theorem pure_sourcesMayYet : Pure.sourcesMayYet := by
  intro ctx heap c vs ss _ h
  have hs := s1_sources_by_finality heap vs (s1_srcs_of h) false
  obtain ⟨out, hout, hp⟩ := s1_spec_exists hs
  refine ⟨out, ?_, ?_⟩
  · unfold eval.outcomes.sources_may_yet
    exact hout
  · have := s1_srcs_ids hp
    simpa [Sources.mayYet, ids] using this

open Classical in
/-- The fold of `Sources.dedup`, from an accumulator. -/
noncomputable def S1DedupFold (acc : List Source) (ss : List Source) : List Source :=
  ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) acc

theorem s1_dedup_fold_eq (ss : List Source) : Sources.dedup ss = S1DedupFold [] ss := rfl

/-- Membership of related items in related lists. -/
theorem s1_mem_iff {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hinj : ∀ i j s, SourceRep nodes cells i s → SourceRep nodes cells j s → i = j)
    {accU : List Usize} {accS : List Source} (hacc : S1Srcs nodes cells accU accS)
    {x : Usize} {s : Source} (hx : SourceRep nodes cells x.val s) : x ∈ accU ↔ s ∈ accS := by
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

theorem s1_dedup_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hinj : ∀ i j s, SourceRep nodes cells i s → SourceRep nodes cells j s → i = j)
    {vs : List Usize} {ss : List Source} (h : S1Srcs nodes cells vs ss) :
    ∀ {accU : List Usize} {accS : List Source}, S1Srcs nodes cells accU accS →
      S1Srcs nodes cells (vs.foldl S1Keep accU) (S1DedupFold accS ss) := by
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

theorem s1_wf_source_inj {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (h : WfHeap nodes cells) :
    ∀ i j s, SourceRep nodes cells i s → SourceRep nodes cells j s → i = j := by
  obtain ⟨_, _, _, _, _, _, _, _, hr, _, _⟩ := h
  exact hr

theorem s1_dedup_spec (vs : Slice Usize) :
    eval.outcomes.dedup vs ⦃ r => r.val = vs.val.foldl S1Keep [] ⦄ := by
  unfold eval.outcomes.dedup
  have := s1_dedup_loop vs (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  exact spec_mono this (fun r hr => by simpa [alloc.vec.Vec.new] using hr)

theorem pure_dedup : Pure.dedup := by
  intro ctx heap c vs ss henv h
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨out, hout, hp⟩ := s1_spec_exists (s1_dedup_spec vs)
  refine ⟨out, hout, ?_⟩
  have hr := s1_dedup_rep (s1_wf_source_inj hwf) (s1_srcs_of h) (accU := []) (accS := []) .nil
  rw [s1_dedup_fold_eq]
  have := s1_srcs_ids hr
  rw [← hp] at this
  simpa [ids] using this

end Lemma.Link
