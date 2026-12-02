module
public import Proofs.Steps.PureGets

/-! Package S1: `all_sources`, `needed`, `may_yet`, `strict` of `core/src/eval/outcomes.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A source id: the cell is a source. -/
def S1Pool (cells : List eval.heap.Cell) (x : Usize) : Prop :=
  ∃ j r, cells[x.val]? = some (.Source j r)

theorem s1_nodup_len (l : List Usize) (hnd : l.Nodup) (n : Nat) (hn : 0 < n)
    (hlt : ∀ x ∈ l, x.val < n) (hne : ∀ x ∈ l, x.val ≠ 0) : l.length < n := by
  have hnd' : (l.map (·.val)).Nodup :=
    hnd.map (fun a b h => UScalar.eq_of_val_eq h)
  have hsub : (l.map (·.val)).toFinset ⊆ Finset.Ico 1 n := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hne x hx
    have := hlt x hx
    simp only [Finset.mem_Ico]
    omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd'] at this
  simp at this
  omega

theorem s1_pool_lt {cells : List eval.heap.Cell} (h0 : cells[0]? = some .PathEnd) {x : Usize}
    (h : S1Pool cells x) : x.val < cells.length ∧ x.val ≠ 0 := by
  obtain ⟨j, r, hx⟩ := h
  refine ⟨(List.getElem?_eq_some_iff.mp hx).1, fun h0' => ?_⟩
  rw [h0'] at hx
  rw [h0] at hx
  cases hx

theorem s1_keep_nodup {acc : List Usize} (h : acc.Nodup) (x : Usize) : (S1Keep acc x).Nodup := by
  unfold S1Keep
  split
  · exact h
  · rename_i hx
    rw [List.nodup_append]
    refine ⟨h, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hx ha

theorem s1_all_src_inner {cells : List eval.heap.Cell} (h0 : cells[0]? = some .PathEnd)
    (hcl : cells.length ≤ Usize.max) (ss : Slice Usize) (hss : ∀ x ∈ ss.val, S1Pool cells x)
    (all : alloc.vec.Vec Usize) (hnd : all.val.Nodup) (hall : ∀ x ∈ all.val, S1Pool cells x)
    (j : Usize) (hj : j.val ≤ ss.val.length) :
    eval.outcomes.all_sources_loop0_loop0 all ss j
      ⦃ r => r.val = (ss.val.drop j.val).foldl S1Keep all.val ⦄ := by
  have hpos : 0 < cells.length := by
    obtain ⟨c, hc⟩ : ∃ c, cells[0]? = some c := ⟨_, h0⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hc).1
  unfold eval.outcomes.all_sources_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      ss.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ss.val.length ∧ q.1.val.Nodup ∧ (∀ x ∈ q.1.val, S1Pool cells x) ∧
      (ss.val.drop q.2.val).foldl S1Keep q.1.val = (ss.val.drop j.val).foldl S1Keep all.val)
  · rintro ⟨kp, k⟩ ⟨hk, hnd', hpool, hq⟩
    simp only at hk hnd' hpool hq ⊢
    unfold eval.outcomes.all_sources_loop0_loop0.body
    by_cases hlt : k < Slice.len ss
    · have hlt' : k.val < ss.val.length := by have := Slice.len_val ss; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hxm : x ∈ ss.val := by rw [hx]; exact List.getElem_mem hlt'
      have hd : ss.val.drop k.val = x :: ss.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      step with s1_has as ⟨b, hb⟩
      by_cases hbb : b = true
      · simp only [hbb, ↓reduceIte, bind_ok]
        step as ⟨k', hk'⟩
        have hxin : x ∈ kp.val := by simpa [s1_deref_val] using hb.mp hbb
        refine ⟨by scalar_tac, hnd', hpool, ?_, by scalar_tac⟩
        rw [hk', ← hq, hd, List.foldl_cons]
        simp [S1Keep, hxin]
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte]
        have hxin : x ∉ kp.val := fun h => hbb (hb.mpr (by simpa [s1_deref_val] using h))
        have hlenk : kp.val.length < Usize.max := by
          have := s1_nodup_len (kp.val) hnd' cells.length hpos
            (fun y hy => (s1_pool_lt h0 (hpool y hy)).1) (fun y hy => (s1_pool_lt h0 (hpool y hy)).2)
          omega
        step as ⟨kp', hkp'⟩
        step as ⟨k', hk'⟩
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · rw [hkp']
          have := s1_keep_nodup hnd' x
          simpa [S1Keep, hxin] using this
        · intro y hy
          rw [hkp'] at hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hpool y hy
          · exact hss _ hxm
        · rw [hk', hkp', ← hq, hd, List.foldl_cons]
          simp [S1Keep, hxin]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = ss.val.length := by have := Slice.len_val ss; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hj, hnd, hall, rfl⟩

/-- The ids of the sources of a Rust outcome. -/
def S1OutSrcs : eval.outcome.Outcome → List Usize
  | .Val _ => []
  | .Violation v => v.val

theorem s1_sources_of (o : eval.outcome.Outcome) :
    eval.outcomes.sources_of o ⦃ r => r.val = S1OutSrcs o ⦄ := by
  cases o with
  | Val v => simp only [eval.outcomes.sources_of, S1OutSrcs, spec_ok]; rfl
  | Violation v => simp [eval.outcomes.sources_of, S1OutSrcs, alloc.vec.Vec.deref]

theorem s1_foldl_keep (P : Usize → Prop) : ∀ (xs acc : List Usize), acc.Nodup → (∀ x ∈ acc, P x) →
    (∀ x ∈ xs, P x) → (xs.foldl S1Keep acc).Nodup ∧ ∀ x ∈ xs.foldl S1Keep acc, P x
  | [], acc, hnd, hp, _ => ⟨hnd, hp⟩
  | x :: xs, acc, hnd, hp, hx => by
    rw [List.foldl_cons]
    apply s1_foldl_keep P xs (S1Keep acc x) (s1_keep_nodup hnd x)
    · intro y hy
      unfold S1Keep at hy
      split at hy
      · exact hp y hy
      · simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hp y hy
        · exact hx _ (by simp)
    · intro y hy; exact hx y (by simp [hy])

theorem s1_all_sources_loop {cells : List eval.heap.Cell} (h0 : cells[0]? = some .PathEnd)
    (hcl : cells.length ≤ Usize.max) (os : Slice eval.outcome.Outcome)
    (hos : ∀ o ∈ os.val, ∀ x ∈ S1OutSrcs o, S1Pool cells x)
    (all : alloc.vec.Vec Usize) (hnd : all.val.Nodup) (hall : ∀ x ∈ all.val, S1Pool cells x)
    (i : Usize) (hi : i.val ≤ os.val.length) :
    eval.outcomes.all_sources_loop0 os all i
      ⦃ r => r.val = ((os.val.drop i.val).flatMap S1OutSrcs).foldl S1Keep all.val ⦄ := by
  unfold eval.outcomes.all_sources_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      os.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ os.val.length ∧ q.1.val.Nodup ∧ (∀ x ∈ q.1.val, S1Pool cells x) ∧
      ((os.val.drop q.2.val).flatMap S1OutSrcs).foldl S1Keep q.1.val =
        ((os.val.drop i.val).flatMap S1OutSrcs).foldl S1Keep all.val)
  · rintro ⟨kp, k⟩ ⟨hk, hnd', hpool, hq⟩
    simp only at hk hnd' hpool hq ⊢
    unfold eval.outcomes.all_sources_loop0.body
    by_cases hlt : k < Slice.len os
    · have hlt' : k.val < os.val.length := by have := Slice.len_val os; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨o, ho⟩
      have hom : o ∈ os.val := by rw [ho]; exact List.getElem_mem hlt'
      have hd : os.val.drop k.val = o :: os.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', ho]
      step with s1_sources_of o as ⟨ss, hss⟩
      have hssp : ∀ x ∈ ss.val, S1Pool cells x := by
        rw [hss]; exact hos o hom
      step with s1_all_src_inner h0 hcl ss hssp kp hnd' hpool 0#usize (by simp) as ⟨kp', hkp'⟩
      step as ⟨k', hk'⟩
      have hfold : (S1OutSrcs o).foldl S1Keep kp.val = kp'.val := by
        rw [hkp', hss]; simp
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [← hfold]
        exact (s1_foldl_keep (S1Pool cells) (S1OutSrcs o) kp.val hnd' hpool (hos o hom)).1
      · rw [← hfold]
        exact (s1_foldl_keep (S1Pool cells) (S1OutSrcs o) kp.val hnd' hpool (hos o hom)).2
      · rw [hk', ← hq, hd, List.flatMap_cons, List.foldl_append, hfold]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = os.val.length := by have := Slice.len_val os; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hnd, hall, rfl⟩

theorem s1_violation_of {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (v : alloc.vec.Vec Usize) {ss : List Source} (h : S1Srcs nodes cells v.val ss) :
    eval.outcomes.violation_of v ⦃ r => OptOutcomeRep nodes cells r (violationOf ss) ⦄ := by
  unfold eval.outcomes.violation_of
  have hlen : v.val.length = ss.length := h.length_eq
  by_cases hs : ss = []
  · subst hs
    have : v.val.length = 0 := by simpa using hlen
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, this, violationOf, OptOutcomeRep]
  · have : ¬ v.val.length = 0 := by
      intro h0; apply hs; simpa [h0] using hlen.symm
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, this, violationOf, hs, OptOutcomeRep]
    exact .violation hs (s1_srcs_ids h)

theorem s1_outcomes_srcs {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes cells) os os') :
    S1Srcs nodes cells (os.flatMap S1OutSrcs) (os'.flatMap Outcome.sources) := by
  induction h with
  | nil => exact .nil
  | @cons o x _ _ ho _ ih =>
    simp only [List.flatMap_cons]
    refine List.rel_append ?_ ih
    cases ho with
    | val _ => exact .nil
    | violation hne hv => exact s1_srcs_of hv

theorem s1_outcomes_pool {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes cells) os os') :
    ∀ o ∈ os, ∀ x ∈ S1OutSrcs o, S1Pool cells x := by
  intro o ho x hx
  obtain ⟨y, hy⟩ := s1_forall₂_mem h ho
  cases hy with
  | val _ => simp [S1OutSrcs] at hx
  | violation hne hv =>
    simp only [S1OutSrcs] at hx
    obtain ⟨s, hs⟩ := s1_forall₂_mem (s1_srcs_of hv) hx
    cases hs with
    | mk hc _ _ => exact ⟨_, _, hc⟩

theorem s1_all_sources {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap.cells.val) os.val os') :
    eval.outcomes.all_sources os ⦃ r =>
      S1Srcs nodes heap.cells.val r.val (Sources.dedup (os'.flatMap Outcome.sources)) ⦄ := by
  unfold eval.outcomes.all_sources
  have hcl : heap.cells.val.length ≤ Usize.max := heap.cells.property
  have := s1_all_sources_loop hwf.1 hcl os (s1_outcomes_pool h) (alloc.vec.Vec.new Usize)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) 0#usize (by simp)
  refine spec_mono this (fun r hr => ?_)
  rw [hr, s1_dedup_fold_eq]
  simpa [alloc.vec.Vec.new] using
    s1_dedup_rep (s1_wf_source_inj hwf) (s1_outcomes_srcs h) (accU := []) (accS := []) .nil

theorem pure_needed : Pure.needed := by
  intro ctx heap c os os' henv h
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨all, hall, hsr⟩ := s1_spec_exists (s1_all_sources hwf os h)
  obtain ⟨out, hout, hids⟩ := pure_sourcesNeeded ctx heap c (alloc.vec.Vec.deref all) _
    ⟨‹_›, ‹_›, hwf, ‹_›⟩ (by rw [s1_deref_val]; exact s1_srcs_ids hsr)
  have hv := s1_violation_of (nodes := ctx.program.exprs.nodes.val) (cells := heap.cells.val) out
    (ss := Sources.needed (Sources.dedup (os'.flatMap Outcome.sources)))
    (s1_srcs_of (by simpa [ids] using hids))
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists hv
  refine ⟨r, ?_, hrr⟩
  unfold eval.outcomes.needed
  simp only [hall, hout, bind_ok]
  exact hr

theorem pure_mayYet : Pure.mayYet := by
  intro ctx heap c os os' henv h
  obtain ⟨_, _, hwf, _⟩ := henv
  obtain ⟨all, hall, hsr⟩ := s1_spec_exists (s1_all_sources hwf os h)
  obtain ⟨out, hout, hids⟩ := pure_sourcesMayYet ctx heap c (alloc.vec.Vec.deref all) _
    ⟨‹_›, ‹_›, hwf, ‹_›⟩ (by rw [s1_deref_val]; exact s1_srcs_ids hsr)
  have hv := s1_violation_of (nodes := ctx.program.exprs.nodes.val) (cells := heap.cells.val) out
    (ss := Sources.mayYet (Sources.dedup (os'.flatMap Outcome.sources)))
    (s1_srcs_of (by simpa [ids] using hids))
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists hv
  refine ⟨r, ?_, hrr⟩
  unfold eval.outcomes.may_yet
  simp only [hall, hout, bind_ok]
  exact hr

theorem s1_vals_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes cells) os os') (hall : ∀ o ∈ os, S1IsVal o = true) :
    ∃ xs, os'.mapM Outcome.value? = some xs ∧
      List.Forall₂ (ValueRep nodes cells) ((os.filterMap S1ValOf).map (·.val)) xs := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons o x _ _ ho _ ih =>
    cases ho with
    | @val v xv hv =>
      obtain ⟨xs, hxs, hr⟩ := ih (fun o' ho' => hall o' (by simp [ho']))
      refine ⟨xv :: xs, ?_, ?_⟩
      · simp [List.mapM_cons, Outcome.value?, hxs]
      · simp only [List.filterMap_cons, S1ValOf, List.map_cons]
        exact .cons hv hr
    | @violation v ss hne hv =>
      have := hall (eval.outcome.Outcome.Violation v) (by simp)
      simp [S1IsVal] at this

theorem s1_isval_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes cells) os os') :
    (∀ o ∈ os, S1IsVal o = true) ↔ os'.all Outcome.IsVal = true := by
  induction h with
  | nil => simp
  | @cons o x _ _ ho _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.all_cons, Bool.and_eq_true]
    rw [ih]
    cases ho <;> simp [S1IsVal, Outcome.IsVal]

open Classical in
theorem s1_dedup_mem (ss : List Source) : ∀ (acc : List Source), ∀ x, x ∈ acc ∨ x ∈ ss →
    x ∈ S1DedupFold acc ss := by
  induction ss with
  | nil => intro acc x hx; simpa [S1DedupFold] using hx.resolve_right (by simp)
  | cons s ss ih =>
    intro acc x hx
    unfold S1DedupFold
    rw [List.foldl_cons]
    have hmem : x ∈ (if s ∈ acc then acc else acc ++ [s]) ∨ x ∈ ss := by
      rcases hx with hx | hx
      · left
        by_cases hs : s ∈ acc
        · simp [hs, hx]
        · simp [hs, hx]
      · rcases List.mem_cons.mp hx with rfl | hx
        · left
          by_cases hs : x ∈ acc
          · simp [hs]
          · simp [hs]
        · right; exact hx
    exact ih _ x hmem

theorem s1_needed_some (os' : List Outcome) (h : ∃ o ∈ os', ¬ Outcome.IsVal o = true) :
    ∃ o, Outcome.needed os' = some o := by
  obtain ⟨o, ho, hn⟩ := h
  have hne : ∃ s, s ∈ os'.flatMap Outcome.sources := by
    cases o with
    | val v => simp [Outcome.IsVal] at hn
    | violation S hS =>
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
      exact ⟨s, List.mem_flatMap.mpr ⟨_, ho, by simpa [Outcome.sources] using hs⟩⟩
  obtain ⟨s, hs⟩ := hne
  have hd : s ∈ Sources.dedup (os'.flatMap Outcome.sources) := by
    rw [s1_dedup_fold_eq]
    exact s1_dedup_mem _ [] s (Or.inr hs)
  unfold Outcome.needed violationOf
  have hne : Sources.needed (Sources.dedup (os'.flatMap Outcome.sources)) ≠ [] := by
    unfold Sources.needed
    split
    · rename_i hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      intro hnil
      have : x ∈ (Sources.dedup (os'.flatMap Outcome.sources)).filter Source.IsFinal :=
        List.mem_filter.mpr ⟨hx, hxf⟩
      rw [hnil] at this
      simp at this
    · intro hnil
      rw [hnil] at hd
      simp at hd
  simp [hne]

theorem pure_strict : Pure.strict := by
  intro ctx heap c os os' henv h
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
    obtain ⟨r, hr, hrr⟩ := pure_needed ctx heap c os os' henv' h
    simp only [hbb, Bool.false_eq_true, ↓reduceIte]
    rw [hr]
    cases r with
    | none => simp [OptOutcomeRep, ho] at hrr
    | some o1 =>
      simp only [bind_ok]
      refine ⟨.Violation o1, rfl, hnot', hrr⟩

theorem s1_mayYet_some (os' : List Outcome) (h : ∃ o ∈ os', ¬ Outcome.IsVal o = true) :
    ∃ o, Outcome.mayYet os' = some o := by
  obtain ⟨o, ho, hn⟩ := h
  have hne : ∃ s, s ∈ os'.flatMap Outcome.sources := by
    cases o with
    | val v => simp [Outcome.IsVal] at hn
    | violation S hS =>
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
      exact ⟨s, List.mem_flatMap.mpr ⟨_, ho, by simpa [Outcome.sources] using hs⟩⟩
  obtain ⟨s, hs⟩ := hne
  have hd : s ∈ Sources.dedup (os'.flatMap Outcome.sources) := by
    rw [s1_dedup_fold_eq]
    exact s1_dedup_mem _ [] s (Or.inr hs)
  unfold Outcome.mayYet violationOf
  have hne : Sources.mayYet (Sources.dedup (os'.flatMap Outcome.sources)) ≠ [] := by
    unfold Sources.mayYet
    split
    · rename_i hany
      obtain ⟨x, hx, hxf⟩ := List.any_eq_true.mp hany
      intro hnil
      have : x ∈ (Sources.dedup (os'.flatMap Outcome.sources)).filter (fun s => !s.IsFinal) :=
        List.mem_filter.mpr ⟨hx, hxf⟩
      rw [hnil] at this
      simp at this
    · intro hnil
      rw [hnil] at hd
      simp at hd
  simp [hne]

end Lemma.Link
