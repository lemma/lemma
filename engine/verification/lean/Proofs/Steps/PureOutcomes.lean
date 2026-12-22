module
public import Proofs.Steps.PureGets
public import Proofs.Steps.ListsIntern
public import Proofs.Steps.HeapReads

/-! `sources_of`, `all_sources`, `violation_of`, `combined`, `strict` of
`engine/src/core/eval/outcomes.rs`. A violation is a cell of the heap (`SourcesRep`), so `violation_of`,
and the functions that use it, intern a cell (`intern_violation_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_spec_exists_pair {α β : Type} {x : Result (α × β)} {p : α → β → Prop}
    (h : x ⦃ a b => p a b ⦄) : ∃ a b, x = ok (a, b) ∧ p a b := by
  obtain ⟨⟨a, b⟩, hr, hp⟩ := s1_spec_exists (p := uncurry' p) h
  exact ⟨a, b, hr, by simpa [uncurry'] using hp⟩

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

abbrev directSources := plan.occurrences.Direct.Insts.Lemma_irEvalOutcomesSourceBuffer

theorem s1_all_src_inner {cells : List eval.heap.Cell} (h0 : cells[0]? = some .PathEnd)
    (hcl : cells.length + 2 ≤ Usize.max) (ss : Slice Usize) (hss : ∀ x ∈ ss.val, S1Pool cells x)
    (all : alloc.vec.Vec Usize) (seen : eval.table.KeyTable) (hs : S1Seen seen all.val)
    (hnd : all.val.Nodup) (hall : ∀ x ∈ all.val, S1Pool cells x)
    (j : Usize) (hj : j.val ≤ ss.val.length) :
    eval.outcomes.merge_sources_loop directSources all seen ss () j
      ⦃ r => ∃ all' seen', r = (.Ok (),all',seen',()) ∧ all'.val = (ss.val.drop j.val).foldl S1Keep all.val ∧
        S1Seen seen' all'.val ⦄ := by
  have hpos : 0 < cells.length := by
    obtain ⟨c, hc⟩ : ∃ c, cells[0]? = some c := ⟨_, h0⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hc).1
  unfold eval.outcomes.merge_sources_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × eval.table.KeyTable × plan.occurrences.Direct × Usize) =>
      ss.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ss.val.length ∧ S1Seen q.2.1 q.1.val ∧ q.1.val.Nodup ∧
      (∀ x ∈ q.1.val, S1Pool cells x) ∧
      (ss.val.drop q.2.2.2.val).foldl S1Keep q.1.val = (ss.val.drop j.val).foldl S1Keep all.val)
  · rintro ⟨kp, sn, token, k⟩ ⟨hk, hsn, hnd', hpool, hq⟩
    cases token
    simp only at hk hsn hnd' hpool hq ⊢
    unfold eval.outcomes.merge_sources_loop.body
    by_cases hlt : ¬ k ≥ Slice.len ss
    · have hlt' : k.val < ss.val.length := by have := Slice.len_val ss; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hxm : x ∈ ss.val := by rw [hx]; exact List.getElem_mem hlt'
      have hd : ss.val.drop k.val = x :: ss.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      have hlenk : kp.val.length < cells.length :=
        s1_nodup_len (kp.val) hnd' cells.length hpos
          (fun y hy => (s1_pool_lt h0 (hpool y hy)).1) (fun y hy => (s1_pool_lt h0 (hpool y hy)).2)
      obtain ⟨⟨b,sn'⟩,ins,hb,hsn'⟩ := spec_imp_exists (s1_seen_insert sn kp.val x hsn (by omega))
      simp only [
        plan.occurrences.Direct.Insts.Lemma_irEvalOutcomesSourceBuffer.remember,
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,ins,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have hkeep : ∀ y ∈ S1Keep kp.val x, S1Pool cells y := fun y hy => by
        rcases s1_mem_keep hy with h | rfl
        · exact hpool y h
        · exact hss _ hxm
      by_cases hbb : b = true
      · simp only [hbb, ↓reduceIte]
        have hxin : x ∉ kp.val := hb.mp hbb
        step as ⟨kp', hkp'⟩
        step as ⟨k', hk'⟩
        have hk2 : kp'.val = S1Keep kp.val x := by simp [S1Keep, hxin, hkp']
        refine ⟨by scalar_tac, by rw [hk2]; exact hsn', by rw [hk2]; exact s1_keep_nodup hnd' x,
          by rw [hk2]; exact hkeep, ?_, by scalar_tac⟩
        rw [hk', ← hq, hd, List.foldl_cons, hk2]
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte]
        have hxin : x ∈ kp.val := by
          by_contra h
          exact hbb (hb.mpr h)
        have hk2 : S1Keep kp.val x = kp.val := by simp [S1Keep, hxin]
        step as ⟨k', hk'⟩
        refine ⟨by scalar_tac, by rw [← hk2]; exact hsn', hnd', hpool, ?_, by scalar_tac⟩
        rw [hk', ← hq, hd, List.foldl_cons, hk2]
    · rw [not_not] at hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = ss.val.length := by have := Slice.len_val ss; scalar_tac
      refine ⟨_,_,rfl,?_, hsn⟩
      rw [← hq, this]; simp
  · exact ⟨hj, hs, hnd, hall, rfl⟩

/-- The ids of the sources of a Rust outcome: those of its violation cell. -/
def S1OutSrcs (heap : eval.heap.Heap) : eval.outcome.Outcome → List Usize
  | .Val _ => []
  | .Violation v => match heap.cells.val[v.val]? with
    | some (.Violation s) => spanOf heap.ids.val s
    | _ => []

/-- An outcome whose sources `sources_of` reads: a value, or the id of a violation cell whose range
lies in a chunk. -/
def S1OutOk (heap : eval.heap.Heap) : eval.outcome.Outcome → Prop
  | .Val _ => True
  | .Violation v => ∃ s, heap.cells.val[v.val]? = some (.Violation s) ∧ SpanIn heap.ids.val s

theorem s1_sources_of (heap : eval.heap.Heap) (o : eval.outcome.Outcome) (ho : S1OutOk heap o) :
    eval.outcomes.sources_of heap o ⦃ r => r.val = S1OutSrcs heap o ⦄ := by
  cases o with
  | Val v => simp only [eval.outcomes.sources_of, S1OutSrcs, spec_ok]; rfl
  | Violation v =>
    obtain ⟨s, hc, hin⟩ := ho
    simp only [eval.outcomes.sources_of, eval.heap.Heap.sources_of]
    rw [given_index_cell heap v _ hc, bind_ok]
    simp only [S1OutSrcs, hc]
    exact range_of_deref_spec heap.ids s hin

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

theorem s1_all_sources_loop {heap : eval.heap.Heap} (h0 : heap.cells.val[0]? = some .PathEnd)
    (hcl : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) (hok : ∀ o ∈ os.val, S1OutOk heap o)
    (hos : ∀ o ∈ os.val, ∀ x ∈ S1OutSrcs heap o, S1Pool heap.cells.val x)
    (all : alloc.vec.Vec Usize) (seen : eval.table.KeyTable) (hs : S1Seen seen all.val)
    (hnd : all.val.Nodup) (hall : ∀ x ∈ all.val, S1Pool heap.cells.val x)
    (i : Usize) (hi : i.val ≤ os.val.length) :
    eval.outcomes.try_sources_loop directSources heap os () all seen i
      ⦃ out => ∃ r, out = (.Ok r,()) ∧ r.val = ((os.val.drop i.val).flatMap (S1OutSrcs heap)).foldl S1Keep all.val ⦄ := by
  unfold eval.outcomes.try_sources_loop
  apply loop.spec_decr_nat
    (measure := fun (q : plan.occurrences.Direct × alloc.vec.Vec Usize × eval.table.KeyTable × Usize) =>
      os.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ os.val.length ∧ S1Seen q.2.2.1 q.2.1.val ∧ q.2.1.val.Nodup ∧
      (∀ x ∈ q.2.1.val, S1Pool heap.cells.val x) ∧
      ((os.val.drop q.2.2.2.val).flatMap (S1OutSrcs heap)).foldl S1Keep q.2.1.val =
        ((os.val.drop i.val).flatMap (S1OutSrcs heap)).foldl S1Keep all.val)
  · rintro ⟨token, kp, sn, k⟩ ⟨hk, hsn, hnd', hpool, hq⟩
    cases token
    simp only at hk hsn hnd' hpool hq ⊢
    unfold eval.outcomes.try_sources_loop.body
    by_cases hlt : ¬ k ≥ Slice.len os
    · have hlt' : k.val < os.val.length := by have := Slice.len_val os; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨o, ho⟩
      have hom : o ∈ os.val := by rw [ho]; exact List.getElem_mem hlt'
      have hd : os.val.drop k.val = o :: os.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', ho]
      step with s1_sources_of heap o (hok o hom) as ⟨ss, hss⟩
      have hssp : ∀ x ∈ ss.val, S1Pool heap.cells.val x := by
        rw [hss]; exact hos o hom
      obtain ⟨_,merge,kp',sn',rfl,hkp',hsn'⟩ := spec_imp_exists
        (s1_all_src_inner h0 hcl ss hssp kp sn hsn hnd' hpool 0#usize (by simp))
      simp only [eval.outcomes.merge_sources,merge,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k', hk'⟩
      have hfold : (S1OutSrcs heap o).foldl S1Keep kp.val = kp'.val := by
        rw [hkp', hss]; simp
      refine ⟨by scalar_tac, hsn', ?_, ?_, ?_, by scalar_tac⟩
      · rw [← hfold]
        exact (s1_foldl_keep (S1Pool heap.cells.val) (S1OutSrcs heap o) kp.val hnd' hpool
          (hos o hom)).1
      · rw [← hfold]
        exact (s1_foldl_keep (S1Pool heap.cells.val) (S1OutSrcs heap o) kp.val hnd' hpool
          (hos o hom)).2
      · rw [hk', ← hq, hd, List.flatMap_cons, List.foldl_append, hfold]
    · rw [not_not] at hlt
      simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = os.val.length := by have := Slice.len_val os; scalar_tac
      refine ⟨_,rfl,?_⟩
      rw [← hq, this]; simp
  · exact ⟨hi, hs, hnd, hall, rfl⟩

/-- `violation_of`: none for no sources, otherwise the id of a violation cell of them. -/
theorem s1_violation_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (v : Slice Usize) {ss : List Source} (h : S1Srcs nodes heap v.val ss) (hnd : v.val.Nodup) :
    eval.outcomes.violation_of heap v ⦃ r heap' =>
      Lists.Grew nodes heap heap' 1 ∧ OptOutcomeRep nodes heap' r (violationOf ss) ⦄ := by
  unfold eval.outcomes.violation_of
  have hlen : v.val.length = ss.length := h.length_eq
  by_cases hs : ss = []
  · subst hs
    have : v.val.length = 0 := by simpa using hlen
    simp [core.slice.Slice.is_empty, this, violationOf, OptOutcomeRep, (Lists.Grew.refl hwf).mono (by omega)]
  · have : ¬ v.val.length = 0 := by
      intro h0; apply hs; simpa [h0] using hlen.symm
    obtain ⟨id, heap', hi, hext, hwf', hl, hsr, hsm, -⟩ :=
      HeapSpec.intern_violation_spec heap v hwf hroom (s1_srcs_ids h)
        (hnd.map (fun a b h => UScalar.eq_of_val_eq h))
    have hrep : OptOutcomeRep nodes heap' (some (eval.outcome.Outcome.Violation id))
        (violationOf ss) := by
      simp only [violationOf, hs, ↓reduceDIte, OptOutcomeRep]
      exact .violation hs hsr
    simpa [core.slice.Slice.is_empty, this, hi, hrep, Lists.Grew, hext, hwf', hl] using hsm

theorem s1_outcomes_srcs {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os os') :
    S1Srcs nodes heap (os.flatMap (S1OutSrcs heap)) (os'.flatMap Outcome.sources) := by
  induction h with
  | nil => exact .nil
  | @cons o x _ _ ho _ ih =>
    simp only [List.flatMap_cons]
    refine List.rel_append ?_ ih
    cases ho with
    | val _ => exact .nil
    | violation hne hv =>
      obtain ⟨s, hc, -, hf⟩ := hv
      simp only [S1OutSrcs, hc, Outcome.sources]
      exact s1_srcs_of hf

theorem s1_outcomes_ok {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os os') : ∀ o ∈ os, S1OutOk heap o := by
  intro o ho
  obtain ⟨y, hy⟩ := s1_forall₂_mem h ho
  cases hy with
  | val _ => trivial
  | violation hne hv =>
    obtain ⟨s, hc, hin, -⟩ := hv
    exact ⟨s, hc, hin⟩

theorem s1_outcomes_pool {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os os') :
    ∀ o ∈ os, ∀ x ∈ S1OutSrcs heap o, S1Pool heap.cells.val x := by
  intro o ho x hx
  obtain ⟨y, hy⟩ := s1_forall₂_mem h ho
  cases hy with
  | val _ => simp [S1OutSrcs] at hx
  | violation hne hv =>
    obtain ⟨s, hc, -, hf⟩ := hv
    simp only [S1OutSrcs, hc] at hx
    obtain ⟨s, hs⟩ := s1_forall₂_mem (s1_srcs_of hf) hx
    cases hs with
    | mk hc _ _ => exact ⟨_, _, hc⟩

theorem s1_all_sources {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os.val os') :
    eval.outcomes.all_sources heap os ⦃ r =>
      S1Srcs nodes heap r.val (Sources.dedup (os'.flatMap Outcome.sources)) ∧ r.val.Nodup ⦄ := by
  obtain ⟨seen,start,hseen⟩ := spec_imp_exists s1_seen_new
  have := s1_all_sources_loop hwf.1 hroom os (s1_outcomes_ok h) (s1_outcomes_pool h)
    (alloc.vec.Vec.new Usize) seen (by simpa [alloc.vec.Vec.new] using hseen)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) 0#usize (by simp)
  obtain ⟨_,run,r,rfl,hr⟩ := spec_imp_exists this
  simp only [eval.outcomes.all_sources,eval.outcomes.try_sources,
    plan.occurrences.Direct.Insts.Lemma_irEvalOutcomesSourceBuffer,
    plan.occurrences.Direct.Insts.Lemma_irEvalOutcomesSourceBuffer.index,
    start,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    show eval.outcomes.try_sources_loop _ heap os () _ seen _ = _ from run,spec_ok]
  constructor
  · rw [hr, s1_dedup_fold_eq]
    simpa [alloc.vec.Vec.new] using
      s1_dedup_rep (s1_wf_source_inj hwf) (s1_outcomes_srcs h) (accU := []) (accS := []) .nil
  · rw [hr]
    exact (s1_foldl_keep (fun _ => True) _ _ (by simp [alloc.vec.Vec.new]) (by simp)
      (by simp)).1

/-- `combined`: the violation of the operands, every source they hold, interned. -/
theorem s1_combined {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os.val os') :
    eval.outcomes.combined heap os ⦃ r heap' =>
      Lists.Grew nodes heap heap' 1 ∧ OptOutcomeRep nodes heap' r (Outcome.combined os') ⦄ := by
  obtain ⟨all, hall, hsr, hnd⟩ := s1_spec_exists (s1_all_sources hwf hroom os h)
  unfold eval.outcomes.combined
  simp only [hall, bind_ok]
  exact s1_violation_of hwf hroom (alloc.vec.Vec.deref all) (by rw [Lemma.Proofs.deref_val]; exact hsr)
    (by rw [Lemma.Proofs.deref_val]; exact hnd)

theorem s1_pure_room {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (henv : PureEnv ctx heap c) : heap.cells.val.length + 2 ≤ Usize.max := by
  have := henv.2.2.2.2.1
  have := this.slack
  omega

theorem s1_vals_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os os') (hall : ∀ o ∈ os, S1IsVal o = true) :
    ∃ xs, os'.mapM Outcome.value? = some xs ∧
      List.Forall₂ (ValueRep nodes heap) ((os.filterMap S1ValOf).map (·.val)) xs := by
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

theorem s1_isval_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {os : List eval.outcome.Outcome} {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os os') :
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

theorem s1_combined_some (os' : List Outcome) (h : ∃ o ∈ os', ¬ Outcome.IsVal o = true) :
    ∃ o, Outcome.combined os' = some o := by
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
  unfold Outcome.combined violationOf
  have hne : Sources.dedup (os'.flatMap Outcome.sources) ≠ [] := by
    intro hnil
    rw [hnil] at hd
    simp at hd
  simp [hne]

/-- `strict`: the values of the operands when they are all values, otherwise the violation of
the operands, interned. -/
theorem s1_strict {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (os : Slice eval.outcome.Outcome) {os' : List Outcome}
    (h : List.Forall₂ (OutcomeRep nodes heap) os.val os') :
    eval.outcomes.strict heap os ⦃ r heap' => Lists.Grew nodes heap heap' 1 ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep nodes heap') (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep nodes heap' (some o) (Outcome.combined os') ⦄ := by
  unfold eval.outcomes.strict eval.outcomes.values_of
  obtain ⟨b, hbk, hb⟩ := s1_spec_exists (s1_all_val os)
  rw [hbk]
  simp only [bind_ok]
  by_cases hbb : b = true
  · have hall : ∀ o ∈ os.val, S1IsVal o = true := hb.mp hbb
    simp only [hbb, ↓reduceIte]
    obtain ⟨values, hv, hvl⟩ := s1_spec_exists (s1_strict_loop os (alloc.vec.Vec.new Usize) 0#usize
      (by simp) (by simp [alloc.vec.Vec.new]) (by simpa using hall))
    rw [hv, bind_ok, spec_ok]
    refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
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
    obtain ⟨o, ho⟩ := s1_combined_some os' hex
    obtain ⟨r1, heap1, hr, hg, hrr⟩ := s1_spec_exists_pair (s1_combined hwf hroom os h)
    simp only [hbb, Bool.false_eq_true, ↓reduceIte]
    rw [hr, bind_ok]
    cases r1 with
    | none => simp [OptOutcomeRep, ho] at hrr
    | some o1 =>
      have hpost : Lists.Grew nodes heap heap1 1 ∧ ¬ os'.all Outcome.IsVal = true ∧
          OptOutcomeRep nodes heap1 (some o1) (Outcome.combined os') := ⟨hg, hnot', hrr⟩
      simpa using hpost

theorem s1_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    exfalso
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := funext (fun x => nomatch x)
      subst hk
      rw [← Result.fail_eq_vis] at h
      simp at h
  | div =>
    exfalso
    have h' : Std.bind (Result.div : Result α) f = ok y := h
    rw [Std.bind_div] at h'
    simp at h'

/-- `strict` keeps the heap when it gives the values. -/
theorem s1_strict_values_heap {heap heap' : eval.heap.Heap} {os : Slice eval.outcome.Outcome}
    {vs : alloc.vec.Vec Usize} (h : eval.outcomes.strict heap os = ok (.Values vs, heap')) :
    heap' = heap := by
  unfold eval.outcomes.strict at h
  obtain ⟨b, -, h⟩ := s1_bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨v, -, h⟩ := s1_bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, heap1⟩, -, h⟩ := s1_bind_ok_inv h
    cases o <;> simp at h


end Lemma.Link
