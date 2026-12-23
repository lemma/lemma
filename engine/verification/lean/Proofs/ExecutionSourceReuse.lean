module
public import Proofs.DistinctIds
public import Proofs.ExecutionSources
public import Proofs.PassedList

/-! When only one operand contributes a violation, its existing cell
can supply the ordered result without creating a merge index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval

private def causeId : outcome.Outcome → Option Usize
  | .Val _ => none
  | .Violation v => some v

private theorem sole_loop (os : Slice outcome.Outcome) (found : Option Usize)
    (multiple : Bool) (i : Usize) :
    ∃ r, outcomes.sole_violation_loop os found multiple i = ok r ∧
      ∀ id, r = (some id,false) → multiple = false ∧
        found.toList ++ (os.val.drop i.val).filterMap causeId = [id] := by
  unfold outcomes.sole_violation_loop
  rw [loop.eq_1]
  dsimp only
  cases multiple
  case true => exact ⟨(found,true),by simp [outcomes.sole_violation_loop.body],by simp⟩
  by_cases more : i < os.len
  case neg =>
    have done : os.val.length ≤ i.val := by scalar_tac
    refine ⟨(found,false),by simp [outcomes.sole_violation_loop.body,more],?_⟩
    rintro id eq
    simp [List.drop_eq_nil_of_le done,(Prod.mk.inj eq).1]
  have lt : i.val < os.val.length := by scalar_tac
  obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have hj : j.val = i.val + 1 := by simpa using step
  have get : Slice.index_usize os i = ok os.val[i.val] := by simp [Slice.index_usize,lt]
  simp only [outcomes.sole_violation_loop.body,more,ite_true,Bool.false_eq_true,ite_false,get,
    bind_ok,List.drop_eq_getElem_cons lt]
  cases item : os.val[i.val] with
  | Val v =>
    obtain ⟨r,run,single⟩ := sole_loop os found false j
    refine ⟨r,by simp only [inc,bind_ok,uncurry]; exact run,?_⟩
    simpa [List.filterMap_cons,causeId,hj] using single
  | Violation v =>
    obtain ⟨r,run,single⟩ := sole_loop os (some v) (core.option.Option.is_some found) j
    refine ⟨r,by simp only [inc,bind_ok,uncurry]; exact run,?_⟩
    intro id eq
    obtain ⟨first,one⟩ := single id eq
    cases found <;> simp [core.option.Option.is_some] at first
    simpa [List.filterMap_cons,causeId,hj] using one
termination_by os.val.length - i.val
decreasing_by all_goals omega

private theorem increasing_loop (ids : Slice Usize) (ordered : Bool) (i : Usize) (pos : 0 < i.val)
    (sorted : ordered = true → ∀ j k (a : j < ids.val.length) (b : k < ids.val.length),
      j < k → k < i.val → ids.val[j].val < ids.val[k].val) :
    ∃ r, outcomes.increasing_sources_loop ids ordered i = ok r ∧
      (r = true → ids.val.Nodup) := by
  unfold outcomes.increasing_sources_loop
  rw [loop.eq_1]
  dsimp only
  cases ordered
  case false => exact ⟨false,by simp [outcomes.increasing_sources_loop.body],by simp⟩
  by_cases more : i < ids.len
  case neg =>
    have done : ids.val.length ≤ i.val := by scalar_tac
    refine ⟨true,by simp [outcomes.increasing_sources_loop.body,more],?_⟩
    intro _
    rw [List.Nodup,List.pairwise_iff_getElem]
    intro j k a b lt eq
    have := sorted rfl j k a b lt (by omega)
    rw [eq] at this
    omega
  have lt : i.val < ids.val.length := by scalar_tac
  obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨k,dec,prev⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
  have hj : j.val = i.val + 1 := by simpa using step
  have hk : k.val = i.val - 1 := by simpa using prev.1
  have lt' : k.val < ids.val.length := by omega
  have get : Slice.index_usize ids i = ok ids.val[i.val] := by simp [Slice.index_usize,lt]
  have before : Slice.index_usize ids k = ok ids.val[k.val] := by simp [Slice.index_usize,lt']
  have next : decide (ids.val[k.val] < ids.val[i.val]) = true →
      ∀ a b (ha : a < ids.val.length) (hb : b < ids.val.length),
        a < b → b < j.val → ids.val[a].val < ids.val[b].val := by
    intro cmp a b ha hb ab bj
    have edge : ids.val[k.val].val < ids.val[i.val].val := of_decide_eq_true cmp
    by_cases earlier : b < i.val
    · exact sorted rfl a b ha hb ab earlier
    have eq : b = i.val := by omega
    subst b
    by_cases same : a = k.val
    · subst a; exact edge
    exact Nat.lt_trans (sorted rfl a k.val ha lt' (by omega) (by omega)) edge
  obtain ⟨r,run,ok⟩ := increasing_loop ids _ j (by omega) next
  exact ⟨r,by simp only [outcomes.increasing_sources_loop.body,more,ite_true,dec,before,get,
    inc,bind_ok]; exact run,ok⟩
termination_by ids.val.length - i.val
decreasing_by omega

private theorem causes (h : heap.Heap) (os : List outcome.Outcome) :
    os.flatMap (S1OutSrcs h) =
      (os.filterMap causeId).flatMap (fun id => S1OutSrcs h (.Violation id)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    cases o <;> simp [List.filterMap_cons,causeId,ih,S1OutSrcs]

theorem sole_violation_spec {h : heap.Heap} {nodes : List ir.program.Node}
    {os : Slice outcome.Outcome} {xs : List Outcome}
    (valid : WfHeap nodes h) (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs) :
    ∃ choice, outcomes.sole_violation os = ok choice ∧ ∀ id, choice = some id →
      ∃ ids ordered, heap.Heap.sources_of h id = ok ids ∧ outcomes.increasing_sources ids = ok ordered ∧
        (ordered = true → ∃ ss, ReusableViolation xs ss ∧ SourcesRep nodes h id.val ss) := by
  obtain ⟨⟨found,multiple⟩,run,unique⟩ := sole_loop os none false 0#usize
  refine ⟨if multiple then none else found,by cases multiple <;> simp [outcomes.sole_violation,run,uncurry],?_⟩
  intro id choice
  cases multiple
  case true => simp at choice
  simp at choice
  subst found
  have one : os.val.filterMap causeId = [id] := by simpa using (unique id rfl).2
  have member : outcome.Outcome.Violation id ∈ os.val := by
    obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp (show id ∈ os.val.filterMap causeId by simp [one])
    cases o <;> simp [causeId] at eq
    subst id
    exact mem
  obtain ⟨o,rel⟩ := s1_forall₂_mem rep member
  cases rel with
  | violation ne cell =>
    obtain ⟨span,get,inside,sources⟩ := cell
    obtain ⟨ids,fetch,data⟩ := spec_imp_exists (range_of_deref_spec h.ids span inside)
    have nonempty : ids.val ≠ [] := by
      intro nil
      have length := sources.length_eq
      simp [spanIds,← data,nil] at length
      exact ne (by simpa using length.symm)
    obtain ⟨ordered,loop,distinct⟩ := increasing_loop ids true 1#usize (by simp)
      (by intro _ j k a b lt few; simp at few; omega)
    refine ⟨ids,ordered,?_,?_,?_⟩
    · simp [heap.Heap.sources_of,given_index_cell h id _ get,fetch]
    · simp [outcomes.increasing_sources,core.slice.Slice.is_empty,nonempty,loop]
    intro yes
    have idsRep := s1_outcomes_srcs rep
    rw [causes,one] at idsRep
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,S1OutSrcs,get] at idsRep
    have src := s1_srcs_ids idsRep
    have nd := (distinct yes).map (fun a b eq => UScalar.eq_of_val_eq eq :
      Function.Injective (fun i : Usize => i.val))
    rw [data] at nd
    refine ⟨xs.flatMap Outcome.sources,⟨?_,Lemma.Size.nodup_forall₂_inj
      (s1_wf_source_inj valid) src nd,rfl⟩,span,get,inside,src⟩
    intro nil
    have len := idsRep.length_eq
    simp [nil,← data,nonempty] at len

theorem reuse_combined {h : heap.Heap} {nodes : List ir.program.Node}
    {os : Slice outcome.Outcome} {xs : List Outcome} {ss : List Source} {id : Usize}
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs)
    (reuse : ReusableViolation xs ss) (existing : SourcesRep nodes h id.val ss) :
    outcomes.combined h os = ok (some (.Violation id),h) := by
  obtain ⟨ids,run,related,distinct⟩ := s1_spec_exists (s1_all_sources valid room os rep)
  rw [reuse.2.2,Sources.dedup_of_nodup reuse.2.1] at related
  have data : S1Srcs nodes h ids.deref.val ss := by rwa [deref_val]
  have nd : ids.deref.val.Nodup := by rwa [deref_val]
  obtain ⟨other,dst,create,_,_,_,cell,_,same⟩ := intern_violation_spec h ids.deref valid room
    (s1_srcs_ids data) (nd.map (fun _ _ eq => UScalar.eq_of_val_eq eq))
  have eq := same ⟨_,existing⟩
  subst dst
  have eqId : other = id := UScalar.eq_of_val_eq (valid.inv.sources _ _ _ cell existing)
  have length := data.length_eq
  have nonempty : ids.deref.val ≠ [] := by
    intro empty
    rw [empty] at length
    exact reuse.1 (by simpa using length.symm)
  simp only [outcomes.combined,run,bind_ok,outcomes.violation_of,core.slice.Slice.is_empty,
    create,uncurry]
  rw [deref_val] at nonempty
  simp [nonempty,eqId]

end Lemma.Ir.Execution
