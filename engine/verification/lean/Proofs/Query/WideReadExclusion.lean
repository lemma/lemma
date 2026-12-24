module
public import Proofs.Query.StableWideIrrelevance
public import Proofs.Query.SplitIrrelevance

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {es ts : List Entry} {e f : Entry} {v : Value}

/-- A successful completion supplies the actual outcomes of the guards.
A different guard may rule out each candidate. -/
def RejectedAt (c : Ctx) (A : Annotations) (ts : List Entry) (π : Place) (k : Key) : Prop :=
  ∃ g, SourceExclusion c (fun q => ∀ x, Memo.ofEntries ts q ≠ some (.val x)) g
    (GuardResult.classify (Memo.ofEntries ts g)) (fun q => SourceDemand c A q k) π

theorem WideCan.of_success (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (total : TotalLaw t ts)
    (success : Memo.ofEntries ts π = some (.val v)) : WideCan c A π := by
  obtain ⟨_,x,hx,loc,value⟩ := RKA.entry_of_memo success
  exact byContradiction fun blocked => WideCan.no_completion setup blocked t ext
    ⟨valid,ext.1,ext.2.1,ext.2.2.1,ts,total,x,List.mem_of_getElem? hx,loc,v,value⟩

/-- If a singleton choice succeeds, its guard and its chosen arm
were possible reads in the widening run. A key discarded by the initial
selection therefore has no source at either of those reads. -/
theorem RejectedAt.of_unselected (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (total : TotalLaw t ts)
    (success : Memo.ofEntries ts π = some (.val v))
    (pending : SourceDemand c A π k) (lost : ¬ WideDemand c A π k) :
    RejectedAt c A ts π k := by
  have root := WideCan.of_success setup valid ext total success
  by_cases single : ∃ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩
  case neg => exact (lost ⟨pending,root,fun h => (single h).elim⟩).elim
  obtain ⟨Φ,d,test,body,ty,rfl⟩ := single
  obtain ⟨i,x,hx,loc,out⟩ := RKA.entry_of_memo success
  have step := step_full total.1 hx
  rw [loc,out] at step
  have absent : ∀ q ∈ x.reads, ∀ u, Memo.ofEntries ts q = some (.val u) →
      ¬ SourceDemand c A q k := by
    intro q used u found need
    have read := (QueryIrrelevance.answer_sound valid total i x hx).2 q used
    rw [loc] at read
    exact lost ⟨pending,root,fun _ => ⟨q,choice_prior setup valid ext (choice_read valid read),
      WideCan.of_success setup valid ext total found,need⟩⟩
  refine ⟨⟨Φ,test⟩,?_⟩
  generalize x.reads = rs at step absent
  cases step with
  | choose sel =>
    rw [List.reverse_singleton] at sel
    cases sel with
    | other _ failed => exact (failed v rfl).elim
    | isTrue cond arm =>
      refine .branch (absent _ (by simp) _ cond) (fun _ => .absent (absent _ (by simp) _ arm)) ?_
      intro select
      have impossible := select .here
      rw [cond] at impossible
      cases impossible
    | isFalse cond rest =>
      cases rest with
      | default arm =>
        refine .branch (absent _ (by simp) _ cond) ?_ (fun _ => .absent (absent _ (by simp) _ arm))
        intro select
        have impossible := select .here
        rw [cond] at impossible
        cases impossible

/-- For alternative requests that change row counts or override defaults,
compare with the extension restricted to paths made by the original request.
The merge preserves each supplied or fallback key in the known graph. -/
theorem WideDemand.refined_irrelevance {keep : Key → Prop}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (cut : ∀ w rs, Setup w A → Extends c w → TotalLaw w rs →
      ∀ value, Memo.ofEntries rs e.place = some (.val value) →
        ∀ j, WideDemand c A e.place j → ¬ keep j → RejectedAt c A rs e.place j)
    (agree : ∀ j, keep j ∨ Known c A e.place j → t.req j = c.req j) :
    f.outcome.value? = e.outcome.value? := by
  by_cases pending : e.outcome.HasPresent
  case neg =>
    exact WideDemand.irrelevance setup valid law total hp hd ha entry other eq
      (fun j h => agree j (.inr (h.resolve_left
        ((WideDemand.done setup law entry).1 pending j))))
  have failed : e.outcome.NoValue := by
    intro x h
    rw [h] at pending
    exact val_not_present x pending
  have ok := WideMerge.admissible setup valid hp ha
  have ext := WideMerge.extends_left (t := t) setup
  obtain ⟨rs,merged⟩ := ok.structural.total
  obtain ⟨a,mem,loc⟩ := HasEntry.extends setup ok law merged ext ⟨e,entry,rfl⟩
  have same := explanation_irrelevance _ _ A rs ts ok valid merged total hp hd ha
    a mem f other (loc.trans eq) (by
      rw [loc]
      exact fun _ => WideMerge.agrees setup valid law ⟨e,entry,rfl⟩ hp ha
        (fun j known => agree j (.inr known)))
  rw [same]
  have no : a.outcome.NoValue := by
    intro x returned
    have read := Memo.ofEntries_of_mem merged.1.1 mem
    rw [loc,returned] at read
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp entry
    refine failed x (SourceExclusion.preserve_success
      (fun _ q => ∀ y, Memo.ofEntries rs q ≠ some (.val y)) (fun _ _ h => h)
      setup ok law merged ext.1 ext.2.1 ext.2.2.1 i e hi x read
      (fun _ known => known.fixed ext) ?_)
    intro j need changed
    by_cases wide : WideDemand c A e.place j
    · refine cut _ _ ok ext merged x read j wide ?_
      intro kept
      obtain ⟨_,_,_,_,_,absent,_⟩ := need
      apply changed
      simp [WideMerge.merge,QueryIrrelevance.mix,agree j (.inl kept),absent]
    · exact RejectedAt.of_unselected setup ok ext merged read need wide
  rw [FKeyed.noValue_value? no,FKeyed.noValue_value? failed]

end Lemma.Ir
