module
public import Proofs.Query.SplitReads

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank

variable {c t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {es ts : List Entry} {e f : Entry}

private theorem exclude_nonviable (need : SourceDemand c A π k)
    (rejected : ¬ ViableDemand c A π k) (result : GuardResult) :
    SplitExclusion c A g result k π := by
  by_cases can : CanValue (c.accepting A).ctx A π
  case neg => exact .blocked (.base (.never can))
  have fail : ¬ ∀ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩ →
      SourceDemand c A ⟨Φ,test⟩ k ∨
      (SourceDemand c A ⟨Φ,body⟩ k ∧ CanValue (c.accepting A).ctx A ⟨Φ,body⟩) ∨
      (SourceDemand c A ⟨Φ,d⟩ k ∧ CanValue (c.accepting A).ctx A ⟨Φ,d⟩) :=
    fun h => rejected ⟨need,can,h⟩
  push Not at fail
  obtain ⟨Φ,d,test,body,ty,rfl,guard,yes,no⟩ := fail
  refine .branch guard (fun _ => ?_) (fun _ => ?_)
  · by_cases demanded : SourceDemand c A ⟨Φ,body⟩ k
    · exact .blocked (.base (.never (yes demanded)))
    · exact .absent demanded
  · by_cases demanded : SourceDemand c A ⟨Φ,d⟩ k
    · exact .blocked (.base (.never (no demanded)))
    · exact .absent demanded

/-- Only use exclusions for the actual result of the other request.
Each key may be excluded by a different condition. No joint
assignment is needed. -/
theorem SourceExclusion.preserve_success (stop : Place → Place → Prop)
    (rejected : ∀ g q, stop g q → ∀ v, Memo.ofEntries ts q ≠ some (.val v)) (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → ∀ v, Memo.ofEntries ts e.place = some (.val v) →
      (∀ k, Known c A e.place k → t.req k = c.req k) →
      (∀ k, SourceDemand c A e.place k → t.req k ≠ c.req k →
        ∃ g, SourceExclusion c (stop g) g (GuardResult.classify (Memo.ofEntries ts g))
          (fun q => SourceDemand c A q k) e.place) →
      e.outcome = .val v := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e hi v later known excluded
    obtain ⟨j,f,hj,pos,result⟩ := RKA.entry_of_memo later
    by_cases all : ∀ k, SourceDemand c A e.place k → t.req k = c.req k
    · have eq := explanation_irrelevance c t A es ts setup valid law total hp hd ha
        e (List.mem_of_getElem? hi) f (List.mem_of_getElem? hj) pos.symm
        (fun k h => h.elim (all k) (known k))
      exact eq.symm.trans result
    obtain ⟨k,fail⟩ := not_forall.mp all
    obtain ⟨demand,changed⟩ := Classical.not_imp.mp fail
    obtain ⟨g,prune⟩ := excluded k demand changed
    have before := law.1.2 i e hi
    have after := step_full total.1 hj
    rw [pos,result] at after
    let M : Memo := fun p => if p ∈ e.reads then Memo.ofEntries (es.take i) p else none
    let N : Memo := fun p => if p ∈ f.reads then Memo.ofEntries ts p else none
    have left : Step c M e.place e.reads e.outcome :=
      Step.congr before (fun p h => by simp [M,h])
    have right : Step t N e.place f.reads (.val v) :=
      Step.congr after (fun p h => by simp [N,h])
    have agree : M.Agree N := by
      intro p a b hx hy
      have read : p ∈ e.reads := by by_contra h; simp [M,h] at hx
      have used : p ∈ f.reads := by by_contra h; simp [N,h] at hy
      simp only [N,used,↓reduceIte] at hy
      simp only [M,read,↓reduceIte] at hx
      have path := (QueryIrrelevance.answer_sound setup law i e hi).2 p read
      obtain ⟨widened,⟨x,rfl⟩,_⟩ := prune.read (rejected g) setup total hp demand
        later after used hy path
      obtain ⟨n,y,lt,found,loc,value⟩ := Memo.ofEntries_take hx
      rw [← value]
      refine ih n lt y found x (by rw [loc]; exact hy) ?_ ?_
      · rw [loc]
        exact fun key h => known key (known_read widened h)
      · rw [loc]
        intro key need diff
        have parent : SourceDemand c A e.place key := by
          obtain ⟨Φ,l,chain,rest⟩ := need
          obtain ⟨_,_,root,_⟩ := demand
          exact ⟨Φ,l,chain.cons root.head widened,rest⟩
        obtain ⟨guard,remove⟩ := excluded key parent diff
        exact ⟨guard,(remove.read (rejected guard) setup total hp parent later after used hy path).2.2⟩
    refine (Step.agree hp hd ha agree left right ?_).2
    intro Φ l fb place free
    rw [place] at prune demand later
    cases prune with
    | absent h => exact absurd demand h
    | blocked h =>
      exact (rejected g _ h _ later).elim

/-- If the original outcome has a value, explanation irrelevance
already applies. In the reverse direction, follow the successful
request, using its actual guard results for every excluded key. -/
theorem splitQuery_irrelevance {guards : Set Place} (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, (splitQuery c A e.place guards).needs (ViableDemand c A e.place) k ∨
      Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  by_cases pending : e.outcome.HasPresent
  case neg =>
    exact irrelevance c t A es ts setup valid law total hp hd ha e entry f other eq
      (fun key h => agree key (.inr (h.resolve_left
        ((sources_complete c A es setup law e entry).mpr pending key))))
  have failed : e.outcome.NoValue := by
    intro v h
    rw [h] at pending
    exact val_not_present v pending
  have no : f.outcome.NoValue := by
    intro v value
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp entry
    have read := Memo.ofEntries_of_mem total.1.1 other
    rw [value,← eq] at read
    refine failed v (SourceExclusion.preserve_success
      (fun g q => SplitMust (c.accepting A).ctx A g (GuardResult.classify (Memo.ofEntries ts g)) q [])
      (fun _ _ h x found => h.noValue valid total hp hd ha rfl valid.empty_path _ found x rfl)
      setup valid law total hp hd ha i e hi v read
      (fun key known => agree key (.inr known)) ?_)
    intro key source changed
    by_cases viable : ViableDemand c A e.place key
    · by_contra absent
      exact changed (agree key (.inl ⟨viable,fun g _ =>
        ⟨GuardResult.classify (Memo.ofEntries ts g),fun h => absent ⟨g,h⟩⟩⟩))
    · exact ⟨e.place,exclude_nonviable source viable _⟩
  rw [FKeyed.noValue_value? no,FKeyed.noValue_value? failed]

/-- An empty split query precludes every successful extension of an
unsuccessful entry, including failures with missing explanation keys. -/
theorem splitQuery_failure {guards : Set Place} (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) (failed : e.outcome.NoValue)
    (empty : ∀ j, ¬ (splitQuery c A e.place guards).needs (ViableDemand c A e.place) j) :
    NoCompletion c A e.place := by
  rintro w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := splitQuery_irrelevance (guards := guards) setup valid law total ext.1
    ext.2.1 ext.2.2.1 entry hx loc.symm (fun key h => (h.resolve_left (empty key)).fixed ext)
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

theorem splitQuery_done (guards : Set Place) (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) :
    let query := (splitQuery c A e.place guards).needs (ViableDemand c A e.place)
    (¬ e.outcome.HasPresent → ∀ j, ¬ query j) ∧
    ((∀ j, ¬ query j) → ∀ j, ¬ SemanticNeeded c A e.place j) :=
  ⟨fun complete j need => (ViableDemand.done setup law entry).1 complete j need.1,
    fun empty j h => empty j ((splitQuery_bounds setup guards).1 h)⟩

theorem splitQuery_shrinking {guards : Set Place} (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t)
    (later : (splitQuery t A π guards).needs (ViableDemand t A π) k ∨ Known t A π k) :
    (splitQuery c A π guards).needs (ViableDemand c A π) k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (splitQuery_shrinks setup valid ext) (Known.earlier setup valid ext)

/-- At the least accepted predecessor, the ordinary graph covers
later relevant keys and the explanation graph covers all missing causes.
For requests without fallback overrides this predecessor is empty. -/
theorem EmptyQuery.split_base (setup : Setup c A) (guards : Set Place) :
    let b := EmptyQuery.base c
    (SemanticNeeded c A π k → (splitQuery b A π guards).needs (ViableDemand b A π) k) ∧
    (SourceDemand c A π k → SourceDemand b A π k) :=
  ⟨fun h => splitQuery_shrinks (EmptyQuery.base_setup setup) setup
    (EmptyQuery.extends_base setup) ((splitQuery_bounds setup guards).1 h),
    (EmptyQuery.all_requests setup π k).1⟩

end Lemma.Ir
