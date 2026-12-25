module
public import Specification.Ir.SplitExclusion
public import Proofs.Query.SplitRequired
public import Proofs.QueryAbsStep
public import Proofs.PassedReads

@[expose] public section

namespace Lemma.Ir

open QueryDepthW.Rank

variable {c w t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {r : GuardResult} {es ts : List Entry} {s : Source}

private theorem from_source {o : Outcome} (setup : Setup c A)
    (valid : Setup w A) (law : TotalLaw w es) (ext : Extends c w)
    (read : Memo.ofEntries es π = some o)
    (source : s ∈ o.sources) (present : s.requirement = .present)
    (key : s.keyOf = some k) : SourceDemand c A π k := by
  obtain ⟨i,e,hi,place,result⟩ := RKA.entry_of_memo read
  rw [← result] at source
  obtain ⟨j,hj,h⟩ := source_coverage c w A es setup valid law ext e
    (List.mem_of_getElem? hi) s source present
  rw [key] at hj
  cases hj
  rwa [place] at h

theorem SourceExclusion.reject {stop : Place → Prop}
    (exclude : SourceExclusion c stop g r (fun q => SourceDemand c A q k) π)
    (rejected : ∀ q, stop q → ∀ value, Memo.ofEntries ts q ≠ some (.val value))
    (setup : Setup c A) (valid : Setup w A) (accepted : Setup t A)
    (law : TotalLaw w es) (total : TotalLaw t ts) (ext : Extends c w) (later : Extends w t)
    (fixed : GuardResult.classify (Memo.ofEntries ts g) = r)
    (present : s.requirement = .present) (key : s.keyOf = some k) :
    ∀ o v, Memo.ofEntries es π = some o → s ∈ o.sources →
      Memo.ofEntries ts π = some (.val v) → False := by
  have ct := ext.trans later
  induction exclude with
  | absent h =>
    exact fun _ _ read source _ => h (from_source setup valid law ext read source present key)
  | blocked h =>
    intro o v read source success
    exact rejected _ h _ success
  | prim all ih =>
    intro o v read source success
    obtain ⟨rs,before⟩ := memo_step law read
    obtain ⟨ss,after⟩ := memo_step total success
    cases before with
    | prim gets applied =>
      rcases strict_split applied with ⟨_,eq⟩ | ⟨_,vs,_,result⟩
      · rw [eq] at source
        obtain ⟨x,mem,membership⟩ := List.mem_flatMap.mp (Sources.mem_dedup.mp source)
        obtain ⟨p,part,lookup⟩ := gets.mem_out x mem
        obtain ⟨arg,harg,rfl⟩ := List.mem_map.mp part
        exact after.strictPart (p := arg) harg (fun _ found u value =>
          ih _ harg x u lookup membership (value ▸ found)) v rfl
      · exact AbsStep.primOut_notPresent _ _ _ _ _ result ⟨s,source,present⟩
  | «name» definition member _ ih =>
    intro o v read source success
    obtain ⟨rs,before⟩ := memo_step law read
    obtain ⟨ss,after⟩ := memo_step total success
    cases before with
    | «name» d m lookup =>
      rw [ext.1,definition] at d
      cases d
      rw [member] at m
      cases m
      cases after with
      | «name» d' m' found =>
        rw [ct.1,definition] at d'
        cases d'
        rw [member] at m'
        cases m'
        exact ih o v lookup source found
  | @branch Φ test d body ty guard _ _ yes no =>
    intro o v read source success
    obtain ⟨rs,before⟩ := memo_step law read
    obtain ⟨ss,after⟩ := memo_step total success
    have same : ∀ b u, Memo.ofEntries es ⟨Φ,test⟩ = some (.val (.bool b)) →
        Memo.ofEntries ts ⟨Φ,test⟩ = some u →
        u = .val (.bool b) ∧ (ConditionAt c.prog g ⟨Φ,test⟩ → r = .decision b) := by
      intro b u first last
      have stable := settled_guard valid accepted law total later first last
        (Outcome.allFinal_val _)
      refine ⟨stable,?_⟩
      intro eq
      rw [← ct.1] at eq
      rw [eq.read total.1 last,stable] at fixed
      exact fixed.symm
    cases before with
    | choose a =>
      cases after with
      | choose b =>
        rw [List.reverse_singleton] at a b
        cases a with
        | other h => exact guard (from_source setup valid law ext h source present key)
        | isTrue first arm =>
          cases b with
          | other _ failed => exact failed v rfl
          | isFalse last => cases (same _ _ first last).1
          | isTrue last chosen => exact yes (same _ _ first last).2 o v arm source chosen
        | isFalse first rest =>
          cases b with
          | other _ failed => exact failed v rfl
          | isTrue last => cases (same _ _ first last).1
          | isFalse last tail =>
            cases rest with
            | default arm =>
              cases tail with
              | default chosen => exact no (same _ _ first last).2 o v arm source chosen

theorem SplitExclusion.reject (exclude : SplitExclusion c A g r k π)
    (setup : Setup c A) (valid : Setup w A) (accepted : Setup t A)
    (law : TotalLaw w es) (total : TotalLaw t ts) (ext : Extends c w) (later : Extends w t)
    (fixed : GuardResult.classify (Memo.ofEntries ts g) = r)
    (present : s.requirement = .present) (key : s.keyOf = some k) :
    ∀ o v, Memo.ofEntries es π = some o → s ∈ o.sources →
      Memo.ofEntries ts π = some (.val v) → False := by
  refine SourceExclusion.reject exclude ?_ setup valid accepted law total ext later fixed present key
  intro q h x found
  have ct := ext.trans later
  exact h.noValue accepted total ct.1 ct.2.1 ct.2.2.1 fixed accepted.empty_path _ found x rfl

theorem splitQuery_covers (setup : Setup c A) (guards : Set Place) :
    (splitQuery c A π guards).Covers id c A π := by
  rintro guard member result w t ext later
    ⟨accepted,_,_,_,ts,total,f,hf,loc,v,value⟩ fixed key missing
    ⟨valid,_,_,_,es,law,e,he,place,s,source,present,named⟩ exclude
  have before := Memo.ofEntries_of_mem law.1.1 he
  have after := Memo.ofEntries_of_mem total.1.1 hf
  change f.outcome = .val v at value
  rw [place] at before
  rw [loc,value] at after
  have same := GuardResult.unique (a := GuardResult.classify (Memo.ofEntries ts guard))
    ⟨ts,total,rfl⟩ fixed
  exact SplitExclusion.reject exclude setup valid accepted law total ext later same
    present named _ _ before source after

theorem splitQuery_bounds (setup : Setup c A) (guards : Set Place) :
    let split := splitQuery c A π guards
    (SemanticOpen c A π k → split.needs (ViableDemand c A π) k) ∧
    (split.needs (ViableDemand c A π) k → SourceDemand c A π k) ∧
    (RequiredByForm c A π k → split.requires (RequiredByForm c A π) k) ∧
    (split.requires (RequiredByForm c A π) k → SemanticRequired c A π k) :=
  QuerySplit.ordinary setup (splitQuery_covers setup guards)
    (QuerySplit.unavoidable_of_splitRequired (fun _ _ _ _ h => h))

theorem SplitExclusion.extends (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (exclude : SplitExclusion c A g r k π) : SplitExclusion t A g r k π := by
  induction exclude with
  | absent h => exact .absent fun need => h (QueryTheorems.demand_shrinks setup valid ext _ _ need)
  | blocked h =>
    apply SourceExclusion.blocked
    rwa [Ctx.accepting_congr ext.1 ext.2.1 ext.2.2.1]
  | prim _ ih => exact .prim ih
  | «name» definition member _ ih =>
    exact .name (by rw [ext.1]; exact definition) member ih
  | branch guard _ _ yes no =>
    exact .branch (fun need => guard (QueryTheorems.demand_shrinks setup valid ext _ _ need))
      (fun h => yes (by rwa [← ext.1])) (fun h => no (by rwa [← ext.1]))

/-- Keeping the same concrete conditions, including any resolved
guards, makes exclusions monotone under every valid extension. -/
theorem splitQuery_shrinks {guards : Set Place}
    (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (need : (splitQuery t A π guards).needs (ViableDemand t A π) k) :
    (splitQuery c A π guards).needs (ViableDemand c A π) k := by
  refine ⟨need.1.shrinks setup valid ext,?_⟩
  intro guard member
  obtain ⟨result,keep⟩ := need.2 guard member
  exact ⟨result,fun excluded => keep (SplitExclusion.extends setup valid ext excluded)⟩

end Lemma.Ir
