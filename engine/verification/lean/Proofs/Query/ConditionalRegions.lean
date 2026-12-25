module
public import Proofs.Query.ConditionalQuery
public import Proofs.QueryFinitePatternBase

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {guards : Set Place}

theorem RefinedOpen.region (need : RefinedOpen c A π guards k) :
    RegionOpen c A π guards k := by
  obtain ⟨Φ,l,pend,free,matchKey,missing,sited⟩ := need.1.1
  refine ⟨Φ,l,pend,free,matchKey,missing,sited,?_⟩
  intro g active
  refine ⟨k,matchKey,need.1,?_⟩
  intro h mem
  obtain rfl : h = g := Set.mem_singleton_iff.mp mem
  exact need.2 h active

theorem RegionOpen.source (need : RegionOpen c A π guards k) : SourceDemand c A π k := by
  obtain ⟨Φ,l,pend,free,matchKey,missing,sited,_⟩ := need
  exact ⟨Φ,l,pend,free,matchKey,missing,sited⟩

theorem RegionOpen.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : RegionOpen t A π guards k) : RegionOpen c A π guards k := by
  obtain ⟨Φ,l,pend,free,matchKey,missing,sited,retain⟩ := later
  have sites : c.RowsSited k := sited.congr (Ctx.evidence_eq ext.1 ext.2.2.1)
  obtain ⟨ρ,related,earlier⟩ := sim_pending_widening setup valid ext pend (PRel.refl _ π)
  obtain ⟨Ψ,rfl,rel⟩ := QuerySim.prel_mk related
  have gen := FRel.keyOf rel l
  refine ⟨Ψ,l,earlier,IRel.argument_none (FRel.instance rel) l free,
    gen.matches (fun h => h) matchKey sites,?_,sites,?_⟩
  · cases h : c.req k with
    | none => rfl
    | some v =>
      have same := ext.2.2.2.1 _ v h
      rw [missing] at same
      cases same
  · intro g active
    obtain ⟨j,matched,needed⟩ := retain g active
    have prior := splitQuery_shrinks setup valid ext needed
    obtain ⟨_,_,_,_,_,_,rows⟩ := prior.1.1
    exact ⟨j,gen.matches (fun h => h) matched rows,prior⟩

theorem RegionOpen.cover (setup : Setup c A) (semantic : SemanticOpen c A π k) :
    RegionOpen c A π guards k :=
  ((conditional_bounds setup guards).1 semantic).region

theorem RegionOpen.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : RegionOpen t A π guards k ∨ Known t A π k) :
    RegionOpen c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (RegionOpen.shrinks setup valid ext) (Known.earlier setup valid ext)

variable {es ts : List Entry} {e f : Entry}

/-- Agreement on every retained pattern suffices for the value.
The full source list may still change when there is no value. -/
theorem RegionOpen.irrelevance (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, RegionOpen c A e.place guards k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? :=
  splitQuery_irrelevance (guards := insert e.place guards) setup valid law total hp hd ha
    entry other eq (fun j h => agree j (h.imp_left RefinedOpen.region))

theorem RegionOpen.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ j, ¬ RegionOpen c A e.place guards j) ∧
    ((∀ j, ¬ RegionOpen c A e.place guards j) →
      (∀ j, ¬ SemanticOpen c A e.place j) ∧
      (e.outcome.NoValue → NoCompletion c A e.place)) := by
  constructor
  · intro final j need
    exact (sources_complete c A es setup law e entry).mpr final j need.source
  · intro empty
    exact ⟨fun j h => empty j (RegionOpen.cover setup h),
      fun failed => splitQuery_failure (guards := insert e.place guards) setup law entry failed
        (fun j h => empty j (RefinedOpen.region h))⟩

/-- A single pass confining demand to root labels also makes the
retained patterns precise. A wildcard cannot match such a label. -/
theorem RegionOpen.labels {g : Place} (active : g ∈ insert π guards)
    (labels : ∀ j, (splitQuery c A π {g}).needs (ViableDemand c A π) j → ∃ l, j = [.label l]) :
    RegionOpen c A π guards k ↔ RefinedOpen c A π guards k := by
  refine ⟨?_,RefinedOpen.region⟩
  rintro ⟨Φ,l,_,_,matched,_,_,retain⟩
  obtain ⟨j,pattern,needed⟩ := retain g active
  have fixed : Segment.position 0 ∉ Φ.keyOf l := by
    intro wild
    obtain ⟨label,rfl⟩ := labels j needed
    have mem : Segment.position 0 ∈ QueryFinitePattern.finPZero (Φ.keyOf l) :=
      List.mem_map.mpr ⟨_,wild,rfl⟩
    rw [← (QueryFinitePattern.finP_matches pattern).1] at mem
    simp [QueryFinitePattern.finPZero,QueryFinitePattern.finPZ] at mem
  rw [Key.eq_of_matches fixed matched]
  rw [Key.eq_of_matches fixed pattern] at needed
  refine ⟨needed.1,?_⟩
  intro h mem
  obtain ⟨key,hit,pass⟩ := retain h mem
  rw [Key.eq_of_matches fixed hit] at pass
  exact pass.2 h (Set.mem_singleton _)

theorem RegionOpen.scalar
    (labels : ∀ j, ViableDemand c A π j → ∃ l, j = [.label l]) :
    RegionOpen c A π guards k ↔ RefinedOpen c A π guards k :=
  RegionOpen.labels (Set.mem_insert _ _) (fun j h => labels j h.1)

end Lemma.Ir
