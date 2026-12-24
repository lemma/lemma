module
public import Specification.Ir.PathDemand
public import Proofs.Query.DecisionPasses

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π g : Place} {k p q : Key} {guards : Set Place}
    {src dst : Place → Prop} {r : GuardResult}

theorem ViableSources.map (need : ViableSources t A π src)
    (same : (t.accepting A).ctx = (c.accepting A).ctx)
    (move : ∀ ρ, src ρ → dst ρ) : ViableSources c A π dst := by
  unfold ViableSources at need
  rw [same] at need
  refine ⟨move π need.1,need.2.1,?_⟩
  intro Φ d test body ty eq
  exact (need.2.2 Φ d test body ty eq).imp (move _) fun arms =>
    arms.imp (And.imp_left (move _)) (And.imp_left (move _))

theorem SourceExclusion.pull {stop next : Place → Prop} {b : GuardResult}
    (exclude : SourceExclusion c stop g r dst π)
    (prog : t.prog = c.prog) (blocked : ∀ q, stop q → next q)
    (compat : ∀ x, b = .decision x → r = .decision x)
    (move : ∀ ρ, src ρ → dst ρ) : SourceExclusion t next g b src π := by
  induction exclude with
  | absent h => exact .absent fun need => h (move _ need)
  | blocked h => exact .blocked (blocked _ h)
  | prim _ ih => exact .prim ih
  | «name» definition member _ ih => exact .name (by rw [prog]; exact definition) member ih
  | branch guard _ _ yes no =>
    exact .branch (fun need => guard (move _ need))
      (fun h => yes (fun eq => compat _ (h (by rwa [prog]))))
      (fun h => no (fun eq => compat _ (h (by rwa [prog]))))

theorem ExcludesSources.pull (exclude : ExcludesSources c A g r dst π)
    (prog : t.prog = c.prog) (same : (t.accepting A).ctx = (c.accepting A).ctx)
    (move : ∀ ρ, src ρ → dst ρ) : ExcludesSources t A g r src π := by
  refine SourceExclusion.pull exclude prog ?_ (fun _ h => h) move
  intro q h
  rwa [same]

theorem PatternNeeded.active (retain : PatternNeeded c A π guards p) :
    PathActive c A π guards p := by
  have decisions := PatternNeeded.decisions.mp retain
  obtain ⟨j,hit,viable,_⟩ := decisions π (Set.mem_insert _ _)
  refine ⟨ViableSources.map viable rfl (fun _ src => ⟨j,hit,src⟩),?_⟩
  intro guard mem
  obtain ⟨x,hx,_,survives⟩ := decisions guard mem
  rcases survives with keep|keep
  · exact ⟨false,fun drop => keep (drop.pull rfl rfl (fun _ src => ⟨x,hx,src⟩))⟩
  · exact ⟨true,fun drop => keep (drop.pull rfl rfl (fun _ src => ⟨x,hx,src⟩))⟩

theorem PathActive.concrete (active : PathActive c A π guards p)
    (fixed : Segment.position 0 ∉ p) (hit : Key.Matches p k) :
    PatternNeeded c A π guards p := by
  have same : PathSource c A p = fun ρ => SourceDemand c A ρ k := by
    funext ρ
    apply propext
    constructor
    · rintro ⟨j,hj,source⟩
      rwa [(Key.eq_of_matches fixed hit).trans (Key.eq_of_matches fixed hj).symm]
    · exact fun source => ⟨k,hit,source⟩
  unfold PathActive at active
  rw [same] at active
  apply PatternNeeded.decisions.mpr
  intro guard mem
  obtain ⟨b,keep⟩ := active.2 guard mem
  refine ⟨k,hit,active.1,?_⟩
  cases b
  · exact .inl keep
  · exact .inr keep

theorem RegionNeeded.path (need : RegionNeeded c A π guards k) : PathDemand c A π guards k := by
  obtain ⟨Φ,l,pend,free,matched,missing,sited,retain⟩ := need
  exact ⟨Φ,l,pend,free,matched,missing,sited,retain.active⟩

theorem PathDemand.source (need : PathDemand c A π guards k) : SourceDemand c A π k := by
  obtain ⟨Φ,l,pend,free,matched,missing,sited,_⟩ := need
  exact ⟨Φ,l,pend,free,matched,missing,sited⟩

theorem PathDemand.cover (setup : Setup c A) (semantic : SemanticNeeded c A π k) :
    PathDemand c A π guards k := (RegionNeeded.cover setup semantic).path

theorem PathDemand.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : PathDemand t A π guards k) : PathDemand c A π guards k := by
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
  · have move : ∀ ρ, PathSource t A (Φ.keyOf l) ρ → PathSource c A (Ψ.keyOf l) ρ := by
      rintro ρ ⟨j,hit,need⟩
      have prior := QueryTheorems.needed_shrinks setup valid ext ρ j need
      have rows : c.RowsSited j := by obtain ⟨_,_,_,_,_,_,sites⟩ := prior; exact sites
      exact ⟨j,gen.matches (fun h => h) hit rows,prior⟩
    have same := congrArg World.ctx (Ctx.accepting_congr (A := A) ext.1 ext.2.1 ext.2.2.1)
    refine ⟨retain.1.map same move,?_⟩
    intro g active
    obtain ⟨b,keep⟩ := retain.2 g active
    exact ⟨b,fun excluded => keep (excluded.pull ext.1 same move)⟩

theorem PathDemand.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : PathDemand t A π guards k ∨ Known t A π k) :
    PathDemand c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (PathDemand.shrinks setup valid ext) (Known.earlier setup valid ext)

variable {es ts : List Entry} {e f : Entry}

/-- Agreement on every retained pattern suffices for the value.
The full source list may still change when there is no value. -/
theorem PathDemand.irrelevance (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (agree : ∀ k, PathDemand c A e.place guards k ∨ Known c A e.place k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? :=
  RegionNeeded.irrelevance (guards := guards) setup valid law total hp hd ha
    entry other eq (fun j h => agree j (h.imp_left RegionNeeded.path))

theorem PathDemand.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ j, ¬ PathDemand c A e.place guards j) ∧
    ((∀ j, ¬ PathDemand c A e.place guards j) →
      (∀ j, ¬ SemanticNeeded c A e.place j) ∧
      (e.outcome.NoValue → NoCompletion c A e.place)) := by
  constructor
  · intro final j need
    exact (sources_complete c A es setup law e entry).mpr final j need.source
  · intro empty
    exact (RegionNeeded.done (guards := guards) setup law entry).2
      (fun j h => empty j h.path)

theorem Key.Matches.same_label {l : Nat} (hit : Key.Matches p [.label l])
    (other : Key.Matches p k) : k = [.label l] := by
  have fixed : Segment.position 0 ∉ p := by
    intro wild
    have mem : Segment.position 0 ∈ QueryFinitePattern.finPZero p :=
      List.mem_map.mpr ⟨_,wild,rfl⟩
    rw [← (QueryFinitePattern.finP_matches hit).1] at mem
    simp [QueryFinitePattern.finPZero,QueryFinitePattern.finPZ] at mem
  exact (Key.eq_of_matches fixed other).trans (Key.eq_of_matches fixed hit).symm

theorem PathDemand.concrete (need : PathDemand c A π guards k)
    (label : ∃ l, k = [.label l]) : RegionNeeded c A π guards k := by
  obtain ⟨Φ,l,pend,free,matched,missing,sited,retain⟩ := need
  refine ⟨Φ,l,pend,free,matched,missing,sited,retain.concrete ?_ matched⟩
  intro wild
  obtain ⟨j,rfl⟩ := label
  have mem : Segment.position 0 ∈ QueryFinitePattern.finPZero (Φ.keyOf l) :=
    List.mem_map.mpr ⟨_,wild,rfl⟩
  rw [← (QueryFinitePattern.finP_matches matched).1] at mem
  simp [QueryFinitePattern.finPZero,QueryFinitePattern.finPZ] at mem

end Lemma.Ir
