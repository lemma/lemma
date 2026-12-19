module
public import Proofs.RecursiveSites
public import Proofs.GraphUnion
public import Proofs.QueryGraphs
public import Proofs.QueryOptionalRows

/-! Known keys of a fixed closure over arbitrary row depths. Literal supplied
paths are finite. All open amounts share one recursive site graph. -/

@[expose] public section

namespace Lemma.Ir.Closure.RecursiveSites

open Classical QueryFinitePattern

variable {c : Ctx} {cl : AClosed} {k : Key}

def units (c : Ctx) (cl : AClosed) (d : Nat) : Prop :=
  ∃ g ∈ cl.givens, g.opens = true ∧ Gate c g.definition g.label ∧ OpenUnits c g.definition g.label d

theorem shared_walk {sel : Nat → Nat → Prop} :
    WalkSpells c (units c cl) sel k ↔
      ∃ g ∈ cl.givens, g.opens = true ∧ OpenWalk c g.definition g.label sel k := by
  rw [walkSpells_iff]
  constructor
  · rintro ⟨p,dd,q,l,j,rest,d,site,⟨g,mem,op,gate,u⟩,hp,hk,hr,hs,choice⟩
    exact ⟨g,mem,op,gate,(walkSpells_iff _ _).mpr
      ⟨p,dd,q,l,j,rest,d,site,u,hp,hk,hr,hs,choice⟩⟩
  · rintro ⟨g,mem,op,gate,hw⟩
    obtain ⟨p,dd,q,l,j,rest,d,site,u,hp,hk,hr,hs,choice⟩ := (walkSpells_iff _ _).mp hw
    exact ⟨p,dd,q,l,j,rest,d,site,⟨g,mem,op,gate,u⟩,hp,hk,hr,hs,choice⟩

/-- Literal keys from supplied amounts and the final pass over the request. -/
def literal (c : Ctx) (cl : AClosed) (k : Key) : Prop :=
  (∃ g ∈ cl.givens, (∃, SupKeys c g k) ∧ c.evidence.KeyOfFallback c.prog k) ∨
    (c.req k ≠ none ∧ ∃, ReachSpells c cl k)

theorem literal_finite (legal : c.Intake) : {k | literal c cl k}.Finite := by
  let keys := cl.givens.flatMap fun g => g.supplied.toList.flatMap finPRowKeys
  refine (keys.finite_toSet.union legal.finite).subset ?_
  rintro k (⟨g,hg,⟨D,m,rv,hd,hm,hv,shape,row,hr⟩,fb⟩ | ⟨sup,_⟩)
  · exact .inl (List.mem_flatMap.mpr ⟨g,hg,List.mem_flatMap.mpr
      ⟨rv,by simp [hv],finP_rowKey_mem row⟩⟩)
  · exact .inr sup

theorem literal_concrete (legal : c.Intake) (h : literal c cl k) :
    Segment.position 0 ∉ k := by
  rcases h with ⟨g,hg,⟨D,m,rv,hd,hm,hv,shape,row,hr⟩,fb⟩ | ⟨sup,_⟩
  · obtain ⟨_,_,_,_,_,_,_,clean⟩ := finP_rowKey_prefix shape row
    exact clean
  · exact QuerySimGiven.no_zero_of_req legal sup

theorem literal_spells (legal : c.Intake) :
    (PatternGraph.graph (literal_finite (cl := cl) legal).toFinset).Spells k ↔ literal c cl k := by
  rw [PatternGraph.spells]
  simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p,mem,matchKey⟩
    exact (Key.eq_of_matches (literal_concrete legal mem) matchKey).symm ▸ mem
  · exact fun h => ⟨k,h,finP_matches_self (literal_concrete legal h)⟩

noncomputable def knownGraph (sh : Shaped c.prog c.ann) (legal : c.Intake)
    (cl : AClosed) : KeyGraph :=
  (closedGraph cl (knownSel c cl)).union
    ((siteGraph sh (units c cl) (HasFallback c.prog)).union
      (PatternGraph.graph (literal_finite (cl := cl) legal).toFinset))

theorem known_spells (sh : Shaped c.prog c.ann) (legal : c.Intake) (cl : AClosed) (k : Key) :
    (knownGraph sh legal cl).Spells k ↔ ∃, KnownSpells c cl k := by
  rw [knownGraph,KeyGraph.union_spells,KeyGraph.union_spells,siteGraph_spells,literal_spells legal]
  constructor
  · rintro (own | ⟨walk⟩ | ⟨g,hg,⟨sup⟩,fb⟩ | ⟨sup,reach⟩)
    · exact ⟨⟨0,0⟩,.inl own⟩
    · obtain ⟨g,hg,op,hw⟩ := shared_walk.mp walk
      exact ⟨.inr (.inl ⟨g,hg,.inr ⟨op,hw⟩⟩)⟩
    · exact ⟨.inr (.inl ⟨g,hg,.inl ⟨sup,fb⟩⟩)⟩
    · exact ⟨.inr (.inr ⟨sup,reach⟩)⟩
  · rintro ⟨own | ⟨g,hg,⟨sup,fb⟩ | ⟨op,hw⟩⟩ | ⟨sup,reach⟩⟩
    · exact .inl own
    · exact .inr (.inr (.inl ⟨g,hg,⟨sup⟩,fb⟩))
    · exact .inr (.inl ⟨shared_walk.mpr ⟨g,hg,op,hw⟩⟩)
    · exact .inr (.inr (.inr ⟨sup,reach⟩))

private theorem rows_at {L J : Limits} {F : Key → Prop} {sel : Nat → Nat → Prop}
    (depth : Key.rows k ≤ L.rows) (h : RowsSpelled c J cl F sel k) :
    RowsSpelled c cl F sel k := by
  obtain ⟨g,mem,⟨⟨D,m,rv,hd,hm,hv,shape,row,_⟩,keep⟩ | ⟨op,gate,hw⟩⟩ := h
  · exact ⟨g,mem,.inl ⟨⟨D,m,rv,hd,hm,hv,shape,row,depth⟩,keep⟩⟩
  obtain ⟨p,dd,q,l,j,rest,d,site,u,hp,hk,_,hs,choice⟩ := (walkSpells_iff _ _).mp hw
  exact ⟨g,mem,.inr ⟨op,gate,(walkSpells_iff _ _).mpr
    ⟨p,dd,q,l,j,rest,d,site,u,hp,hk,depth,hs,choice⟩⟩⟩

theorem agrees (sh : Shaped c.prog c.ann) (legal : c.Intake) (cl : AClosed)
    (depth : Key.rows k ≤ L.rows) :
    (knownGraph sh legal cl).Spells k ↔ KnownSpells c cl k := by
  rw [known_spells]
  refine ⟨?_,fun h => ⟨h⟩⟩
  rintro ⟨J,own | rows | ⟨sup,hit | rows⟩⟩
  · exact .inl own
  · exact .inr (.inl (rows_at depth rows))
  · exact .inr (.inr ⟨sup,.inl hit⟩)
  · exact .inr (.inr ⟨sup,.inr (rows_at depth rows)⟩)

end Lemma.Ir.Closure.RecursiveSites
