module
public import Proofs.Query.PatternWitness
public import Proofs.QueryFinite
public import Proofs.Query.DecisionSchedule

@[expose] public section

namespace Lemma.Ir.PatternWitness

open Classical QueryFinitePattern

variable {c : Ctx} {A : Annotations} {π g : Place} {k j : Key}
  {es : List Entry} {support : List Key} {r : GuardResult}

/-- Collect the finite source patterns over the complete answer,
including arms not taken. A nominally inactive arm can still occur
in an exclusion proof and needs its own pattern coverage. -/
theorem finite_support (setup : Setup c A) (law : TotalLaw c es) :
    ∃ support, Supports c A es support := by
  choose paths spec using fun e (he : e ∈ es) => QueryFinite.needed_pattern setup law he
  refine ⟨es.attach.flatMap (fun e => (paths e.val e.property).toList),?_⟩
  rintro π ⟨e,he,rfl⟩ k source
  obtain ⟨p,hp,matched⟩ := (spec e he k).mp source
  exact ⟨p,List.mem_flatMap.mpr ⟨⟨e,he⟩,List.mem_attach _ _,Finset.mem_toList.mpr hp⟩,
    matched,fun j hit _ _ => (spec e he j).mpr ⟨p,hp,hit⟩⟩

theorem part_entry {Φ : Frame} {e p : Expr} (law : TotalLaw c es)
    (entry : HasEntry es ⟨Φ,e⟩) (part : p ∈ e.framedParts) : HasEntry es ⟨Φ,p⟩ := by
  obtain ⟨x,hx,loc⟩ := entry
  have placed := law.2.2 x hx
  rw [loc] at placed
  exact law.2.1 _ (.read placed (.part part))

theorem name_entry {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
    (law : TotalLaw c es) (entry : HasEntry es ⟨Φ,.name l⟩)
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) : HasEntry es ⟨Φ.instance.frame l,m.expr⟩ := by
  obtain ⟨x,hx,loc⟩ := entry
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have step := step_full law.1 hi
  rw [loc] at step
  generalize x.reads = rs at step
  cases step with
  | «name» hd hm read =>
    rw [definition] at hd
    cases hd
    rw [member] at hm
    cases hm
    obtain ⟨n,y,hn,place,_⟩ := QueryDepthW.Rank.RKA.entry_of_memo read
    exact ⟨y,List.mem_of_getElem? hn,place⟩

/-- Adding source matches can only increase the chance of viability. -/
theorem viable_move (law : TotalLaw c es) (entry : HasEntry es π)
    (move : ∀ ρ, HasEntry es ρ → SourceDemand c A ρ k → SourceDemand c A ρ j)
    (need : ViableDemand c A π k) : ViableDemand c A π j := by
  refine ⟨move π entry need.1,need.2.1,?_⟩
  rintro Φ d test body ty rfl
  rcases need.2.2 Φ d test body ty rfl with cond | yes | no
  · exact .inl (move _ (part_entry law entry (by
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) cond)
  · exact .inr (.inl ⟨move _ (part_entry law entry (by
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) yes.1,yes.2⟩)
  · exact .inr (.inr ⟨move _ (part_entry law entry (by
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) no.1,no.2⟩)

/-- Exclusion has the opposite polarity. A representative must
preserve positive matches, including the ones at nested guards. -/
theorem exclusion_move (law : TotalLaw c es) (entry : HasEntry es π)
    (move : ∀ ρ, HasEntry es ρ → SourceDemand c A ρ k → SourceDemand c A ρ j)
    (drop : SplitExclusion c A g r j π) : SplitExclusion c A g r k π := by
  induction drop with
  | absent h => exact .absent fun need => h (move _ entry need)
  | blocked h => exact .blocked h
  | prim _ ih =>
    exact .prim fun p hp => ih p hp (part_entry law entry hp)
  | «name» definition member _ ih =>
    exact .name definition member (ih (name_entry law entry definition member))
  | branch guard _ _ yes no =>
    refine .branch (fun source => guard (move _ (part_entry law entry ?_) source))
      (fun h => yes h (part_entry law entry ?_)) (fun h => no h (part_entry law entry ?_))
    all_goals simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]

end Lemma.Ir.PatternWitness
