module
public import Proofs.Query.WidePaths

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π ρ : Place} {k : Key} {guards : Set Place}

/-- Shrinking keeps the same selected start. The final pending
origin may generalize from a concrete row to a representative. -/
theorem WideVisited.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : WideVisited t A π ρ) :
    ∃ prior, PRel (c.widening A) ρ prior ∧ WideVisited c A π prior := by
  obtain ⟨σ,⟨present,can,seed⟩,pend⟩ := later
  obtain ⟨prior,rel,earlier⟩ := sim_pending_widening setup valid ext pend (PRel.refl _ σ)
  have pending := sim_mayBePresent (SimWorlds.widening setup valid ext)
    (simNoFallback_widening c A) present (simAgree_widening valid ext _)
    (simOkS_widening setup valid ext _) (PRel.refl _ π)
  refine ⟨prior,rel,σ,⟨pending,WideCan.shrinks setup valid ext can,?_⟩,earlier⟩
  rcases seed with plain | ⟨single,read,viable⟩
  · exact .inl plain
  refine .inr ⟨single,?_,WideCan.shrinks setup valid ext viable⟩
  obtain ⟨p,related,sim⟩ := sim_mayRead (SimWorlds.widening setup valid ext)
    (simNoFallback_widening c A) read (simAgree_widening valid ext _)
    (simOkS_widening setup valid ext _) (PRel.refl _ _)
  have frame : ∀ {w p}, MayRead' w π p → p.frame = π.frame := by
    obtain ⟨Φ,d,test,body,ty,rfl⟩ := single
    intro w p h
    rcases singleton_choice_read h with rfl | rfl | rfl <;> rfl
  have same : σ = p := by
    have frames := (frame read).trans (frame sim).symm
    have expr := related.1
    cases p
    cases σ
    congr
  exact same.symm ▸ sim

theorem WidePaths.shrinks (setup : Setup c A) (valid : Setup t A) (ext : Extends c t)
    (later : WidePaths t A π guards k) : WidePaths c A π guards k := by
  obtain ⟨Φ,l,visit,free,matchKey,missing,sited,retain⟩ := later
  have sites : c.RowsSited k := sited.congr (Ctx.evidence_eq ext.1 ext.2.2.1)
  obtain ⟨ρ,related,earlier⟩ := visit.shrinks setup valid ext
  obtain ⟨Ψ,rfl,rel⟩ := QuerySim.prel_mk related
  have gen := FRel.keyOf rel l
  refine ⟨Ψ,l,earlier,IRel.argument_none (FRel.instance rel) l free,
    gen.matches (fun h => h) matchKey sites,?_,sites,retain.map setup valid ext ?_⟩
  · cases h : c.req k with
    | none => rfl
    | some v =>
      have same := ext.2.2.2.1 _ v h
      rw [missing] at same
      cases same
  · rintro q ⟨j,hit,need⟩
    have prior := QueryTheorems.needed_shrinks setup valid ext q j need
    have rows : c.RowsSited j := by obtain ⟨_,_,_,_,_,_,sites⟩ := prior; exact sites
    exact ⟨j,gen.matches (fun h => h) hit rows,prior⟩

theorem WidePaths.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : WidePaths t A π guards k ∨ Known t A π k) :
    WidePaths c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (WidePaths.shrinks setup valid ext) (Known.earlier setup valid ext)

end Lemma.Ir
