module
public import Proofs.Query.StableWidening

/-! Successful viability proofs transport from a more informed request
to an earlier one, even when a concrete row becomes a representative. -/

@[expose] public section
namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π ρ : Place} {k : Key}

theorem CanValueFor.simulate {R T : Place → Instance → Prop} {w : World}
    (program : t.prog = c.prog)
    (instances : ∀ {Φ Ψ e i}, R ⟨Φ,e⟩ i → FRel w Φ Ψ → ∃ j, T ⟨Ψ,e⟩ j ∧ IRel w i j)
    (can : CanValueFor t R π) :
    ∀ Ψ, FRel w π.frame Ψ → CanValueFor c T ⟨Ψ,π.expr⟩ := by
  induction can using CanValueFor.rec
    (motive_2 := fun Φ bs d _ => ∀ Ψ, FRel w Φ Ψ → CanChooseFor c T Ψ bs d) with
  | @given Φ l fb _ ih =>
    intro Ψ rel
    refine .given fun e Ω hit => ?_
    have linked := FRel.instance rel
    cases arg : Φ.instance.argument l with
    | none => rw [linked.argument_none _ arg] at hit; contradiction
    | some a =>
      rcases linked.argument_cases arg with ⟨b,h,tr⟩ | ⟨_,_,h,_⟩
      · rw [hit] at h
        cases h
        cases tr with
        | same => exact ih _ _ arg _ .same
        | pending r => exact ih _ _ arg _ r
      · rw [hit] at h; contradiction
  | @«name» Φ l _ ih =>
    intro Ψ rel
    refine .name fun D m hd hm => ?_
    have linked := FRel.instance rel
    rw [linked.definition,← program] at hd
    exact ih _ _ hd hm _ (FRel.ofInstance linked _)
  | @binder Φ i _ ih =>
    intro Ψ rel
    refine .binder fun e Ω hit known => ?_
    simp only [Frame.binders,List.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨⟨⟨a,pos⟩,op⟩,atΨ,rfl⟩ := hit
    have idx := (List.getElem?_eq_some_iff.mp atΨ).1
    rw [QuerySimBasic.FRel.length rel] at idx
    have atΦ := List.getElem?_eq_getElem idx
    generalize Φ.bound[i] = pair at atΦ
    obtain ⟨⟨b,j⟩,x⟩ := pair
    obtain ⟨b',j',mapped,link⟩ := FRel.bound rel i atΦ
    rw [atΨ] at mapped
    simp only [Option.some.injEq,Prod.mk.injEq] at mapped
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := mapped
    simp only [Frame.positions,List.getElem?_map,atΨ,Option.map_some,ne_eq,Option.some.injEq] at known
    rcases link with ⟨rfl,tr⟩ | ⟨_,zero,_⟩
    · cases tr with
      | same => exact ih _ _ (by simp [Frame.binders,atΦ]) (by simpa [Frame.positions,atΦ] using known) _ .same
      | pending r => exact ih _ _ (by simp [Frame.binders,atΦ]) (by simpa [Frame.positions,atΦ] using known) _ r
    · exact (known zero).elim
  | strict form _ ih => exact fun Ψ rel => .strict form (fun p h => ih p h Ψ rel)
  | andNone => exact fun _ _ => .andNone
  | orNone => exact fun _ _ => .orNone
  | and hp _ ih => exact fun Ψ rel => .and hp (ih Ψ rel)
  | or hp _ ih => exact fun Ψ rel => .or hp (ih Ψ rel)
  | choose _ ih => exact fun Ψ rel => .choose (ih Ψ rel)
  | project _ receiver hd hm _ operand member =>
    intro Ψ rel
    obtain ⟨j,hj,linked⟩ := instances receiver rel
    exact .project (operand Ψ rel) hj (by rw [linked.definition,← program]; exact hd)
      hm (member _ (FRel.ofInstance linked _))
  | default _ ih Ψ rel => exact .default (ih Ψ rel)
  | body _ _ guard arm Ψ rel => exact .body (guard Ψ rel) (arm Ψ rel)
  | rest _ _ guard rest Ψ rel => exact .rest (guard Ψ rel) (rest Ψ rel)

theorem WideCan.shrinks (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (can : WideCan t A π) : WideCan c A π := by
  refine CanValueFor.simulate (w := c.widening A) ext.1 ?_ can π.frame .same
  intro Φ Ψ e i recv rel
  exact Covered.inst (sim_mayOut (SimWorlds.widening setup valid ext)
    (simNoFallback_widening c A) recv (simAgree_widening valid ext _)
    (simOkS_widening setup valid ext _) (PRel.ofFrame rel))

theorem WideDemand.shrinks (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (need : WideDemand t A π k) :
    WideDemand c A π k := by
  have shrink := fun p => QueryTheorems.demand_shrinks setup valid ext p k
  refine ⟨shrink π need.1,WideCan.shrinks setup valid ext need.2.1,?_⟩
  intro single
  obtain ⟨p,read,can,src⟩ := need.2.2 single
  obtain ⟨σ,rel,sim⟩ := sim_mayRead (SimWorlds.widening setup valid ext)
    (simNoFallback_widening c A) read (simAgree_widening valid ext _)
    (simOkS_widening setup valid ext _) (PRel.refl _ _)
  have frame : ∀ {w p}, MayRead' w π p → p.frame = π.frame := by
    obtain ⟨Φ,d,test,body,ty,rfl⟩ := single
    intro w p h
    rcases singleton_choice_read h with rfl | rfl | rfl <;> rfl
  have same : p = σ := by
    have frames := (frame read).trans (frame sim).symm
    have expr := rel.1
    cases p
    cases σ
    congr
  exact ⟨p,same.symm ▸ sim,WideCan.shrinks setup valid ext can,shrink p src⟩

theorem WideDemand.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : WideDemand t A π k ∨ Known t A π k) :
    WideDemand c A π k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (WideDemand.shrinks setup valid ext) (Known.earlier setup valid ext)

end Lemma.Ir
