module
public import Proofs.Query.ChoiceSeeds
public import Proofs.Query.SelectedClosure

/-! A viability test with receivers from the widening world of the
current request. Its failure excludes every successful extension. -/

@[expose] public section
namespace Lemma.Ir

abbrev WideReceiver (c : Ctx) (A : Annotations) (π : Place) (i : Instance) :=
  MayOut (c.widening A) π (.val (.inst i))

abbrev WideCan (c : Ctx) (A : Annotations) := CanValueFor c (WideReceiver c A)

/-- A pending source is retained only when the root can return and, for
a single choice, a viable immediate read can lead to this source. -/
def WideDemand (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  SourceDemand c A π k ∧ WideCan c A π ∧
  (Lemma.Link.CloseLoop.OneChoice π → ∃ ρ, MayRead' (c.widening A) π ρ ∧
    WideCan c A ρ ∧ SourceDemand c A ρ k)

variable {c t : Ctx} {A : Annotations} {π ρ : Place} {k : Key}

theorem widening_projection_coverage {es : List Entry} (setup : Setup c A)
    (valid : Setup t A) (ext : Extends c t) (law : TotalLaw t es) :
    ∀ i e, es[i]? = some e →
      ProjectionCoverage (c.widening A) (WideReceiver c A) (Memo.ofEntries (es.take i)) e.place := by
  intro i e _ Φ x l ds ty _ j found Ψ rel
  obtain ⟨idx,a,_,ha,loc,out⟩ := Memo.ofEntries_take found
  have cov := sim_mayOut (SimWorlds.answer setup valid ext) (simNoFallback_widening c A)
    (QueryIrrelevance.answer_sound valid law idx a ha).1
    (simAgree_answer valid ext _) (simOkS_answer _) (π₂ := ⟨Ψ,x⟩)
    (by rw [loc]; exact PRel.ofFrame rel)
  rw [out] at cov
  exact Covered.inst cov

theorem WideCan.no_completion (setup : Setup c A) (impossible : ¬ WideCan c A π) :
    NoCompletion c A π := by
  rintro t ext ⟨valid,_,_,_,es,law,e,he,rfl,v,hv⟩
  exact unavoidable_of_receivers ext.1 law.1 (widening_projection_coverage setup valid ext law)
    he (.never impossible) valid.empty_path v hv

theorem WideCan.guard {Φ : Frame} {test body d : Expr} {ty : Ty}
    (can : WideCan c A ⟨Φ,.choose d [(test,body)] ty⟩) :
    WideCan c A ⟨Φ,test⟩ := by
  cases can with
  | strict form => cases form
  | choose h =>
    simp only [List.reverse_singleton] at h
    cases h with
    | body hc | rest hc => exact hc

theorem SemanticNeeded.wide (setup : Setup c A) (need : SemanticNeeded c A π k) :
    WideDemand c A π k := by
  obtain ⟨_,w,ext,success,_⟩ := need.completion
  have root : WideCan c A π := Classical.byContradiction
    fun h => WideCan.no_completion setup h w ext success
  refine ⟨covering c A setup π k need,root,?_⟩
  rintro ⟨Φ,d,test,body,ty,rfl⟩
  have pick := need.choose_using (F := fun p => MayRead' (c.widening A)
      ⟨Φ,.choose d [(test,body)] ty⟩ p ∧ SourceDemand c A p k) setup (by
    intro r entries i e p ext valid total get loc mem source
    have read := (QueryIrrelevance.answer_sound valid total i e get).2 p mem
    rw [loc] at read
    obtain ⟨σ,rel,sim⟩ := sim_mayRead (SimWorlds.answer setup valid ext)
      (simNoFallback_widening c A) read (simAgree_answer valid ext _)
      (simOkS_answer _) (PRel.refl _ _)
    have frame : ∀ {w p}, MayRead' w ⟨Φ,.choose d [(test,body)] ty⟩ p → p.frame = Φ := by
      intro w p h
      rcases singleton_choice_read h with rfl | rfl | rfl <;> rfl
    have same : p = σ := by
      have frames := (frame read).trans (frame sim).symm
      have expr := rel.1
      cases p
      cases σ
      congr
    exact ⟨same.symm ▸ sim,source⟩)
  rcases pick with ⟨read,source⟩ | ⟨⟨read,source⟩,ok⟩ | ⟨⟨read,source⟩,ok⟩
  · exact ⟨_,read,WideCan.guard root,source⟩
  · exact ⟨_,read,Classical.byContradiction (fun h => ok (WideCan.no_completion setup h)),source⟩
  · exact ⟨_,read,Classical.byContradiction (fun h => ok (WideCan.no_completion setup h)),source⟩

end Lemma.Ir
