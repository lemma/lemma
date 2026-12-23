module
public import Proofs.Query.StableWidePaths

/-! Add only the comparison request's missing non-fallback keys on
paths already made. This keeps the extension admissible even when the
requests differ on unrelated row counts. -/

@[expose] public section
namespace Lemma.Ir
namespace WideMerge
open QueryIrrelevance Classical

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}

noncomputable def merge (c t : Ctx) : Ctx :=
  { c with req := fun k => if c.PathMade k then mix c t k else none }

theorem on_path (made : c.PathMade k) : (merge c t).req k = mix c t k := by
  simp [merge,made]

theorem path (present : (merge c t).req k ≠ none) : c.PathMade k := by
  by_contra absent
  simp [merge,absent] at present

theorem extends_left (setup : Setup c A) : Extends c (merge c t) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro j v hit
    rw [on_path (setup.intake.made j (by simp [hit]))]
    exact mix_ext hit
  · intro j free present
    have := path present
    rw [on_path this] at present
    obtain ⟨p,l,d,D,m,eq,site,defn,member,given,_⟩ := (mix_new' free present).1
    exact ⟨p,l,d,D,m,eq,site,defn,member,given⟩

theorem admissible (setup : Setup c A) (valid : Setup t A)
    (hp : t.prog = c.prog) (ha : t.ann = c.ann) : Setup (merge c t) A := by
  have ext := extends_left (t := t) setup
  refine ⟨setup.planned,setup.ann,⟨?_,?_,?_⟩⟩
  · intro j present
    rw [on_path (path present)] at present
    exact (widens_mix setup valid hp ha).2 _ present
  · intro j present q l i rest eq
    obtain ⟨n,rows,bounds⟩ := path present q l i rest eq
    exact ⟨n,ext.2.2.2.1 _ _ rows,bounds⟩
  · refine (setup.intake.finite.union valid.intake.finite).subset ?_
    intro j present
    by_cases free : c.req j = none
    · have h : (merge c t).req j ≠ none := present
      rw [on_path (path h)] at h
      exact .inr (mix_new' free h).2
    · exact .inl free

theorem agrees {es : List Entry}
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es)
    (entry : HasEntry es π) (hp : t.prog = c.prog) (ha : t.ann = c.ann)
    (known : ∀ j, Known c A π j → t.req j = c.req j)
    (used : SourceDemand (merge c t) A π k ∨ Known (merge c t) A π k) :
    t.req k = (merge c t).req k := by
  have ext := extends_left (t := t) setup
  have ok := admissible setup valid hp ha
  have old : c.HasValue k → Reach c A π k → t.req k = (merge c t).req k := by
    intro value reached
    have h : Known c A π k := ⟨reached,value⟩
    exact (known k h).trans (h.fixed ext).symm
  by_cases same : t.req k = (merge c t).req k
  · exact same
  have active : c.PathMade k ∧ Reach c A π k := by
    rcases used with missing | seen
    · have prior := QueryTheorems.needed_shrinks setup ok ext π k missing
      exact ⟨SourceDemand.made setup law entry prior,EmptyQuery.needed_reach prior⟩
    · rcases Known.earlier setup ok ext seen with h | ⟨reached,_,present⟩
      · exact (same (old h.2 h.1)).elim
      · exact ⟨path present,reached⟩
  by_cases value : c.HasValue k
  · exact old value active.2
  rw [on_path active.1]
  have free : c.req k = none := Classical.byContradiction fun h => value (.inl h)
  by_cases openKey : NK c k
  · simp [mix,free,openKey]
  · have absent : t.req k = none := by
      by_contra supplied
      have legal := valid.intake.legal k supplied
      rw [Ctx.evidence_eq hp ha,hp] at legal
      exact value (.inr (keyOfFallback_of_keyOf setup legal openKey))
    simp [mix,free,absent]

end WideMerge
end Lemma.Ir
