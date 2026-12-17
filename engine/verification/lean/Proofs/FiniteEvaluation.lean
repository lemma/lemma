module
public import Proofs.AnswerAssign
public import Proofs.Defined
public import Proofs.Determinism
public import Specification.Ir.Execution

/-! Root evaluation visits a finite list of targets. For each new target the
well-founded read relation gives a finite dependency closure. No estimate of
the size of that closure is needed. -/

@[expose] public section

namespace Lemma.Ir

open Classical

variable {c : Ctx} {Lower : Place → Place → Prop} {G : Memo}

/-- Extend an answer to a finite batch, retaining all earlier entries. -/
theorem WeakAssignment.cover_targets (h : WeakAssignment c Lower G)
    {R : Place → Prop} (defined : ∀ π, R π → G π ≠ none) (targets : List Place)
    (legal : ∀ π ∈ targets, R π) :
    ∃ es, GoodAnsR c (fun _ => R) G es ∧ ∀ π ∈ targets, HasEntry es π := by
  induction targets with
  | nil =>
    exact ⟨[], ⟨⟨by simp, by simp⟩, by simp, by simp⟩, by simp⟩
  | cons π rest ih =>
    obtain ⟨es, hg, covered⟩ := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    have hr := legal π (List.mem_cons_self ..)
    by_cases has : HasEntry es π
    · exact ⟨es, hg, by simpa using And.intro has covered⟩
    obtain ⟨new, good, added⟩ :=
      extend_cover (fun _ _ _ h => h) h hg hr (defined π hr) has
    refine ⟨es ++ new, good, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact added
    obtain ⟨e,he,eq⟩ := covered x hx
    exact ⟨e,List.mem_append_left _ he,eq⟩

/-- A finite evaluation exists without a preassigned maximum number of steps. -/
theorem WeakAssignment.evaluate (h : WeakAssignment c Lower G) :
    ∃ es, Execution.Evaluation c es := by
  let roots := (c.prog.definitions[c.prog.root]?).toList.flatMap fun D =>
    D.members.map fun m => (⟨c.rootInstance.frame m.label, m.expr⟩ : Place)
  have mem (π : Place) : π ∈ roots ↔ c.RootPlace π := by
    simp only [roots, List.mem_flatMap, Option.mem_toList, List.mem_map, Ctx.RootPlace]
    constructor
    · rintro ⟨D,hd,m,hm,rfl⟩
      exact ⟨D,m,hd,hm,rfl⟩
    · rintro ⟨D,m,hd,hm,rfl⟩
      exact ⟨D,hd,m,hm,rfl⟩
  obtain ⟨es,good,full⟩ := h.cover_targets (R := c.RootPlace)
    (fun π hr => h.swept π (.root hr)) roots (fun π => (mem π).mp)
  exact ⟨es, good.1, fun π hr => full π ((mem π).mpr hr), good.2.1⟩

theorem evaluation_of_progress {Fr : Place → Prop} {Ok : Place → Outcome → Prop}
    (hwf : WellFounded Lower) (htr : ∀ a b d, Lower a b → Lower b d → Lower a d)
    (progress : Progress c Fr Ok Lower) (closure : SweptFramed c Fr Ok) :
    ∃ es, Execution.Evaluation c es := by
  obtain ⟨_,h,_,_⟩ := weak_of_progress hwf htr progress closure
  exact h.evaluate

namespace Execution

variable {es fs : List Entry}

theorem entry_mem (h : IsAnswer c es) (hf : IsAnswer c fs)
    (e : Entry) (he : e ∈ es) (found : HasEntry fs e.place) : e ∈ fs := by
  obtain ⟨f,hm,hp⟩ := found
  obtain ⟨ho,hr⟩ := determinism c es fs h hf e he f hm hp.symm
  have eq : e = f := by
    cases e
    cases f
    simp only at hp ho hr
    congr
    exact hp.symm
  exact eq.symm ▸ hm

theorem subset_of_coverage {R : Place → Prop} (h : IsAnswer c es) (hf : IsAnswer c fs)
    (required : ∀ i e, es[i]? = some e → R e.place ∨ ReadLater es i)
    (covered : ∀ π, R π → HasEntry fs π) : es ⊆ fs := by
  let rec covers (i : Nat) (e : Entry) (he : es[i]? = some e) : e ∈ fs := by
    apply entry_mem h hf e (List.mem_of_getElem? he)
    rcases required i e he with hr | ⟨j,a,b,hij,ha,hb,hr⟩
    · exact covered e.place hr
    rw [he] at ha
    cases ha
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (covers j b hb)
    obtain ⟨_,hrd⟩ := (hf.2 k b hk).defd e.place hr
    obtain ⟨f,hm,hp⟩ := List.mem_map.mp (mem_of_ofEntries hrd)
    exact ⟨f,List.mem_of_mem_take hm,hp⟩
  termination_by es.length - i
  decreasing_by
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  exact covers i e hi

/-- Every entry of a root evaluation occurs in every correct answer that
covers the roots, including a sweep or total answer. -/
theorem Evaluation.subset (h : Evaluation c es) (hf : IsAnswer c fs)
    (roots : ∀ π, c.RootPlace π → HasEntry fs π) : es ⊆ fs :=
  subset_of_coverage h.1 hf h.2.2 roots

theorem Evaluation.unique (h : Evaluation c es) (k : Evaluation c fs) :
    ∀ e, e ∈ es ↔ e ∈ fs :=
  fun _ => ⟨fun he => h.subset k.1 k.2.1 he, fun he => k.subset h.1 h.2.1 he⟩

theorem evalLaw_iff {n : Nat} :
    EvalLaw c n es ↔ Evaluation c es ∧ es.length ≤ n :=
  ⟨fun ⟨h, r, b, d⟩ => ⟨⟨h, r, d⟩, b⟩, fun ⟨⟨h, r, d⟩, b⟩ => ⟨h, r, b, d⟩⟩

theorem sweepLaw_iff {n : Nat} :
    SweepLaw c n es ↔ Sweep c es ∧ es.length ≤ n :=
  ⟨fun ⟨h, r, b, d⟩ => ⟨⟨h, r, d⟩, b⟩, fun ⟨⟨h, r, d⟩, b⟩ => ⟨h, r, b, d⟩⟩

theorem totalLaw_iff {n : Nat} :
    TotalLaw c n es ↔ Total c es ∧ es.length ≤ n :=
  ⟨fun ⟨h, r, b, d⟩ => ⟨⟨h, r, d⟩, b⟩, fun ⟨⟨h, r, d⟩, b⟩ => ⟨h, r, b, d⟩⟩

end Execution
end Lemma.Ir
