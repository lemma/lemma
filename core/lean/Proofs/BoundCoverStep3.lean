module
public import Proofs.BoundCoverStep2

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {Mi : Memo}
  (E : Env c A L es Mi) (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o)

theorem IC.of_oc {j : Instance} {cov : Place → Prop} {mad : Instance → Prop}
    (h : OC cov mad (.val (.inst j))) : IC cov mad j := by
  cases h with
  | inst h => exact h

include E hG in
theorem instanceAt_cv {p : Key} {i : Instance} {rs : List Place} (h : InstanceAt c Mi p i rs) :
    IC (Cov c A L es) (Made c es) i ∧ ∀ r ∈ rs, CV c A L es r := by
  induction h with
  | root hq =>
    subst hq
    exact ⟨IC.mk Made.root (by simp), by simp⟩
  | app hi he h hp hq ih =>
    rename_i q p i j n l e rs
    have hcv : CV c A L es ⟨i.frameOf l, e⟩ :=
      ⟨Or.inl (rootPlaces_app E.setup.agrees he (E.inst h)), ih.1, by simp [Instance.frameOf, Frame.bound]⟩
    refine ⟨IC.of_oc (hG _ _ h hcv), fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr; subst hr; exact hcv
  | row hi hD hmm hm ht h hp hq ih =>
    rename_i q p i r l k D m ts t rs rt
    have hcv : CV c A L es ⟨i.frame l, m.expr⟩ := cv_member E ih.1 hD hmm hm
    have hl := hG _ _ hm hcv
    have htc : TC (Cov c A L es) (Made c es) t := by
      cases hl with
      | list hl => exact hl t (List.mem_of_getElem? ht)
    obtain ⟨f1, f2⟩ := forces_cv hG htc h
    refine ⟨IC.of_oc f2, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact hcv
    · exact f1 r hr

include E hG in
theorem pathRead_cv {q : Key} {o : Outcome} {rs : List Place} (h : PathRead c Mi q o rs) :
    OCE c A L es o ∧ ∀ r ∈ rs, CV c A L es r := by
  cases h with
  | inst hi hm =>
    obtain ⟨h1, h2⟩ := instanceAt_cv E hG hi
    exact ⟨VC.inst h1, h2⟩
  | missing hi hm hD hmm hg hb hr hq h =>
    obtain ⟨h1, h2⟩ := instanceAt_cv E hG hi
    refine ⟨OC.raise _ _ _, fun r hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact h2 r hr'
    · simp only [List.mem_singleton] at hr'; subst hr'; exact cv_member E h1 hD hmm h

include E hG in
theorem pathsReadW_cv {w : Outcome} (hw : OCE c A L es w) {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c Mi w ks os rs) :
    (∀ o ∈ os, OCE c A L es o) ∧ ∀ r ∈ rs, CV c A L es r := by
  induction h with
  | nil => simp
  | read hok hp hr ih =>
    obtain ⟨p1, p2⟩ := pathRead_cv E hG hp
    refine ⟨fun o ho => ?_, fun r hr' => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact p1
      · exact ih.1 o ho
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact p2 r hr'
      · exact ih.2 r hr'
  | wrong hw' hr ih =>
    refine ⟨fun o ho => ?_, ih.2⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hw
    · exact ih.1 o ho

end BoundProof

end Lemma.Ir
