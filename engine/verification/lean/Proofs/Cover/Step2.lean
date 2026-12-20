module
public import Proofs.Cover.Step1

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem keyPlaces_mem {P : Program} {j : Instance} {ps : List Place} (h : keyPlaces P j = some ps) :
    ∃ D, P.definitions[j.definition]? = some D ∧ ∀ p ∈ ps, ∃ l m, D.member l = some m ∧
      p = ⟨j.frame l, m.expr⟩ := by
  unfold keyPlaces at h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨D, hD, fun p hp => ?_⟩
  obtain ⟨l, -, hl⟩ := Lemma.Ir.FRFoldKeyed.mapM_mem h p hp
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨l, m, hm, rfl⟩

variable {c : Ctx} {A : Annotations} {es : List Entry} {Mi : Memo}
  (E : Env c A es Mi) (hG : ∀ π o, Mi π = some o → CV c A es π → OCE c A es o)

include E hG in
theorem keys_cv {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c Mi ts rs os) (hts : ∀ t ∈ ts, TC (Cov c A es) (Made c es) t) :
    (∀ r ∈ rs, CV c A es r) ∧ ∀ o ∈ os, OCE c A es o := by
  induction h with
  | nil => simp
  | cons hf hp hk hr ih =>
    rename_i t rest j ps rt rr oks os
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨f1, f2⟩ := forces_cv hG (hts t List.mem_cons_self) hf
    have hj : IC (Cov c A es) (Made c es) j := by
      cases f2 with
      | inst h => exact h
    obtain ⟨D, hD, hpl⟩ := keyPlaces_mem hp
    have hps : ∀ p ∈ ps, CV c A es p := by
      intro p hp'
      obtain ⟨l, m, hm, rfl⟩ := hpl p hp'
      obtain ⟨o, ho⟩ := Lemma.Ir.gets_defd hk _ hp'
      exact cv_member E hj hD hm ho
    refine ⟨fun r hr' => ?_, fun o ho => ?_⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact f1 r hr'
        · exact hps r hr'
      · exact ih1 r hr'
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact f2
      · rcases List.mem_append.mp ho with ho | ho
        · exact gets_cv hG hk hps o ho
        · exact ih2 o ho
  | none hf hn hr ih =>
    rename_i t rest o rt rr os
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨f1, f2⟩ := forces_cv hG (hts t List.mem_cons_self) hf
    refine ⟨fun r hr' => ?_, fun o' ho => ?_⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact f1 r hr'
      · exact ih1 r hr'
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact f2
      · exact ih2 o' ho

end BoundProof

end Lemma.Ir
