module
public import Proofs.BoundCoverStep1

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem mapM_option_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {ps : List β},
    l.mapM f = some ps → ∀ p ∈ ps, ∃ x ∈ l, f x = some p
  | [], ps, h, p, hp => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hp
  | x :: xs, ps, h, p, hp => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨x, List.mem_cons_self, hy⟩
    · obtain ⟨z, hz, hf⟩ := mapM_option_mem hys p hp
      exact ⟨z, List.mem_cons_of_mem _ hz, hf⟩

theorem keyPlaces_mem {P : Program} {j : Instance} {ps : List Place} (h : keyPlaces P j = some ps) :
    ∃ D, P.definitions[j.definition]? = some D ∧ ∀ p ∈ ps, ∃ l m, D.member l = some m ∧
      p = ⟨j.frame l, m.expr⟩ := by
  unfold keyPlaces at h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨D, hD, fun p hp => ?_⟩
  obtain ⟨l, -, hl⟩ := mapM_option_mem h p hp
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨l, m, hm, rfl⟩

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {Mi : Memo}
  (E : Env c A L es Mi) (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o)

include E hG in
theorem keys_cv {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c Mi ts rs os) (hts : ∀ t ∈ ts, TC (Cov c A L es) (Made c es) t) :
    (∀ r ∈ rs, CV c A L es r) ∧ ∀ o ∈ os, OCE c A L es o := by
  induction h with
  | nil => simp
  | cons hf hp hk hr ih =>
    rename_i t rest j ps rt rr oks os
    obtain ⟨ih1, ih2⟩ := ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨f1, f2⟩ := forces_cv hG (hts t List.mem_cons_self) hf
    have hj : IC (Cov c A L es) (Made c es) j := by
      cases f2 with
      | inst h => exact h
    obtain ⟨D, hD, hpl⟩ := keyPlaces_mem hp
    have hps : ∀ p ∈ ps, CV c A L es p := by
      intro p hp'
      obtain ⟨l, m, hm, rfl⟩ := hpl p hp'
      obtain ⟨o, ho⟩ := gets_entry hk _ hp'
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
