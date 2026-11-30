module
public import Proofs.BoundCoverStep3

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {Mi : Memo}
  (E : Env c A L es Mi) (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o)

include E hG in
theorem sizePlaces_cv {names : List (Nat × Nat)} {os osS : List Outcome}
    (hos : ∀ o ∈ os, OCE c A L es o) (h : Gets Mi (sizePlaces names os) osS) :
    (∀ p ∈ sizePlaces names os, CV c A L es p) ∧ ∀ o ∈ osS, OCE c A L es o := by
  have hp : ∀ p ∈ sizePlaces names os, CV c A L es p := by
    intro p hp
    obtain ⟨m, u, j, hj, rfl⟩ := sizePlaces_mem hp
    obtain ⟨o, ho⟩ := gets_entry h _ hp
    exact cv_size E (IC.of_oc (hos _ hj)) ho
  exact ⟨hp, gets_cv hG h hp⟩

mutual

theorem readsSup_cv (E : Env c A L es Mi)
    (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o) {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rs : List Place} {o : Outcome} (h : ReadsSup c Mi Φ i l Tm T rv rs o)
    (hrow : ∀ dd n j, j < n → (T = .list (.inst {dd}) ∨ T = .list (.row dd)) → rv = .rows n →
      Made c es (.mk dd (i.path ++ [.label l, .position (j + 1)]) [])) :
    (∀ r ∈ rs, CV c A L es r) ∧ OCE c A L es o := by
  cases h with
  | wrong h => exact ⟨by simp, OC.raise _ _ _⟩
  | bool => exact ⟨by simp, VC.bool _⟩
  | num h => exact ⟨by simp, VC.num _⟩
  | text h => exact ⟨by simp, VC.text _⟩
  | amount hs hj h ho =>
    obtain ⟨p1, p2⟩ := pathsReadW_cv E hG (OC.raise _ _ _) hj
    obtain ⟨s1, s2⟩ := sizePlaces_cv E hG p1 h
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact p2 r hr
      · exact s1 r hr
    · refine strict_oc (fun x hx => ?_) ho (fun vs _ o' ho' => suppliedOut_oc ho')
      rcases List.mem_append.mp hx with hx | hx
      · exact p1 x hx
      · exact s2 x hx
  | ratio hs ho =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp ho
    have hr' : OCE c A L es r := primOut_oc hr
    refine ⟨by simp, ?_⟩
    cases r with
    | violation S hS => exact hr'
    | val v => cases v <;> first | exact VC.amt _ _ | exact hr'
  | range hs ha hb ho =>
    have ha' := readsSup_cv E hG ha (fun dd n j _ h _ => by rcases h with h | h <;> cases h)
    have hb' := readsSup_cv E hG hb (fun dd n j _ h _ => by rcases h with h | h <;> cases h)
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ha'.1 r hr
      · exact hb'.1 r hr
    · refine strict_oc (fun x hx => ?_) ho (fun vs hv o' ho' => rangeOut_oc hv ho')
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha'.2
      · exact hb'.2
  | list hs h ho =>
    have h' := readsItems_cv E hG h
    refine ⟨h'.1, strict_oc h'.2 ho (fun vs hv o' ho' => ?_)⟩
    simp only [Option.some.injEq] at ho'
    subst ho'
    exact VC.list fun t ht => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ht
      exact TC.ready (hv v hv')
  | rowsInst hS =>
    refine ⟨by simp, VC.list fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hj
    subst hS
    exact TC.ready (VC.inst (IC.mk (hrow _ _ j hj (Or.inl rfl) rfl) (by simp)))
  | rowsRow =>
    refine ⟨by simp, VC.list fun t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hj
    exact TC.ready (VC.inst (IC.mk (hrow _ _ j hj (Or.inr rfl) rfl) (by simp)))

theorem readsItems_cv (E : Env c A L es Mi)
    (hG : ∀ π o, Mi π = some o → CV c A L es π → OCE c A L es o) {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c Mi Φ i l Tm e items rs os) :
    (∀ r ∈ rs, CV c A L es r) ∧ ∀ o ∈ os, OCE c A L es o := by
  cases h with
  | nil => exact ⟨by simp, by simp⟩
  | cons h hr =>
    have h1 := readsSup_cv E hG h (fun dd n j _ h _ => by rcases h with h | h <;> cases h)
    have h2 := readsItems_cv E hG hr
    refine ⟨fun r hr' => ?_, fun o ho => ?_⟩
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact h1.1 r hr'
      · exact h2.1 r hr'
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact h1.2
      · exact h2.2 o ho

end

end BoundProof

end Lemma.Ir
