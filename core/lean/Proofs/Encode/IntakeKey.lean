module
public import Proofs.Encode.IntakePaths3
public import Proofs.Encode.IntakeSealed

/-! `key_of_member` against `Evidence.KeyOf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem pathRep_prefixes {heap : eval.heap.Heap} {key : Nat} {k : Key}
    (h : PathRep heap key k) : ∀ i ≤ k.length, ∃ q, PathRep heap q (k.take i) := by
  induction h with
  | @nil i hn => intro j hj; exact ⟨i, by simpa using PathRep.nil hn⟩
  | @push i p s kp g hn hp hs ih =>
    intro j hj
    by_cases hjk : j ≤ kp.length
    · rw [List.take_append_of_le_length hjk]; exact ih j hjk
    · have : j = kp.length + 1 := by simp at hj; omega
      subst this
      exact ⟨i, by rw [List.take_of_length_le (by simp)]; exact PathRep.push hn hp hs⟩

theorem keyOf_snoc (ev : Evidence) (P : Program) (p : Key) (l : Nat) :
    ev.KeyOf P (p ++ [.label l]) ↔ ∃ d D m, ev.site p = some d ∧ P.definitions[d]? = some D ∧
      D.member l = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ∧ ¬ ev.Sealed p l := by
  constructor
  · rintro ⟨p', l', d, D, m, h, hs, hD, hm, hg, ht, hn⟩
    have := List.append_inj' h (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨d, D, m, hs, hD, hm, hg, ht, hn⟩
  · rintro ⟨d, D, m, hs, hD, hm, hg, ht, hn⟩
    exact ⟨p, l, d, D, m, rfl, hs, hD, hm, hg, ht, hn⟩

theorem keyOf_last {ev : Evidence} {P : Program} {k : Key} (h : ev.KeyOf P k) :
    ∃ p l, k = p ++ [.label l] := by
  obtain ⟨p, l, _, _, _, hk, _⟩ := h
  exact ⟨p, l, hk⟩

/-- `key_of_member`: the key is of a member, and the heap is not changed. -/
theorem key_of_member_agree {nodes : List ir.program.Node} (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap) (key : Usize) (k : Key)
    {P : Program} {A : Annotations} (hca : CtxAgree ctx P A)
    (hp : PathRep heap key.val k) :
    eval.intake.key_of_member ctx heap key ⦃ r => r.2 = heap ∧
      (r.1 = true ↔ (Evidence.ofPlan P A).KeyOf P k) ⦄ := by
  unfold eval.intake.key_of_member
  cases hp with
  | nil he =>
    rw [given_index_cell heap key _ he, bind_ok]
    simp only [spec_ok]
    refine ⟨trivial, fun h => by simp at h, fun hk => ?_⟩
    obtain ⟨p, l, hk⟩ := keyOf_last hk
    simp at hk
  | @push _ before s baseKey g he hbef hseg =>
    rw [given_index_cell heap key _ he, bind_ok]
    cases s with
    | Label l =>
      have hg : g = .label l.val := by
        cases g <;> simp [SegRep, NatRep] at hseg ⊢
        exact hseg.1.symm
      subst hg
      have hkeyOf := keyOf_snoc (Evidence.ofPlan P A) P baseKey l.val
      have hsites := Evidence.ofPlan_sitesRight P A
      refine spec_bind (site_agree ctx _ hw before baseKey hca hbef) ?_
      intro o ⟨hn0, hs0⟩
      cases o with
      | none =>
        simp only [spec_ok]
        refine ⟨trivial, fun h => by simp at h, fun hk => ?_⟩
        obtain ⟨d, D, m, hsite, _⟩ := hkeyOf.mp hk
        exact (hn0 rfl d ((hsites _ d).mp hsite)).elim
      | some d =>
        simp only []
        refine spec_bind (given_member hca.prog hca.tables d l) ?_
        intro o1 ho1
        have hsd : (Evidence.ofPlan P A).site baseKey = some d.val :=
          (hsites _ d.val).mpr (hs0 d rfl)
        have hK : (Evidence.ofPlan P A).KeyOf P (baseKey ++ [.label l.val]) ↔ ∃ D m, P.definitions[d.val]? = some D ∧
            D.member l.val = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ (Evidence.ofPlan P A).Sealed baseKey l.val := by
          rw [hkeyOf]
          constructor
          · rintro ⟨d', D, m, hs', hD, hm, hg, ht, hn⟩
            rw [hsd] at hs'
            obtain rfl := Option.some.inj hs'
            exact ⟨D, m, hD, hm, hg, ht, hn⟩
          · rintro ⟨D, m, hD, hm, hg, ht, hn⟩
            exact ⟨d.val, D, m, hsd, hD, hm, hg, ht, hn⟩
        have hfalse' : ¬ (∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
            m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ (Evidence.ofPlan P A).Sealed baseKey l.val) →
            (False ↔ (Evidence.ofPlan P A).KeyOf P (baseKey ++ [.label l.val])) := fun hn =>
          ⟨fun h => h.elim, fun hk => absurd (hK.mp hk) hn⟩
        have hfalse : ¬ (∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
            m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ (Evidence.ofPlan P A).Sealed baseKey l.val) →
            (false = true ↔ (Evidence.ofPlan P A).KeyOf P (baseKey ++ [.label l.val])) := fun hn =>
          ⟨fun h => by simp at h, fun hk => absurd (hK.mp hk) hn⟩
        cases hDl : P.definitions[d.val]? with
        | none =>
          rw [hDl] at ho1
          simp only at ho1
          subst ho1
          simp only [spec_ok]
          exact ⟨trivial, hfalse (by rintro ⟨D, m, hD, _⟩; rw [hDl] at hD; cases hD)⟩
        | some D =>
          rw [hDl] at ho1
          simp only at ho1
          cases hmm : D.member l.val with
          | none =>
            rw [hmm] at ho1
            simp only at ho1
            subst ho1
            simp only [spec_ok]
            exact ⟨trivial, hfalse (by
              rintro ⟨D', m, hD, hm, _⟩; rw [hDl] at hD; cases hD; rw [hmm] at hm; cases hm)⟩
          | some md =>
            rw [hmm] at ho1
            simp only at ho1
            obtain ⟨m, rfl, hmr⟩ := ho1
            refine spec_bind (is_given_agree _ m md hmr) ?_
            intro b1 hb1
            by_cases hb1t : b1 = true
            · simp only [hb1t, ↓reduceIte]
              refine spec_bind (suppliable_agree m.ty md.ty hmr.2.1) ?_
              intro b2 hb2
              by_cases hb2t : b2 = true
              · simp only [hb2t, ↓reduceIte]
                refine spec_bind (sealed_agree ctx _ hw before l baseKey hca hbef) ?_
                intro b3 hb3
                simp only [spec_ok]
                refine ⟨trivial, ?_⟩
                rw [hK]
                constructor
                · intro h
                  have hb3f : b3 = false := by simpa using h
                  refine ⟨D, md, hDl, hmm, hb1.mp hb1t, hb2.mp hb2t, ?_⟩
                  intro hs3; have := hb3.mpr hs3; simp [hb3f] at this
                · rintro ⟨D', md', hD, hm, _, _, hn⟩
                  rw [hDl] at hD; cases hD
                  simpa using fun h => hn (hb3.mp h)
              · simp only [hb2t, Bool.false_eq_true, ↓reduceIte, spec_ok]
                exact ⟨trivial, hfalse' (by
                  rintro ⟨D', m', hD, hm, _, hsup, _⟩
                  rw [hDl] at hD; cases hD; rw [hmm] at hm; cases hm
                  exact hb2t (hb2.mpr hsup))⟩
            · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok]
              exact ⟨trivial, hfalse' (by
                rintro ⟨D', m', hD, hm, hg, _⟩
                rw [hDl] at hD; cases hD; rw [hmm] at hm; cases hm
                exact hb1t (hb1.mpr hg))⟩
    | Application n | Position n =>
      simp only [spec_ok]
      refine ⟨trivial, fun h => by simp at h, fun hk => ?_⟩
      obtain ⟨p, l, h⟩ := keyOf_last hk
      have hg : g = .label l := by simpa using (List.append_inj' h (by simp)).2
      subst hg
      cases hseg

end Lemma.Link.Encode
