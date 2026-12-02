module
public import Proofs.Encode.IntakePaths3
public import Proofs.Encode.IntakeSealed

/-! `key_of_member` against `Evidence.KeyOf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem pathRep_prefixes {cells : List eval.heap.Cell} {key : Nat} {k : Key}
    (h : PathRep cells key k) : ∀ i ≤ k.length, ∃ q, PathRep cells q (k.take i) := by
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
    (heap : eval.heap.Heap) (hw : WfHeap nodes heap.cells.val) (key : Usize) (k : Key)
    {P : Program} {A : Annotations} (hca : CtxAgree ctx P A)
    (hp : PathRep heap.cells.val key.val k) :
    eval.intake.key_of_member ctx heap key ⦃ r => r.2 = heap ∧
      (r.1 = true ↔ (Evidence.ofPlan P A).KeyOf P k) ⦄ := by
  unfold eval.intake.key_of_member
  refine spec_bind (path_segments_spec heap hw key k hp) ?_
  intro segs ⟨hs, _⟩
  step as ⟨b, hb⟩
  by_cases hbe : b = true
  · simp only [hbe, ↓reduceIte, spec_ok]
    refine ⟨trivial, fun h => by simp at h, fun hk => ?_⟩
    obtain ⟨p, l, hkk⟩ := keyOf_last hk
    have hl0 : segs.val.length = 0 := by
      have h2 : segs.length = 0 := hb ▸ hbe
      simpa [alloc.vec.Vec.length] using h2
    have := hs.length_eq
    rw [hkk] at this; simp at this; omega
  · have hbf : b = false := by simpa using hbe
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hl1 : 1 ≤ segs.val.length := by
      have h2 : ¬ segs.length = 0 := hb ▸ hbe
      simp only [alloc.vec.Vec.length] at h2; omega
    have hlen1 : 1 ≤ (alloc.vec.Vec.len segs).val := by simp [alloc.vec.Vec.len]; omega
    step as ⟨last, hlast⟩
    have hlk : segs.val.length = k.length := hs.length_eq
    have hseglen : segs.len.val = segs.val.length := by simp [alloc.vec.Vec.len]
    have hlast' : last.val = k.length - 1 := by omega
    have hik : last.val < k.length := by omega
    have hcl : last.val < segs.val.length := by omega
    step as ⟨sg, hsg⟩
    have hseg := forall₂_getElem?' hs last.val
    have hsl : segs.val[last.val]? = some sg := by rw [List.getElem?_eq_getElem hcl, hsg]
    have hkl : k[last.val]? = some (k[last.val]'hik) := List.getElem?_eq_getElem hik
    rw [hsl, hkl] at hseg
    have hkdec : k = k.take last.val ++ [k[last.val]'hik] := by
      conv_lhs => rw [← List.take_append_drop last.val k]
      rw [List.drop_eq_getElem_cons hik]
      have : k.drop (last.val + 1) = [] := List.drop_of_length_le (by omega)
      rw [this]
    have hnotlabel : ∀ g, k[last.val]'hik = g → (∀ l, g ≠ Segment.label l) →
        ¬ (Evidence.ofPlan P A).KeyOf P k := by
      intro g hg hn hk
      obtain ⟨p, l, hkk⟩ := keyOf_last hk
      have h1 := List.append_inj' (hkdec.symm.trans hkk) (by simp)
      simp only [List.cons.injEq, and_true] at h1
      exact hn l (hg ▸ h1.2)
    cases sg with
    | Label l =>
      have hlab : k[last.val]'hik = Segment.label l.val := by
        revert hseg
        generalize k[last.val]'hik = g
        cases g <;> simp [SegRep, NatRep]
        intro h _; exact h.symm
      have hkd : k = k.take last.val ++ [Segment.label l.val] := by
        rw [← hlab]; exact hkdec
      have hkeyOf := keyOf_snoc (Evidence.ofPlan P A) P (k.take last.val) l.val
      rw [← hkd] at hkeyOf
      have hsites := Evidence.ofPlan_sitesRight P A
      simp only []
      refine spec_bind (path_of_prefix_known heap hw (alloc.vec.Vec.deref segs) k
        (by simpa [alloc.vec.Vec.deref] using hs) last
        (by simp [alloc.vec.Vec.deref]; omega)
        (fun i hi => pathRep_prefixes hp i (by omega))) ?_
      rintro ⟨before, heap1⟩ ⟨rfl, hbef⟩
      simp only [] at hbef ⊢
      refine spec_bind (site_agree ctx _ hw before (k.take last.val) hca hbef) ?_
      intro o ⟨hn0, hs0⟩
      cases o with
      | none =>
        simp only [spec_ok]
        refine ⟨trivial, fun h => by simp at h, fun hk => ?_⟩
        obtain ⟨d, D, m, hsite, _⟩ := hkeyOf.mp hk
        exact (hn0 rfl d ((hsites _ d).mp hsite)).elim
      | some d =>
        simp only []
        refine spec_bind (given_member hca.prog d l) ?_
        intro o1 ho1
        have hsd : (Evidence.ofPlan P A).site (k.take last.val) = some d.val :=
          (hsites _ d.val).mpr (hs0 d rfl)
        have hK : (Evidence.ofPlan P A).KeyOf P k ↔ ∃ D m, P.definitions[d.val]? = some D ∧
            D.member l.val = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ (Evidence.ofPlan P A).Sealed (k.take last.val) l.val := by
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
            ¬ (Evidence.ofPlan P A).Sealed (k.take last.val) l.val) →
            (False ↔ (Evidence.ofPlan P A).KeyOf P k) := fun hn =>
          ⟨fun h => h.elim, fun hk => absurd (hK.mp hk) hn⟩
        have hfalse : ¬ (∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
            m.expr.IsGiven ∧ m.ty.Suppliable ∧
            ¬ (Evidence.ofPlan P A).Sealed (k.take last.val) l.val) →
            (false = true ↔ (Evidence.ofPlan P A).KeyOf P k) := fun hn =>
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
                refine spec_bind (sealed_agree ctx _ hw before l (k.take last.val) hca hbef) ?_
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
    | Application n =>
      simp only [spec_ok]
      refine ⟨trivial, fun h => by simp at h, fun hk => absurd hk (hnotlabel _ rfl ?_)⟩
      intro l h
      rw [h] at hseg
      simp [SegRep] at hseg
    | Position j =>
      simp only [spec_ok]
      refine ⟨trivial, fun h => by simp at h, fun hk => absurd hk (hnotlabel _ rfl ?_)⟩
      intro l h
      rw [h] at hseg
      simp [SegRep] at hseg

end Lemma.Link.Encode
