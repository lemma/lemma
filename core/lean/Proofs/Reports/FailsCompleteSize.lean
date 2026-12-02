module

public import Proofs.Reports.FailsCompleteOcc

/-! `FailsComplete`: a program is too large exactly when some clause of `TooLarge` holds at its
definition, root and path. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Definition.rootAt_mem {A : Annotations} {d : Nat} {D : Definition} {r : Root} {e : Expr}
    {a : Ann} (h : D.RootAt A d r e a) : (e, a) ∈ D.roots A d := by
  rw [Definition.mem_roots]
  cases r with
  | member l =>
    obtain ⟨m, hm, rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨m, hm, rfl⟩
  | size m u =>
    obtain ⟨t, ht, rfl, r', hr, rfl, rfl, rfl⟩ := h
    exact Or.inr ⟨t, ht, r', hr, rfl⟩

theorem Definition.exists_rootAt {A : Annotations} {d : Nat} {D : Definition} {e : Expr} {a : Ann}
    (h : (e, a) ∈ D.roots A d) : ∃ r, D.RootAt A d r e a := by
  rw [Definition.mem_roots] at h
  rcases h with ⟨m, hm, h⟩ | ⟨t, ht, r', hr, h⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.member m.label, m, hm, rfl, rfl, rfl⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.size t.measure r'.name, t, ht, rfl, r', hr, rfl, rfl, rfl⟩

theorem Ann.within_failsAt {a : Ann} (h : ¬ Ann.Within longest a) :
    ∃ ns, Walk.FailsAt Ann.Step (fun _ x => Ann.Within longest x) () a ns :=
  Walk.failsAt_exists Ann.Step (fun _ x => Ann.Within longest x) (fun a => SizeOf.sizeOf a)
    (fun _ _ _ _ _ hs => Ann.sizeOf_lt_of_getElem? hs) () a h

theorem tooLarge_iff (P : Program) (A : Annotations) :
    TooLarge P A ↔ ∃ c, P.TooLargeFails A c := by
  constructor
  · rintro (h | h | h | h | ⟨d, D, hD, h⟩ | h)
    · exact ⟨.tooManyDefinitions, h⟩
    · exact ⟨.tooManyMeasures, h⟩
    · exact ⟨.tooManyOccurrences, h⟩
    · exact ⟨.tooManyBodyOccurrences, h⟩
    · rcases h with h | ⟨t, ht, h⟩ | ⟨o, ho, h⟩ | ⟨r, hr, h⟩
      · exact ⟨.tooManyMembers d, D, hD, h⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
        exact ⟨.tooManyRows d i, D, t, hD, hi, h⟩
      · obtain ⟨r, hr, hor⟩ := List.mem_flatMap.mp ho
        obtain ⟨ns, b, x, xa, hw, hx, -, -⟩ := Expr.occ_walk hor
        obtain ⟨rt, hrt⟩ := Definition.exists_rootAt (e := r.1) (a := r.2) hr
        exact ⟨.tooManyOperands d rt ns, D, r.1, r.2, hD, hrt, b, x, xa, hw, hx ▸ h⟩
      · obtain ⟨ns, hns⟩ := Ann.within_failsAt h
        obtain ⟨rt, hrt⟩ := Definition.exists_rootAt (e := r.1) (a := r.2) (by simpa using hr)
        exact ⟨.lengthTooLong d rt ns, D, r.1, r.2, hD, hrt, hns⟩
    · exact ⟨.tooManyIndexPairs, h⟩
  · rintro ⟨c, hc⟩
    cases c with
    | tooManyDefinitions => exact Or.inl hc
    | tooManyMeasures => exact Or.inr (Or.inl hc)
    | tooManyOccurrences => exact Or.inr (Or.inr (Or.inl hc))
    | tooManyBodyOccurrences => exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    | tooManyMembers d =>
      obtain ⟨D, hD, h⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, D, hD, Or.inl h⟩))))
    | tooManyRows d i =>
      obtain ⟨D, t, hD, hi, h⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨d, D, hD, Or.inr (Or.inl ⟨t, List.mem_of_getElem? hi, h⟩)⟩))))
    | tooManyOperands d rt ns =>
      obtain ⟨D, e, a, hD, hrt, b, x, xa, hw, h⟩ := hc
      obtain ⟨F, hF⟩ := Expr.walk_occ (F := 0) hw
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, D, hD, Or.inr (Or.inr (Or.inl
        ⟨(x, F, b, xa), ?_, h⟩))⟩))))
      exact List.mem_flatMap.mpr ⟨(e, a), Definition.rootAt_mem hrt, hF⟩
    | lengthTooLong d rt ns =>
      obtain ⟨D, e, a, hD, hrt, hns⟩ := hc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, D, hD, Or.inr (Or.inr (Or.inr
        ⟨(e, a), Definition.rootAt_mem hrt, hns.1⟩))⟩))))
    | tooManyIndexPairs => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))
    | _ => exact False.elim hc

end Lemma.Ir
