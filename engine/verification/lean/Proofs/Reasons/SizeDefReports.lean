module
public import Proofs.Reasons.SizeDefRs

/-! The reports of one definition for the size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

theorem roots_counted (P : Program) (A : Annotations) (hrep : P.Representable) (dl : Nat)
    (D : Definition) (hD : D ∈ P.definitions) :
    ∀ x ∈ rootCands A dl D, ∀ u : Expr, u.Sub x.2.1 → u.parts.length < nameLimit := by
  intro x hx u hu
  obtain ⟨-, -, -, -, -, -, hex, -⟩ := hrep.2.2.1
  simp only [rootCands, List.mem_append, List.mem_map, List.mem_flatMap] at hx
  rcases hx with ⟨m, hm, rfl⟩ | ⟨t, ht, ⟨r, hr, rfl⟩⟩
  · exact (hex u ⟨D, hD, Or.inl ⟨m, hm, hu⟩⟩).1
  · exact (hex u ⟨D, hD, Or.inr ⟨t, ht, r, hr, Or.inl hu⟩⟩).1


theorem definition_reports_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hin : PlanInputs rp ra P A)
    (d : Usize) (dl : Nat) (D : Definition) (hd : NatRep d dl)
    (hD : P.definitions[dl]? = some D) (paths : Bool) (Qt : Reason → Prop)
    (out : alloc.vec.Vec plan.reports.Report) (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QDef P A (paths = true) dl c → Qt c) :
    plan.size_reasons.definition_reports rp ra d paths out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new (QDef P A (paths = true) dl) ⦄ := by
  have hin' := hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have hQdef := qdef_iff P A (paths = true) dl D hD
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hD
  have hT : D.tables.length < nameLimit := by
    obtain ⟨-, -, -, hall, -⟩ := hrep.2.2.1
    exact (hall D hDmem).2.2.1
  have hmlen : rd.members.val.length = D.members.length := hdr.1.length_eq
  unfold plan.size_reasons.definition_reports
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  -- the members
  have hL := LARGEST_val
  have hsub1 : ∀ c, QMem D dl c → Qt c := fun c h => hQt c ((hQdef c).mpr (Or.inl h))
  have h1 : (if alloc.vec.Vec.len rd.members > plan.bound.LARGEST then
        plan.size_reasons.size_report out (plan.reports.Reason.TooManyMembers d) else ok out) ⦃
      out1 => ∃ new1, out1.val = out.val ++ new1 ∧
        ReasonsAre plan.reports.Rejection.Size new1 (QMem D dl) ⦄ := by
    have hlv : (alloc.vec.Vec.len rd.members).val = D.members.length := by
      rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hmlen
    by_cases hgt : alloc.vec.Vec.len rd.members > plan.bound.LARGEST
    · simp only [hgt, ↓reduceIte]
      have hgt' : largest < D.members.length := by
        have : (alloc.vec.Vec.len rd.members).val > plan.bound.LARGEST.val := hgt
        omega
      have hroom := hcap.lt (hsub1 _ ⟨rfl, hgt'⟩)
      step with size_report_spec out _ hroom as ⟨out1, hout1⟩
      refine ⟨_, hout1, ?_⟩
      have := ReasonsAre.single plan.reports.Rejection.Size
        ({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
           reason := plan.reports.Reason.TooManyMembers d, secondary := false } :
          plan.reports.Report) (.tooManyMembers dl) rfl rfl rfl hd
      exact this.congr (fun c => ⟨fun h => ⟨h, hgt'⟩, fun h => h.1⟩)
    · simp only [hgt, ↓reduceIte, spec_ok]
      have hle : ¬ largest < D.members.length := by
        have : ¬ (alloc.vec.Vec.len rd.members).val > plan.bound.LARGEST.val := fun h => hgt h
        omega
      exact ⟨[], by simp, (ReasonsAre.nil _).congr (fun c => ⟨False.elim, fun h => hle h.2⟩)⟩
  step with h1 as ⟨out1, new1, hout1, hnew1⟩
  -- the units of the tables
  have hcap1 := hcap.after hnew1 hsub1
  have hql1 : out1.val.length = out.val.length + new1.length := by rw [hout1]; simp
  have hsub2 : ∀ c, QRows D dl D.tables.length c → Qt c := fun c h =>
    hQt c ((hQdef c).mpr (Or.inr (Or.inl h)))
  have hdisj1 : ∀ c, QMem D dl c → QRows D dl D.tables.length c → False := by
    rintro c ⟨h, -⟩ ⟨i, t, -, -, -, h'⟩
    rw [h] at h'; simp at h'
  step with def_rows_spec rp d dl hd D rd hrd hdr hT (fun c => Qt c ∧ ¬ QMem D dl c) out1
    (by rw [hql1]; exact hcap1) (fun c h => ⟨hsub2 c h, fun hm => hdisj1 c hm h⟩)
    as ⟨out2, new2, hout2, hnew2⟩
  have hcap2 := hcap1.after hnew2 (fun c h => ⟨hsub2 c h, fun hm => hdisj1 c hm h⟩)
  have hql2 : out2.val.length = out.val.length + new1.length + new2.length := by
    rw [hout2, List.length_append, hql1]
  have happ1 := hnew1.append hnew2 hdisj1
  -- the roots
  by_cases hpaths : paths = true
  · subst hpaths
    simp only [↓reduceIte]
    step with root_candidates_spec rp ra P A hin' d dl D hd hD as ⟨candidates, hcands⟩
    have hcnt := roots_counted P A hrep dl D hDmem
    have hsub3 : ∀ c, QRoots A dl D (rootCands A dl D).length c → Qt c := fun c h =>
      hQt c ((hQdef c).mpr (Or.inr (Or.inr ⟨rfl, h⟩)))
    have hdisj2 : ∀ c, (QMem D dl c ∨ QRows D dl D.tables.length c) →
        QRoots A dl D (rootCands A dl D).length c → False := by
      rintro c (⟨h, -⟩ | ⟨i, t, -, -, -, h⟩) ⟨j, -, hq | hq⟩ <;>
        obtain ⟨cj, ns, -, h', -⟩ := hq <;> rw [h] at h' <;> simp [PathReason] at h'
    step with def_roots_spec rp ra hwa d dl hd A D candidates hcands hcnt
      (fun c => (Qt c ∧ ¬ QMem D dl c) ∧ ¬ QRows D dl D.tables.length c) out2
      (by rw [hql2]; exact hcap2) (fun c h => ⟨⟨hsub3 c h, fun hm => hdisj2 c (Or.inl hm) h⟩,
        fun hm => hdisj2 c (Or.inr hm) h⟩)
      as ⟨out3, new3, hout3, hnew3⟩
    refine ⟨new1 ++ new2 ++ new3, by rw [hout3, hout2, hout1]; simp, ?_⟩
    have happ2 := happ1.append hnew3 (fun c h h' => hdisj2 c h h')
    refine happ2.congr (fun c => ?_)
    have hc := hQdef c
    simp only [true_and] at hc
    rw [hc]
    tauto
  · have hpf : paths = false := by simpa using hpaths
    subst hpf
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨new1 ++ new2, by rw [hout2, hout1]; simp, ?_⟩
    refine happ1.congr (fun c => ?_)
    have hc := hQdef c
    simp only [Bool.false_eq_true, false_and, or_false] at hc
    rw [hc]

end Lemma.Link.RS
