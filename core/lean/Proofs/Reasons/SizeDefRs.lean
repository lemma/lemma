module
public import Proofs.Reasons.SizeDef

/-! The loops of `definition_reports`: the units of the tables, and the paths of the roots. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- The reports of the tables with more than `largest` units. -/
theorem def_rows_spec (rp : ir.program.Program) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (D : Definition) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (hT : D.tables.length < nameLimit)
    (Qt : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : Cap out.val.length Qt) (hQt : ∀ c, QRows D dl D.tables.length c → Qt c) :
    plan.size_reasons.definition_reports_loop0 rp.definitions d out 0#usize ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new (QRows D dl D.tables.length) ⦄ := by
  unfold plan.size_reasons.definition_reports_loop0 plan.size_reasons.definition_reports_loop0.body
  have htlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => D.tables.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.length ∧ ∃ new, q.1.val = out.val ++ new ∧
      ReasonsAre plan.reports.Rejection.Size new (QRows D dl q.2.val))
  · rintro ⟨q, t⟩ ⟨ht, new, hq, hnew⟩
    simp only at ht hq hnew ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len rd.tables
    · simp only [hlt, ↓reduceIte]
      have ht' : t.val < D.tables.length := by
        have := (vec_len_lt rd.tables t).mp hlt; omega
      obtain ⟨tl, htl⟩ : ∃ tl, D.tables[t.val]? = some tl := ⟨D.tables[t.val], by simp [ht']⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htl
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have hrl : rt.rows.val.length = tl.rows.length := hrep.2.length_eq
      have hQ1 : ∀ c, QRows D dl (t.val + 1) c ↔
          (QRows D dl t.val c ∨ (largest < tl.rows.length ∧ c = .tooManyRows dl t.val)) := by
        intro c
        constructor
        · rintro ⟨i, t', hi, h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inl ⟨i, t', h, h1, h2, h3⟩
          · subst h
            rw [htl] at h1
            cases h1
            exact Or.inr ⟨h2, h3⟩
        · rintro (⟨i, t', hi, h1, h2, h3⟩ | ⟨h2, h3⟩)
          · exact ⟨i, t', by omega, h1, h2, h3⟩
          · exact ⟨t.val, tl, by omega, htl, h2, h3⟩
      have hL := LARGEST_val
      by_cases hgt : alloc.vec.Vec.len rt.rows > plan.bound.LARGEST
      · simp only [hgt, ↓reduceIte]
        have hgt' : largest < tl.rows.length := by
          have h1 : (alloc.vec.Vec.len rt.rows).val = tl.rows.length := by
            rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hrl
          have : (alloc.vec.Vec.len rt.rows).val > plan.bound.LARGEST.val := hgt
          omega
        have hnot : ¬ QRows D dl t.val (.tooManyRows dl t.val) := by
          rintro ⟨i, t', hi, -, -, h⟩
          simp only [Reason.tooManyRows.injEq, true_and] at h
          omega
        have hQin : QRows D dl D.tables.length (.tooManyRows dl t.val) :=
          ⟨t.val, tl, ht', htl, hgt', rfl⟩
        have hsub : ∀ c, QRows D dl t.val c → Qt c := fun c ⟨i, t', hi, h1, h2, h3⟩ =>
          hQt c ⟨i, t', by omega, h1, h2, h3⟩
        have hroom := Cap.push_lt hcap hnew hsub (hQt _ hQin) hnot
        have hql : q.val.length = out.val.length + new.length := by rw [hq]; simp
        step with size_report_spec q _ (by omega) as ⟨out1, hout1⟩
        step as ⟨t2, ht2⟩
        have hsingle := ReasonsAre.single plan.reports.Rejection.Size
          ({ spot := plan.reports.Spot.Program, rejection := plan.reports.Rejection.Size,
             reason := plan.reports.Reason.TooManyRows d t, secondary := false } :
            plan.reports.Report) (.tooManyRows dl t.val) rfl rfl rfl
          ⟨hd, ⟨rfl, by unfold nameLimit at hT ⊢; omega⟩⟩
        have happ := hnew.append hsingle (fun c hc h => hnot (h ▸ hc))
        refine ⟨by omega, ⟨new ++ _, by rw [hout1, hq, List.append_assoc], ?_⟩, by omega⟩
        rw [ht2]
        refine happ.congr (fun c => ?_)
        rw [hQ1]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨hgt', h⟩
        · rintro (h | ⟨-, h⟩)
          · exact Or.inl h
          · exact Or.inr h
      · simp only [hgt, ↓reduceIte]
        have hle : tl.rows.length ≤ largest := by
          have h1 : (alloc.vec.Vec.len rt.rows).val = tl.rows.length := by
            rw [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using hrl
          have : ¬ (alloc.vec.Vec.len rt.rows).val > plan.bound.LARGEST.val := fun h => hgt h
          omega
        step as ⟨t2, ht2⟩
        refine ⟨by omega, ⟨new, hq, ?_⟩, by omega⟩
        rw [ht2]
        refine hnew.congr (fun c => ?_)
        rw [hQ1]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, -⟩)
          · exact h
          · omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.length := by
        have : ¬ t.val < rd.tables.val.length := fun h => hlt ((vec_len_lt rd.tables t).mpr h)
        omega
      rw [this] at hnew
      exact ⟨new, hq, hnew⟩
  · exact ⟨by simp, [], by simp, (ReasonsAre.nil _).congr (fun c => ⟨False.elim, fun ⟨i, _, hi, _⟩ => by simp at hi⟩)⟩


theorem qCand_disjoint (ao ao' : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (j j' : Nat)
    (hne : j' < j ∨ (j' = j ∧ ao ≠ ao')) (c : Reason)
    (h : QCand ao dl cands j c) (h' : QCand ao' dl cands j' c) : False := by
  obtain ⟨cj, ns, hcj, hc, cj1, hcj1, hph, hfirst⟩ := h
  obtain ⟨cj', ns', hcj', hc', cj1', hcj1', hph', hfirst'⟩ := h'
  rw [hc] at hc'
  rcases hne with hlt | ⟨rfl, hao⟩
  · have hao : ao = ao' := by
      cases ao <;> cases ao' <;> simp [PathReason] at hc' ⊢
    subst hao
    obtain ⟨-, hk, hns⟩ := PathReason_inj2 _ _ _ _ _ _ _ hc'
    subst hns
    rw [hcj] at hcj1; cases hcj1
    rw [hcj'] at hcj1'; cases hcj1'
    exact hfirst j' cj' hlt hcj' hk.symm hph'
  · cases ao <;> cases ao' <;> simp_all [PathReason]


theorem def_roots_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (d : Usize) (dl : Nat) (hd : NatRep d dl) (A : Annotations)
    (D : Definition) (candidates : alloc.vec.Vec plan.size_reasons.Candidate)
    (hc : List.Forall₂ (CandRep rp ra) candidates.val (rootCands A dl D))
    (hcnt : ∀ x ∈ rootCands A dl D, ∀ u : Expr, u.Sub x.2.1 → u.parts.length < nameLimit)
    (Qt : Reason → Prop) (out : alloc.vec.Vec plan.reports.Report)
    (hcap : Cap out.val.length Qt)
    (hQt : ∀ c, QRoots A dl D (rootCands A dl D).length c → Qt c) :
    plan.size_reasons.definition_reports_loop1 rp.exprs rp.definitions rp.measures rp.root ra d
      out candidates 0#usize ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ReasonsAre plan.reports.Rejection.Size new
          (QRoots A dl D (rootCands A dl D).length) ⦄ := by
  unfold plan.size_reasons.definition_reports_loop1 plan.size_reasons.definition_reports_loop1.body
  have hlen : candidates.val.length = (rootCands A dl D).length := hc.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
      (rootCands A dl D).length - q.2.val)
    (inv := fun q => q.2.val ≤ (rootCands A dl D).length ∧ ∃ new, q.1.val = out.val ++ new ∧
      ReasonsAre plan.reports.Rejection.Size new (QRoots A dl D q.2.val))
  · rintro ⟨q, j⟩ ⟨hj, new, hq, hnew⟩
    simp only at hj hq hnew ⊢
    by_cases hlt : j < alloc.vec.Vec.len candidates
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val < (rootCands A dl D).length := by
        have : j.val < (alloc.vec.Vec.len candidates).val := hlt
        rw [alloc.vec.Vec.len_val] at this
        simpa [alloc.vec.Vec.length, hlen] using this
      obtain ⟨cj, hcj⟩ : ∃ cj, (rootCands A dl D)[j.val]? = some cj :=
        ⟨(rootCands A dl D)[j.val], by simp [hj']⟩
      have hsub : ∀ c, QRoots A dl D j.val c → Qt c := fun c ⟨j', hj'', h⟩ =>
        hQt c ⟨j', by omega, h⟩
      have hsubj : ∀ c, QCand false dl (rootCands A dl D) j.val c → Qt c :=
        fun c h => hQt c ⟨j.val, hj', Or.inl h⟩
      have hsubj' : ∀ c, QCand true dl (rootCands A dl D) j.val c → Qt c :=
        fun c h => hQt c ⟨j.val, hj', Or.inr h⟩
      -- the first call, of the operands
      have hcap1 := hcap.after hnew hsub
      have hql : q.val.length = out.val.length + new.length := by rw [hq]; simp
      have hc' : List.Forall₂ (CandRep rp ra) (alloc.vec.Vec.deref candidates).val
          (rootCands A dl D) := by
        simpa [alloc.vec.Vec.deref] using hc
      step with candidate_reports_spec rp ra hw false d dl hd (rootCands A dl D)
        (alloc.vec.Vec.deref candidates) hc' hcnt j cj hcj (fun c => Qt c ∧ ¬ QRoots A dl D j.val c)
        q (by rw [hql]; exact hcap1) (fun c h => ⟨hsubj c h, fun hr => by
          obtain ⟨j', hj'', hh | hh⟩ := hr
          · exact qCand_disjoint false false dl _ j.val j' (Or.inl hj'') c h hh
          · exact qCand_disjoint false true dl _ j.val j' (Or.inl hj'') c h hh⟩)
        as ⟨out1, new1, hout1, hnew1⟩
      have hsubj1 : ∀ c, QCand false dl (rootCands A dl D) j.val c →
          (Qt c ∧ ¬ QRoots A dl D j.val c) := fun c h => ⟨hsubj c h, fun hr => by
        obtain ⟨j', hj'', hh | hh⟩ := hr
        · exact qCand_disjoint false false dl _ j.val j' (Or.inl hj'') c h hh
        · exact qCand_disjoint false true dl _ j.val j' (Or.inl hj'') c h hh⟩
      have hcap2 := hcap1.after hnew1 hsubj1
      have hql1 : out1.val.length = out.val.length + new.length + new1.length := by
        rw [hout1, List.length_append, hql]
      have hc'' : List.Forall₂ (CandRep rp ra) (alloc.vec.Vec.deref candidates).val
          (rootCands A dl D) := hc'
      step with candidate_reports_spec rp ra hw true d dl hd (rootCands A dl D)
        (alloc.vec.Vec.deref candidates) hc'' hcnt j cj hcj
        (fun c => (Qt c ∧ ¬ QRoots A dl D j.val c) ∧ ¬ QCand false dl (rootCands A dl D) j.val c)
        out1 (by rw [hql1]; exact hcap2) (fun c h => ⟨⟨hsubj' c h, fun hr => by
          obtain ⟨j', hj'', hh | hh⟩ := hr
          · exact qCand_disjoint true false dl _ j.val j' (Or.inl hj'') c h hh
          · exact qCand_disjoint true true dl _ j.val j' (Or.inl hj'') c h hh⟩,
          fun hh => qCand_disjoint true false dl _ j.val j.val (Or.inr ⟨rfl, by simp⟩) c h hh⟩)
        as ⟨out2, new2, hout2, hnew2⟩
      step as ⟨j1, hj1⟩
      have happ1 := hnew.append hnew1 (fun c ⟨j', hj'', hh⟩ h => by
        rcases hh with hh | hh
        · exact qCand_disjoint false false dl _ j.val j' (Or.inl hj'') c h hh
        · exact qCand_disjoint false true dl _ j.val j' (Or.inl hj'') c h hh)
      have happ2 := happ1.append hnew2 (fun c hh h => by
        rcases hh with ⟨j', hj'', hh | hh⟩ | hh
        · exact qCand_disjoint true false dl _ j.val j' (Or.inl hj'') c h hh
        · exact qCand_disjoint true true dl _ j.val j' (Or.inl hj'') c h hh
        · exact qCand_disjoint true false dl _ j.val j.val (Or.inr ⟨rfl, by simp⟩) c h hh)
      refine ⟨by omega, ⟨new ++ new1 ++ new2, by rw [hout2, hout1, hq]; simp, ?_⟩, by omega⟩
      rw [hj1]
      refine happ2.congr (fun c => ?_)
      constructor
      · rintro ((h | h) | h)
        · obtain ⟨j', hj'', hh⟩ := h
          exact ⟨j', by omega, hh⟩
        · exact ⟨j.val, by omega, Or.inl h⟩
        · exact ⟨j.val, by omega, Or.inr h⟩
      · rintro ⟨j', hj'', hh⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj'' with h | h
        · exact Or.inl (Or.inl ⟨j', h, hh⟩)
        · subst h
          rcases hh with hh | hh
          · exact Or.inl (Or.inr hh)
          · exact Or.inr hh
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjl : j.val = (rootCands A dl D).length := by
        have : ¬ j.val < (alloc.vec.Vec.len candidates).val := fun h => hlt h
        rw [alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length, hlen] at this
        omega
      rw [hjl] at hnew
      exact ⟨new, hq, hnew⟩
  · exact ⟨by simp, [], by simp, (ReasonsAre.nil _).congr (fun c => ⟨False.elim, fun ⟨i, hi, _⟩ => by simp at hi⟩)⟩

end Lemma.Link.RS
