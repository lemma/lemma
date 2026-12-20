module
public import Proofs.Reasons.RankingAdd
public import Proofs.Reasons.RankingPaths

/-! `same_path`, `has_path`, `add_one`, `add_found` and `push_found` of
`engine/src/core/plan/ranking_reasons.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open Classical

/-- `same_path` is the equality of the paths. -/
theorem rr_same_path (a b : Slice Usize) :
    plan.ranking_reasons.same_path a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold plan.ranking_reasons.same_path
  unfold plan.ranking_reasons.same_path_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧
      (q.1 = true ↔ (a.val.length = b.val.length ∧ ∀ j, j < q.2.val → a.val[j]? = b.val[j]?)))
  · rintro ⟨same, i⟩ ⟨hi, hs⟩
    simp only at hi hs ⊢
    unfold plan.ranking_reasons.same_path_loop.body
    by_cases hsame : same = true
    · simp only [hsame, ↓reduceIte]
      by_cases hlt : i.val < a.val.length
      · have hlt' : i < Slice.len a := (slice_len_lt a i).mpr hlt
        simp only [hlt', ↓reduceIte]
        have hl := (hs.mp hsame).1
        obtain ⟨x, hx⟩ : ∃ x, a.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨y, hy⟩ : ∃ y, b.val[i.val]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [slice_at i hx, slice_at i hy]
        simp only [bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1]
        constructor
        · intro h
          refine ⟨hl, fun j hj => ?_⟩
          by_cases hji : j = i.val
          · subst hji
            rw [hx, hy]
            have : x = y := by simpa using h
            rw [this]
          · exact (hs.mp hsame).2 j (by omega)
        · rintro ⟨-, h⟩
          have := h i.val (by omega)
          rw [hx, hy] at this
          simpa using Option.some.inj this
      · have hlt' : ¬ i < Slice.len a := fun h => hlt ((slice_len_lt a i).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have := hs.mp hsame
        have hle : i.val = a.val.length := by omega
        refine ⟨fun _ => List.ext_getElem?_iff.mpr (fun j => ?_), fun _ => trivial⟩
        by_cases hj : j < a.val.length
        · exact this.2 j (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · have hf : same = false := by simpa using hsame
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
      exact absurd (hs.mpr ⟨by rw [h], fun j _ => by rw [h]⟩) (by simp)
  · refine ⟨by simp, ?_⟩
    constructor
    · intro h
      have := congrArg UScalar.val (of_decide_eq_true h)
      exact ⟨this, fun j hj => absurd hj (by simp)⟩
    · rintro ⟨h, -⟩
      exact decide_eq_true (UScalar.eq_of_val_eq h)

theorem rr_copy_path_eq (s : Slice Usize) (v : alloc.vec.Vec Usize) (hs : s = alloc.vec.Vec.deref v) :
    plan.ranking_reasons.copy_path s = ok v := by
  obtain ⟨v1, hv0, hv⟩ := spec_imp_exists (rr_copy_path s)
  rw [hv0]
  congr 1
  apply alloc.vec.Vec.ext
  rw [hv, hs, Lemma.Proofs.deref_val]

/-- `has_path` asks whether a failure has the path. -/
theorem rr_has_path_loop (found : Slice plan.ranking_reasons.Found) (path : Slice Usize)
    (has : Bool) (i : Usize) (hi : i.val ≤ found.val.length) :
    plan.ranking_reasons.has_path_loop found path has i ⦃ r =>
      r = true ↔ (has = true ∨ ∃ g ∈ found.val.drop i.val, g.path.val = path.val) ⦄ := by
  unfold plan.ranking_reasons.has_path_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧
      ((has = true ∨ ∃ g ∈ found.val.drop i.val, g.path.val = path.val) ↔
        (q.1 = true ∨ ∃ g ∈ found.val.drop q.2.val, g.path.val = path.val)))
  · rintro ⟨h1, j⟩ ⟨hj, hiff⟩
    simp only at hj hiff ⊢
    unfold plan.ranking_reasons.has_path_loop.body
    by_cases hh : h1 = true
    · simp only [hh, ↓reduceIte, spec_ok]
      exact ⟨fun _ => hiff.mpr (Or.inl hh), fun _ => trivial⟩
    · have hf : h1 = false := by simpa using hh
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : j.val < found.val.length
      · have hlt' : j < Slice.len found := (slice_len_lt found j).mpr hlt
        simp only [hlt', ↓reduceIte]
        obtain ⟨g, hg⟩ : ∃ g, found.val[j.val]? = some g := ⟨_, List.getElem?_eq_getElem hlt⟩
        rw [slice_at j hg]
        simp only [bind_ok]
        step with rr_same_path g.path.deref path as ⟨b, hb⟩
        step as ⟨j1, hj1⟩
        have hdrop : found.val.drop j.val = g :: found.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hlt]
          have := List.getElem?_eq_getElem (l := found.val) (i := j.val) hlt
          rw [hg] at this
          exact congrArg (· :: _) (Option.some.inj this).symm
        refine ⟨by omega, ?_, by omega⟩
        simp only [Lemma.Proofs.deref_val] at hb
        rw [hj1, hb]
        rw [hdrop] at hiff
        simp only [List.mem_cons, exists_eq_or_imp, Bool.false_eq_true, false_or] at hiff
        exact hiff
      · have hlt' : ¬ j < Slice.len found := fun h => hlt ((slice_len_lt found j).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have hd : found.val.drop j.val = [] := List.drop_of_length_le (by omega)
        rw [hd] at hiff
        simpa using hiff.symm
  · exact ⟨hi, Iff.rfl⟩

theorem rr_add_one_loop (found : alloc.vec.Vec plan.ranking_reasons.Found)
    (v : alloc.vec.Vec Usize) (b : Bool) (out : alloc.vec.Vec plan.ranking_reasons.Found)
    (i : Usize) (hi : i.val ≤ found.val.length)
    (hcap : out.val.length + (found.val.length - i.val) < Usize.max) :
    plan.ranking_reasons.add_one_loop found v b out i ⦃ r =>
      r.val = out.val ++ (found.val.drop i.val).map (fun g =>
        ({ path := g.path, secondary := g.secondary || (decide (g.path.val = v.val) && b) } :
          plan.ranking_reasons.Found)) ⦄ := by
  unfold plan.ranking_reasons.add_one_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Found × Usize) =>
      found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧
      out.val ++ (found.val.drop i.val).map (fun g =>
        ({ path := g.path, secondary := g.secondary || (decide (g.path.val = v.val) && b) } :
          plan.ranking_reasons.Found)) =
      q.1.val ++ (found.val.drop q.2.val).map (fun g =>
        ({ path := g.path, secondary := g.secondary || (decide (g.path.val = v.val) && b) } :
          plan.ranking_reasons.Found)) ∧
      q.1.val.length + (found.val.length - q.2.val) < Usize.max)
  · rintro ⟨o, j⟩ ⟨hj, hst, hc⟩
    simp only at hj hst hc ⊢
    unfold plan.ranking_reasons.add_one_loop.body
    by_cases hlt : j.val < found.val.length
    · have hlt' : j < alloc.vec.Vec.len found := (vec_len_lt found j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨g, hg⟩ : ∃ g, found.val[j.val]? = some g := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hg]
      simp only [bind_ok]
      step with rr_same_path g.path.deref v.deref as ⟨same, hsame⟩
      rw [rr_copy_path_eq _ g.path rfl]
      simp only [bind_ok]
      have hcap' : o.val.length < Usize.max := by omega
      have hdrop : found.val.drop j.val = g :: found.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have := List.getElem?_eq_getElem (l := found.val) (i := j.val) hlt
        rw [hg] at this
        exact congrArg (· :: _) (Option.some.inj this).symm
      have hsame' : same = decide (g.path.val = v.val) := by
        simp only [Lemma.Proofs.deref_val] at hsame
        cases same <;> simp_all
      have hfin : ∀ (o1 : alloc.vec.Vec plan.ranking_reasons.Found) (j1 : Usize),
          o1.val = o.val ++ [{ path := g.path, secondary :=
            g.secondary || (decide (g.path.val = v.val) && b) }] → j1.val = j.val + 1 →
          j1.val ≤ found.val.length ∧
            out.val ++ (found.val.drop i.val).map (fun g => ({ path := g.path, secondary :=
              g.secondary || (decide (g.path.val = v.val) && b) } : plan.ranking_reasons.Found)) =
            o1.val ++ (found.val.drop j1.val).map (fun g => ({ path := g.path, secondary :=
              g.secondary || (decide (g.path.val = v.val) && b) } : plan.ranking_reasons.Found)) ∧
            o1.val.length + (found.val.length - j1.val) < Usize.max := by
        intro o1 j1 ho1 hj1
        refine ⟨by omega, ?_, by rw [ho1]; simp; omega⟩
        rw [ho1, hj1, hst, hdrop]
        simp
      by_cases hs : g.secondary = true
      · simp only [hs, ↓reduceIte]
        step with alloc.vec.Vec.push_spec o _ hcap' as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        obtain ⟨h1, h2, h3⟩ := hfin o1 j1 (by rw [ho1]; simp [hs]) hj1
        exact ⟨h1, h2, h3, by omega⟩
      · have hs' : g.secondary = false := by simpa using hs
        simp only [hs', Bool.false_eq_true, ↓reduceIte]
        by_cases hsm : same = true
        · simp only [hsm, ↓reduceIte]
          step with alloc.vec.Vec.push_spec o _ hcap' as ⟨o1, ho1⟩
          step as ⟨j1, hj1⟩
          obtain ⟨h1, h2, h3⟩ := hfin o1 j1 (by rw [ho1, ← hsame', hs', hsm]; simp) hj1
          exact ⟨h1, h2, h3, by omega⟩
        · have hsf : same = false := by simpa using hsm
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          step with alloc.vec.Vec.push_spec o _ hcap' as ⟨o1, ho1⟩
          step as ⟨j1, hj1⟩
          obtain ⟨h1, h2, h3⟩ := hfin o1 j1 (by rw [ho1, ← hsame', hs', hsf]; simp) hj1
          exact ⟨h1, h2, h3, by omega⟩
    · have hlt' : ¬ j < alloc.vec.Vec.len found := fun h => hlt ((vec_len_lt found j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : found.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hst
      simpa using hst.symm
  · exact ⟨hi, rfl, hcap⟩

theorem path_eq_iff {a b : alloc.vec.Vec Usize} :
    a.val = b.val ↔ a.val.map (·.val) = b.val.map (·.val) :=
  ⟨fun h => by rw [h], fun h => rr_ids_inj h⟩

/-- `add_one` is `addOne`. -/
theorem rr_add_one (found : alloc.vec.Vec plan.ranking_reasons.Found)
    (f : plan.ranking_reasons.Found) (hcap : found.val.length + 1 < Usize.max) :
    plan.ranking_reasons.add_one found f ⦃ r =>
      r.val.length ≤ found.val.length + 1 ∧ ∀ fs, FoundRep found.val fs →
        FoundRep r.val (addOne fs (f.path.val.map (·.val), f.secondary)) ⦄ := by
  unfold plan.ranking_reasons.add_one
  simp only
  step with rr_has_path_loop found.deref f.path.deref false 0#usize (by simp) as ⟨has, hhas⟩
  step with rr_add_one_loop found f.path f.secondary (alloc.vec.Vec.new plan.ranking_reasons.Found)
    0#usize (by simp) (by simp [alloc.vec.Vec.new]; omega) as ⟨out, hout⟩
  have hmap : ∀ g ∈ found.val, (g.path.val.map (·.val), g.secondary || (decide (g.path.val.map (·.val) =
      f.path.val.map (·.val)) && f.secondary)) =
      ((({ path := g.path, secondary := g.secondary || (decide (g.path.val = f.path.val) &&
        f.secondary) } : plan.ranking_reasons.Found).path.val.map (·.val)),
        ({ path := g.path, secondary := g.secondary || (decide (g.path.val = f.path.val) &&
        f.secondary) } : plan.ranking_reasons.Found).secondary) := by
    intro g _
    simp only [decide_eq_decide.mpr path_eq_iff]
  have hout' : out.val = found.val.map (fun g =>
      ({ path := g.path, secondary := g.secondary || (decide (g.path.val = f.path.val) &&
        f.secondary) } : plan.ranking_reasons.Found)) := by
    rw [hout]; simp [alloc.vec.Vec.new]
  have hhas' : has = true ↔ ∃ g ∈ found.val, g.path.val = f.path.val := by
    rw [hhas]; simp
  have hlen : out.val.length = found.val.length := by rw [hout']; simp
  by_cases hh : has = true
  · simp only [hh, ↓reduceIte, spec_ok]
    refine ⟨by omega, fun fs hfs => ?_⟩
    unfold FoundRep at hfs ⊢
    subst hfs
    unfold addOne
    have hany : ((found.val.map (fun g => (g.path.val.map (·.val), g.secondary))).any
        (fun g => decide (g.1 = f.path.val.map (·.val)))) = true := by
      obtain ⟨g, hg, hgp⟩ := hhas'.mp hh
      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
      exact ⟨_, ⟨g, hg, rfl⟩, by simp only; rw [hgp]⟩
    simp only [hany, ↓reduceIte, List.append_nil]
    rw [hout', List.map_map, List.map_map]
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp]
    simp only [decide_eq_decide.mpr path_eq_iff]
  · have hf : has = false := by simpa using hh
    subst hf
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_copy_path_eq f.path.deref f.path rfl]
    simp only [bind_ok]
    have hcap' : out.val.length < Usize.max := by omega
    step with alloc.vec.Vec.push_spec out _ hcap' as ⟨r, hr⟩
    refine ⟨by rw [hr]; simp; omega, fun fs hfs => ?_⟩
    unfold FoundRep at hfs ⊢
    subst hfs
    unfold addOne
    have hany : ((found.val.map (fun g => (g.path.val.map (·.val), g.secondary))).any
        (fun g => decide (g.1 = f.path.val.map (·.val)))) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq] at hc
      obtain ⟨_, ⟨g', hg', rfl⟩, hp⟩ := hc
      have := hhas'.mpr ⟨g', hg', path_eq_iff.mpr hp⟩
      simp at this
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    rw [hr, hout', List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp]
    simp only [decide_eq_decide.mpr path_eq_iff]

/-- The failures of a row join those found. -/
theorem rr_add_found_loop (more : Slice plan.ranking_reasons.Found)
    (found : alloc.vec.Vec plan.ranking_reasons.Found) (j : Usize) (hj : j.val ≤ more.val.length)
    (hcap : found.val.length + (more.val.length - j.val) < Usize.max) :
    plan.ranking_reasons.add_found_loop more found j ⦃ r =>
      ∀ fs, FoundRep found.val fs → FoundRep r.val (addFound fs
        ((more.val.drop j.val).map (fun g => (g.path.val.map (·.val), g.secondary)))) ⦄ := by
  unfold plan.ranking_reasons.add_found_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Found × Usize) =>
      more.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ more.val.length ∧
      q.1.val.length + (more.val.length - q.2.val) < Usize.max ∧
      ∀ fs, FoundRep found.val fs → ∃ fs', FoundRep q.1.val fs' ∧
        addFound fs ((more.val.drop j.val).map (fun g => (g.path.val.map (·.val), g.secondary))) =
        addFound fs' ((more.val.drop q.2.val).map (fun g => (g.path.val.map (·.val), g.secondary))))
  · rintro ⟨fd, k⟩ ⟨hk, hc, hfs⟩
    simp only at hk hc hfs ⊢
    unfold plan.ranking_reasons.add_found_loop.body
    by_cases hlt : k.val < more.val.length
    · have hlt' : k < Slice.len more := (slice_len_lt more k).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨g, hg⟩ : ∃ g, more.val[k.val]? = some g := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at k hg]
      simp only [bind_ok]
      have hcap1 : fd.val.length + 1 < Usize.max := by omega
      step with rr_add_one fd g hcap1 as ⟨fd1, hfd1l, hfd1r⟩
      step as ⟨k1, hk1⟩
      have hdrop : more.val.drop k.val = g :: more.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have := List.getElem?_eq_getElem (l := more.val) (i := k.val) hlt
        rw [hg] at this
        exact congrArg (· :: _) (Option.some.inj this).symm
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro fs hfs0
      obtain ⟨fs', hfs', heq⟩ := hfs fs hfs0
      refine ⟨_, hfd1r fs' hfs', ?_⟩
      rw [heq, hdrop, hk1]
      simp [addFound]
    · have hlt' : ¬ k < Slice.len more := fun h => hlt ((slice_len_lt more k).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      intro fs hfs0
      obtain ⟨fs', hfs', heq⟩ := hfs fs hfs0
      have hd : more.val.drop k.val = [] := List.drop_of_length_le (by omega)
      rw [heq, hd]
      simpa [addFound] using hfs'
  · exact ⟨hj, hcap, fun fs hfs => ⟨fs, hfs, rfl⟩⟩

/-- `push_found` makes a report of the ranking of each failure. -/
theorem rr_push_found_loop (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found)
    (out : alloc.vec.Vec plan.reports.Report) (i : Usize) (hi : i.val ≤ found.val.length)
    (hcap : out.val.length + (found.val.length - i.val) < Usize.max) :
    plan.ranking_reasons.push_found_loop spot found out i ⦃ r =>
      r.val = out.val ++ (found.val.drop i.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) ⦄ := by
  unfold plan.ranking_reasons.push_found_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) => found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧
      out.val ++ (found.val.drop i.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) =
      q.1.val ++ (found.val.drop q.2.val).map (fun g =>
        ({ spot := spot, rejection := plan.reports.Rejection.Ranking,
           reason := plan.reports.Reason.Rank g.path, secondary := g.secondary } :
          plan.reports.Report)) ∧
      q.1.val.length + (found.val.length - q.2.val) < Usize.max)
  · rintro ⟨o, j⟩ ⟨hj, hst, hc⟩
    simp only at hj hst hc ⊢
    unfold plan.ranking_reasons.push_found_loop.body
    by_cases hlt : j.val < found.val.length
    · have hlt' : j < Slice.len found := (slice_len_lt found j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨g, hg⟩ : ∃ g, found.val[j.val]? = some g := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hg]
      simp only [bind_ok]
      rw [rr_copy_path_eq _ g.path rfl]
      simp only [bind_ok]
      have hcap' : o.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec o _ hcap' as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      have hdrop : found.val.drop j.val = g :: found.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have := List.getElem?_eq_getElem (l := found.val) (i := j.val) hlt
        rw [hg] at this
        exact congrArg (· :: _) (Option.some.inj this).symm
      refine ⟨by omega, ?_, by rw [ho1]; simp; omega, by omega⟩
      rw [ho1, hj1, hst, hdrop]
      simp
    · have hlt' : ¬ j < Slice.len found := fun h => hlt ((slice_len_lt found j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : found.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hst
      simpa using hst.symm
  · exact ⟨hi, rfl, hcap⟩

end Lemma.Link
