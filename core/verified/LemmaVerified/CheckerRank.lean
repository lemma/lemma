import LemmaVerified.CheckerHeights

/-!
# Proof 2: ranks

`check.raise_all` raises a copy of the ranks to the bounds of the terms that bind each
member, in the binding's context, and records the first member whose current rank is
below such a bound. When it records none, the current ranks cover every binding
(`RaiseOK`). `check.rank` repeats until then, or rejects the program.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S X : Type}

theorem note_spec (st : check.Raise) (holds : Bool) (site : check.Site) :
    ∃ st', check.note st holds site = ok st' ∧ st'.next = st.next ∧
      (st'.failed = none → st.failed = none ∧ holds = true) := by
  unfold check.note
  rcases hf : st.failed with _ | x
  · cases holds with
    | true => exact ⟨st, by simp, rfl, fun _ => ⟨rfl, rfl⟩⟩
    | false => exact ⟨{ st with failed := some site }, by simp, rfl, fun h => by simp at h⟩
  · exact ⟨st, by simp, rfl, fun h => by rw [hf] at h; cases h⟩

theorem shape_set_param (P : program.Program S) (R : check.Ranks) (hS : Shape P R) (d i x : Usize)
    (hd : d.val < R.params.val.length) :
    Shape P { R with params := (Aeneas.Std.alloc.vec.Vec.set R.params d
      (Aeneas.Std.alloc.vec.Vec.set R.params.val[d.val] i x)) } := by
  refine ⟨by simp [hS.params], hS.results, hS.implicits, fun k h h' => ?_, hS.result, hS.scales, hS.scale⟩
  simp only [set_val] at h ⊢
  by_cases hk : k = d.val
  · subst hk
    simp only [List.getElem_set_self, set_val, List.length_set]
    exact hS.param _ hd h'
  · rw [List.getElem_set_ne (Ne.symm hk)]
    exact hS.param k (by simpa using h) h'

theorem shape_set_result (P : program.Program S) (R : check.Ranks) (hS : Shape P R) (d i x : Usize)
    (hd : d.val < R.results.val.length) :
    Shape P { R with results := (Aeneas.Std.alloc.vec.Vec.set R.results d
      (Aeneas.Std.alloc.vec.Vec.set R.results.val[d.val] i x)) } := by
  refine ⟨hS.params, by simp [hS.results], hS.implicits, hS.param, fun k h h' => ?_, hS.scales, hS.scale⟩
  simp only [set_val] at h ⊢
  by_cases hk : k = d.val
  · subst hk
    simp only [List.getElem_set_self, set_val, List.length_set]
    exact hS.result _ hd h'
  · rw [List.getElem_set_ne (Ne.symm hk)]
    exact hS.result k (by simpa using h) h'

theorem shape_set_implicit (P : program.Program S) (R : check.Ranks) (hS : Shape P R) (g x : Usize) :
    Shape P { R with implicits := Aeneas.Std.alloc.vec.Vec.set R.implicits g x } :=
  ⟨hS.params, hS.results, by simp [hS.implicits], hS.param, hS.result, hS.scales, hS.scale⟩

theorem shape_set_scale (P : program.Program S) (R : check.Ranks) (hS : Shape P R) (f u x : Usize)
    (hf : f.val < R.scales.val.length) :
    Shape P { R with scales := (Aeneas.Std.alloc.vec.Vec.set R.scales f
      (Aeneas.Std.alloc.vec.Vec.set R.scales.val[f.val] u x)) } := by
  refine ⟨hS.params, hS.results, hS.implicits, hS.param, hS.result, by simp [hS.scales], fun k h h' => ?_⟩
  simp only [set_val] at h ⊢
  by_cases hk : k = f.val
  · subst hk
    simp only [List.getElem_set_self, set_val, List.length_set]
    exact hS.scale _ hf h'
  · rw [List.getElem_set_ne (Ne.symm hk)]
    exact hS.scale k (by simpa using h) h'

theorem raise_scale_ok (P : program.Program S) (st : check.Raise) (f u need : Usize) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R) (hf : f.val < P.families.val.length)
    (hu : u.val < P.families.val[f.val].units.val.length) :
    ∃ st', check.raise_scale st f u need R = ok st' ∧ Shape P st'.next ∧
      (st'.failed = none → st.failed = none ∧ need.val ≤ rs R f u) := by
  unfold check.raise_scale
  have hf1 : f.val < st.next.scales.val.length := by rw [hS.scales]; exact hf
  have hu1 : u.val < st.next.scales.val[f.val].val.length := by rw [hS.scale _ hf1 hf]; exact hu
  have hf2 : f.val < R.scales.val.length := by rw [hR.scales]; exact hf
  have hu2 : u.val < R.scales.val[f.val].val.length := by rw [hR.scale _ hf2 hf]; exact hu
  obtain ⟨x, hx, -, -⟩ := larger_eq st.next.scales.val[f.val].val[u.val] need
  obtain ⟨st', hn, hnx, hnf⟩ := note_spec { st with next := { st.next with scales :=
      (Aeneas.Std.alloc.vec.Vec.set st.next.scales f
        (Aeneas.Std.alloc.vec.Vec.set st.next.scales.val[f.val] u x)) } }
    (decide (need ≤ R.scales.val[f.val].val[u.val])) (.Scale f u)
  refine ⟨st', by simp [vec_index_usize _ _ hf1, vec_index_usize _ _ hu1, hx, vec_index_mut_usize _ _ hf1,
    vec_index_mut_usize _ _ hu1, vec_index_usize _ _ hf2, vec_index_usize _ _ hu2]; exact hn, ?_, ?_⟩
  · rw [hnx]; exact shape_set_scale P st.next hS f u x hf1
  · intro h
    obtain ⟨h1, h2⟩ := hnf h
    refine ⟨h1, ?_⟩
    rw [rs_get R f u hf2 hu2]
    simpa using h2

theorem raise_param_ok (P : program.Program S) (st : check.Raise) (d i need : Usize) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].params.val.length) :
    ∃ st', check.raise_param st d i need R = ok st' ∧ Shape P st'.next ∧
      (st'.failed = none → st.failed = none ∧ need.val ≤ rp R d i) := by
  unfold check.raise_param
  have hd1 : d.val < st.next.params.val.length := by rw [hS.params]; exact hd
  have hi1 : i.val < st.next.params.val[d.val].val.length := by rw [hS.param _ hd1 hd]; exact hi
  have hd2 : d.val < R.params.val.length := by rw [hR.params]; exact hd
  have hi2 : i.val < R.params.val[d.val].val.length := by rw [hR.param _ hd2 hd]; exact hi
  obtain ⟨x, hx, -, -⟩ := larger_eq st.next.params.val[d.val].val[i.val] need
  obtain ⟨st', hn, hnx, hnf⟩ := note_spec { st with next := { st.next with params :=
      (Aeneas.Std.alloc.vec.Vec.set st.next.params d
        (Aeneas.Std.alloc.vec.Vec.set st.next.params.val[d.val] i x)) } }
    (decide (need ≤ R.params.val[d.val].val[i.val])) (.Param d i)
  refine ⟨st', by simp [vec_index_usize _ _ hd1, vec_index_usize _ _ hi1, hx, vec_index_mut_usize _ _ hd1,
    vec_index_mut_usize _ _ hi1, vec_index_usize _ _ hd2, vec_index_usize _ _ hi2]; exact hn, ?_, ?_⟩
  · rw [hnx]; exact shape_set_param P st.next hS d i x hd1
  · intro h
    obtain ⟨h1, h2⟩ := hnf h
    refine ⟨h1, ?_⟩
    rw [rp_get R d i hd2 hi2]
    simpa using h2

theorem raise_result_ok (P : program.Program S) (st : check.Raise) (d i need : Usize) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].results.val.length) :
    ∃ st', check.raise_result st d i need R = ok st' ∧ Shape P st'.next ∧
      (st'.failed = none → st.failed = none ∧ need.val ≤ rr R d i) := by
  unfold check.raise_result
  have hd1 : d.val < st.next.results.val.length := by rw [hS.results]; exact hd
  have hi1 : i.val < st.next.results.val[d.val].val.length := by rw [hS.result _ hd1 hd]; exact hi
  have hd2 : d.val < R.results.val.length := by rw [hR.results]; exact hd
  have hi2 : i.val < R.results.val[d.val].val.length := by rw [hR.result _ hd2 hd]; exact hi
  obtain ⟨x, hx, -, -⟩ := larger_eq st.next.results.val[d.val].val[i.val] need
  obtain ⟨st', hn, hnx, hnf⟩ := note_spec { st with next := { st.next with results :=
      (Aeneas.Std.alloc.vec.Vec.set st.next.results d
        (Aeneas.Std.alloc.vec.Vec.set st.next.results.val[d.val] i x)) } }
    (decide (need ≤ R.results.val[d.val].val[i.val])) (.Result d i)
  refine ⟨st', by simp [vec_index_usize _ _ hd1, vec_index_usize _ _ hi1, hx, vec_index_mut_usize _ _ hd1,
    vec_index_mut_usize _ _ hi1, vec_index_usize _ _ hd2, vec_index_usize _ _ hi2]; exact hn, ?_, ?_⟩
  · rw [hnx]; exact shape_set_result P st.next hS d i x hd1
  · intro h
    obtain ⟨h1, h2⟩ := hnf h
    refine ⟨h1, ?_⟩
    rw [rr_get R d i hd2 hi2]
    simpa using h2

theorem raise_implicit_ok (P : program.Program S) (st : check.Raise) (g need : Usize) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R) (hg : g.val < P.implicits.val.length) :
    ∃ st', check.raise_implicit st g need R = ok st' ∧ Shape P st'.next ∧
      (st'.failed = none → st.failed = none ∧ need.val ≤ ri R g) := by
  unfold check.raise_implicit
  have hg1 : g.val < st.next.implicits.val.length := by rw [hS.implicits]; exact hg
  have hg2 : g.val < R.implicits.val.length := by rw [hR.implicits]; exact hg
  obtain ⟨x, hx, -, -⟩ := larger_eq st.next.implicits.val[g.val] need
  obtain ⟨st', hn, hnx, hnf⟩ := note_spec { st with next := { st.next with implicits :=
      (Aeneas.Std.alloc.vec.Vec.set st.next.implicits g x) } }
    (decide (need ≤ R.implicits.val[g.val])) (.Implicit g)
  refine ⟨st', by simp [vec_index_usize _ _ hg1, hx, vec_index_mut_usize _ _ hg1,
    vec_index_usize _ _ hg2]; exact hn, ?_, ?_⟩
  · rw [hnx]; exact shape_set_implicit P st.next hS g x
  · intro h
    obtain ⟨h1, h2⟩ := hnf h
    refine ⟨h1, ?_⟩
    rw [ri_get R g hg2]
    simpa using h2

/-- A raise state that keeps the shape and, while nothing failed, `Q` holds and nothing
had failed at `st0`. -/
def Mono (P : program.Program S) (st0 st : check.Raise) (Q : Prop) : Prop :=
  Shape P st.next ∧ (st.failed = none → st0.failed = none ∧ Q)

theorem raise_param_terms_spec (P : program.Program S) (st : check.Raise) (d i : Usize) (ts : Slice Usize)
    (needs : Slice Usize) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].params.val.length)
    (ha : ∀ a ∈ ts.val, a.val < needs.val.length) :
    ∃ st', check.raise_param_terms st d i ts needs R = ok st' ∧
      Mono P st st' (∀ a ∈ ts.val, (needs.val[a.val]!).val ≤ rp R d i) := by
  unfold check.raise_param_terms check.raise_param_terms_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hl, hi'⟩ := slice_inv (fun p => check.raise_param_terms_loop.body d i needs R p.1 p.2) ts id
    (fun k x => Mono P st x (∀ a ∈ ts.val.take k, (needs.val[a.val]!).val ≤ rp R d i))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d i needs.val[ts.val[k].val] R hx1 hR hd hi
      refine ⟨y, by simp [check.raise_param_terms_loop.body, next_lt ts k hk, slice_index needs _ hak, hy],
        hy1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun a ham => ?_⟩
      rcases (mem_take_succ ts.val k hk a).1 ham with ham | rfl
      · exact h4 a ham
      · rw [get!_eq _ _ hak]; exact h2)
    (by intro k x hk; simp [check.raise_param_terms_loop.body, next_ge ts k hk])
    0 st ⟨hS, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hl, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem raise_preds_spec (P : program.Program S) (st : check.Raise) (d i : Usize) (preds : Slice program.Pred)
    (needs : Slice Usize) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].params.val.length)
    (ha : ∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, a.val < needs.val.length) :
    ∃ st', check.raise_preds st d i preds needs R = ok st' ∧
      Mono P st st' (∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, (needs.val[a.val]!).val ≤ rp R d i) := by
  unfold check.raise_preds check.raise_preds_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hl, hi'⟩ := slice_inv (fun p => check.raise_preds_loop.body d i needs R p.1 p.2) preds id
    (fun k x => Mono P st x (∀ pr ∈ preds.val.take k, ∀ a ∈ predTerms pr, (needs.val[a.val]!).val ≤ rp R d i))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      have fin : ∀ y, Mono P x y (∀ a ∈ predTerms preds.val[k], (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P st y (∀ pr ∈ preds.val.take (k + 1), ∀ a ∈ predTerms pr, (needs.val[a.val]!).val ≤ rp R d i) := by
        intro y ⟨hy1, hy2⟩
        refine ⟨hy1, fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hy2 h
        obtain ⟨h3, h4⟩ := hx2 h1
        refine ⟨h3, fun pr hpr => ?_⟩
        rcases (mem_take_succ preds.val k hk pr).1 hpr with hpr | rfl
        · exact h4 pr hpr
        · exact h2
      simp only [check.raise_preds_loop.body, next_lt preds k hk, bind_ok]
      rcases hp : preds.val[k] with a | a | ts
      · rw [hp] at hak fin
        have hal := hak a (by simp [predTerms])
        obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d i needs.val[a.val] R hx1 hR hd hi
        exact ⟨y, by simp [slice_index needs _ hal, hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' => by
          simp [predTerms] at ha'; subst ha'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩
      · rw [hp] at hak fin
        have hal := hak a (by simp [predTerms])
        obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d i needs.val[a.val] R hx1 hR hd hi
        exact ⟨y, by simp [slice_index needs _ hal, hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' => by
          simp [predTerms] at ha'; subst ha'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩
      · rw [hp] at hak fin
        obtain ⟨y, hy, hy1, hy2⟩ := raise_param_terms_spec P x d i (alloc.vec.Vec.deref ts) needs R hx1 hR hd hi
          (fun a h => hak a (by simpa [predTerms] using h))
        exact ⟨y, by simp [hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' =>
          (hy2 h).2 a' (by simpa [predTerms] using ha')⟩⟩⟩)
    (by intro k x hk; simp [check.raise_preds_loop.body, next_ge preds k hk])
    0 st ⟨hS, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hl, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem zero_ranks_spec (P : program.Program S) : ∃ R, check.zero_ranks P = ok R ∧ Shape P R := by
  unfold check.zero_ranks check.zero_ranks_loop0 check.zero_ranks_loop1
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.zero_ranks_loop0.body p.1 p.2.1 p.2.2)
    (alloc.vec.Vec.deref P.defs) id
    (fun k (st : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (alloc.vec.Vec Usize)) =>
      st.1.val.length = k ∧ st.2.val.length = k ∧
      ∀ m (h1 : m < st.1.val.length) (h2 : m < st.2.val.length) (h3 : m < P.defs.val.length),
        st.1.val[m].val.length = P.defs.val[m].params.val.length ∧
        st.2.val[m].val.length = P.defs.val[m].results.val.length)
    (by
      rintro k ⟨ps, rs⟩ hk ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have hk' : k < P.defs.val.length := by simpa using hk
      obtain ⟨z1, hz1, hz1l⟩ := zeros_spec (alloc.vec.Vec.len P.defs.val[k].params)
      obtain ⟨z2, hz2, hz2l⟩ := zeros_spec (alloc.vec.Vec.len P.defs.val[k].results)
      have hm : k < Usize.max := by have := P.defs.property; omega
      obtain ⟨p1, hp1, hp1v⟩ := push_eq ps z1 (by omega)
      obtain ⟨p2, hp2, hp2v⟩ := push_eq rs z2 (by omega)
      refine ⟨(p1, p2), by simp [check.zero_ranks_loop0.body, next_lt _ k hk, hz1, hz2, hp1, hp2], ?_⟩
      refine ⟨by simp [hp1v, h1], by simp [hp2v, h2], fun m hm1 hm2 hm3 => ?_⟩
      simp only [hp1v, hp2v] at hm1 hm2 ⊢
      by_cases hmk : m < k
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact h3 m (by omega) (by omega) hm3
      · have hme : m = k := by simp at hm1; omega
        subst hme
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [h1, h2, hz1l, hz2l])
    (by
      rintro k ⟨ps, rs⟩ hk
      simp [check.zero_ranks_loop0.body, next_ge _ k hk])
    0 (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ⟨by simp, by simp, fun m h => by simp at h⟩ (Nat.zero_le _)
  obtain ⟨sc, hlsc, hisc⟩ := slice_inv (fun p => check.zero_ranks_loop1.body p.1 p.2)
    (alloc.vec.Vec.deref P.families) id
    (fun k (sc : alloc.vec.Vec (alloc.vec.Vec Usize)) => sc.val.length = k ∧
      ∀ m (h1 : m < sc.val.length) (h3 : m < P.families.val.length),
        sc.val[m].val.length = P.families.val[m].units.val.length)
    (by
      intro k sc hk ⟨h1, h2⟩
      have hk' : k < P.families.val.length := by simpa using hk
      obtain ⟨z1, hz1, hz1l⟩ := zeros_spec (alloc.vec.Vec.len P.families.val[k].units)
      have hm : k < Usize.max := by have := P.families.property; omega
      obtain ⟨p1, hp1, hp1v⟩ := push_eq sc z1 (by omega)
      refine ⟨p1, by simp [check.zero_ranks_loop1.body, next_lt _ k hk, hz1, hp1], by simp [hp1v, h1],
        fun m hm1 hm3 => ?_⟩
      simp only [hp1v] at hm1 ⊢
      by_cases hmk : m < k
      · rw [List.getElem_append_left (by omega)]
        exact h2 m (by omega) hm3
      · have hme : m = k := by simp at hm1; omega
        subst hme
        rw [List.getElem_append_right (by omega)]
        simp [h1, hz1l])
    (by intro k sc hk; simp [check.zero_ranks_loop1.body, next_ge _ k hk])
    0 (alloc.vec.Vec.new _) ⟨by simp, fun m h => by simp at h⟩ (Nat.zero_le _)
  obtain ⟨z, hz, hzl⟩ := zeros_spec (alloc.vec.Vec.len P.implicits)
  obtain ⟨h1, h2, h3⟩ := hi
  rcases st with ⟨ps, rs⟩
  refine ⟨⟨ps, rs, z, sc⟩, by simp [hl, hlsc, hz], ⟨by simpa using h1, by simpa using h2, by simpa using hzl,
    fun m hm hm' => (h3 m hm (by simp at h1 h2 ⊢; omega) hm').1,
    fun m hm hm' => (h3 m (by simp at h1 h2 ⊢; omega) hm hm').2, by simpa using hisc.1,
    fun m hm hm' => hisc.2 m hm hm'⟩⟩

theorem mono_trans {P : program.Program S} {st0 st1 st2 : check.Raise} {Q1 Q2 : Prop}
    (h1 : Mono P st0 st1 Q1) (h2 : Mono P st1 st2 Q2) : Mono P st0 st2 (Q1 ∧ Q2) := by
  refine ⟨h2.1, fun h => ?_⟩
  obtain ⟨a, b⟩ := h2.2 h
  obtain ⟨c, e⟩ := h1.2 a
  exact ⟨c, e, b⟩

theorem mono_refl {P : program.Program S} {st : check.Raise} (hS : Shape P st.next) : Mono P st st True :=
  ⟨hS, fun h => ⟨h, trivial⟩⟩

theorem mono_weaken {P : program.Program S} {st0 st : check.Raise} {Q Q' : Prop} (h : Mono P st0 st Q)
    (hq : Q → Q') : Mono P st0 st Q' :=
  ⟨h.1, fun hf => ⟨(h.2 hf).1, hq (h.2 hf).2⟩⟩

/-- The bindings of parameter `i` of `d` are below its rank. -/
def ParamRaised (needs : List Usize) (R : check.Ranks) (d i : Usize) (pd : program.ParamDecl) : Prop :=
  (∀ a, pd.default = some a → (needs[a.val]!).val ≤ rp R d i) ∧
    ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (needs[a.val]!).val ≤ rp R d i

/-- A measure parameter is above the scales of its family's dynamic units
(`LemmaCore.Ranked.measParams`). -/
def MeasRaised (P : program.Program S) (R : check.Ranks) (d i : Usize) (pd : program.ParamDecl) : Prop :=
  ∀ f sz, measOfP pd.ty = some (f, sz) → ∀ (u a : Usize) fam, P.families.val[f.val]? = some fam →
    fam.units.val[u.val]? = some (.Term a) → rs R f u < rp R d i

/-- Everything that raises parameter `i` of `d`: its bindings, its origin, its scales. -/
def ParamRaisedM (P : program.Program S) (needs : List Usize) (R : check.Ranks) (d i : Usize)
    (pd : program.ParamDecl) : Prop :=
  ParamRaised needs R d i pd ∧ (∀ a, pd.origin = some a → (needs[a.val]!).val ≤ rp R d i) ∧
    MeasRaised P R d i pd

/-- A `while i < n` loop whose state also carries a constant `a`. -/
theorem index_inv_const {A σ β : Type} (body : A × σ × Usize → Result (ControlFlow (A × σ × Usize) β))
    (n : Nat) (fin : σ → β) (a : A) (Inv : Nat → σ → Prop)
    (hstep : ∀ (i : Usize) (st : σ), i.val < n → Inv i.val st →
      ∃ (st' : σ) (j : Usize), body (a, st, i) = ok (cont (a, st', j)) ∧ j.val = i.val + 1 ∧ Inv (i.val + 1) st')
    (hdone : ∀ (i : Usize) (st : σ), n ≤ i.val → body (a, st, i) = ok (done (fin st)))
    (i : Usize) (st : σ) (hi : Inv i.val st) (hle : i.val ≤ n) :
    ∃ st', loop body (a, st, i) = ok (fin st') ∧ Inv n st' := by
  induction h : n - i.val generalizing i st with
  | zero =>
    have he : i.val = n := by omega
    exact ⟨st, by rw [loop, hdone i st (by omega)]; simp, he ▸ hi⟩
  | succ k ih =>
    have hlt : i.val < n := by omega
    obtain ⟨st', j, hb, hj, hinv⟩ := hstep i st hlt hi
    obtain ⟨st'', hl, ha⟩ := ih j st' (by rw [hj]; exact hinv) (by omega) (by omega)
    exact ⟨st'', by rw [loop, hb]; simpa using hl, ha⟩

theorem raise_above_ok (P : program.Program S) (st : check.Raise) (d i r : Usize) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].params.val.length) :
    ∃ st', check.raise_above st d i r R = ok st' ∧ Shape P st'.next ∧
      (st'.failed = none → st.failed = none ∧ r.val < rp R d i) := by
  unfold check.raise_above
  by_cases hm : r < core.num.Usize.MAX
  · have hm' : r.val + (1#usize).val ≤ Usize.max := by
      have : r.val < Usize.max := by scalar_tac
      simp; omega
    obtain ⟨y, hy, hyv⟩ := usize_add_ok r 1#usize hm'
    obtain ⟨st', h1, h2, h3⟩ := raise_param_ok P st d i y R hS hR hd hi
    exact ⟨st', by simp [hm, hy, h1], h2, fun h => ⟨(h3 h).1, by have := (h3 h).2; simp at hyv; omega⟩⟩
  · obtain ⟨st', hn, hnx, hnf⟩ := note_spec st false (.Param d i)
    exact ⟨st', by simp [hm, hn], by rw [hnx]; exact hS, fun h => by have := (hnf h).2; cases this⟩

theorem raise_measure_spec (P : program.Program S) (hpre : FactsPre P) (st : check.Raise) (d i : Usize)
    (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].params.val.length) :
    ∃ st', check.raise_measure st P d i R = ok st' ∧
      Mono P st st' (MeasRaised P R d i P.defs.val[d.val].params.val[i.val]) := by
  unfold check.raise_measure check.raise_measure_loop
  simp only [vec_index _ _ hd, vec_index _ _ hi, bind_ok, measure_of_eq]
  cases hm : measOfP P.defs.val[d.val].params.val[i.val].ty with
  | none => exact ⟨st, rfl, mono_weaken (mono_refl hS) (fun _ f sz h => by rw [hm] at h; cases h)⟩
  | some x =>
    obtain ⟨f, sz⟩ := x
    have hf := hpre.measures d.val hd _ (List.getElem_mem hi) f sz hm
    obtain ⟨st', hl, hi'⟩ := index_inv_const
      (fun p => check.raise_measure_loop.body P.families d i f p.1 p.2.1 p.2.2)
      P.families.val[f.val].units.val.length id R
      (fun k x => Mono P st x (∀ (u a : Usize), u.val < k →
        P.families.val[f.val].units.val[u.val]? = some (.Term a) → rs R f u < rp R d i))
      (by
        intro u x hu hx
        obtain ⟨nx, hnx, hnxv⟩ := succ_ok u P.families.val[f.val].units.val.length hu (by scalar_tac)
        cases hdu : isTermL (P.families.val[f.val].units.val[u.val]'hu) with
        | false =>
          refine ⟨x, nx, by simp [check.raise_measure_loop.body, vec_index _ _ hf, hu, dynamic_unit_eq _ u hu,
            hdu, hnx], hnxv, mono_weaken hx (fun q u' a hu' hua => ?_)⟩
          by_cases huu : u'.val < u.val
          · exact q u' a huu hua
          · have : u' = u := by scalar_tac
            subst this
            rw [List.getElem?_eq_getElem hu] at hua
            rw [Option.some.inj hua] at hdu
            simp [isTermL] at hdu
        | true =>
          have hf2 : f.val < R.scales.val.length := by rw [hR.scales]; exact hf
          have hu2 : u.val < R.scales.val[f.val].val.length := by rw [hR.scale _ hf2 hf]; exact hu
          obtain ⟨y, hy, hy1, hy2⟩ := raise_above_ok P x d i R.scales.val[f.val].val[u.val] R hx.1 hR hd hi
          refine ⟨y, nx, by simp [check.raise_measure_loop.body, vec_index _ _ hf, hu, dynamic_unit_eq _ u hu, hdu,
            vec_index _ _ hf2, vec_index_usize _ _ hu2, hy, hnx], hnxv, ⟨hy1, fun h => ?_⟩⟩
          obtain ⟨h1, h2⟩ := hy2 h
          obtain ⟨h3, h4⟩ := hx.2 h1
          refine ⟨h3, fun u' a hu' hua => ?_⟩
          by_cases huu : u'.val < u.val
          · exact h4 u' a huu hua
          · have : u' = u := by scalar_tac
            subst this
            rw [rs_get R f u' hf2 hu2]; exact h2)
      (by
        intro u x hu
        have : ¬ (u.val < P.families.val[f.val].units.val.length) := by omega
        simp [check.raise_measure_loop.body, vec_index _ _ hf, this])
      0#usize st ⟨hS, fun h => ⟨h, fun u a hu => by simp at hu⟩⟩ (by simp)
    refine ⟨st', by simpa using hl, mono_weaken hi' (fun q f' sz' hm' u a fam hfam hua => ?_)⟩
    rw [hm] at hm'
    cases hm'
    rw [List.getElem?_eq_getElem hf] at hfam
    cases hfam
    exact q u a (List.getElem?_eq_some_iff.1 hua).1 hua

theorem raise_family_spec (P : program.Program S) (st : check.Raise) (f : Usize) (needs : Slice Usize)
    (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R) (hf : f.val < P.families.val.length)
    (ha : ∀ (u : Nat) a, P.families.val[f.val].units.val[u]? = some (.Term a) → a.val < needs.val.length) :
    ∃ st', check.raise_family st P f needs R = ok st' ∧
      Mono P st st' (∀ (u a : Usize), P.families.val[f.val].units.val[u.val]? = some (.Term a) →
        (needs.val[a.val]!).val ≤ rs R f u) := by
  unfold check.raise_family check.raise_family_loop
  obtain ⟨st', hl, hi'⟩ := index_inv (fun p => check.raise_family_loop.body P f needs R p.1 p.2)
    P.families.val[f.val].units.val.length id
    (fun k x => Mono P st x (∀ (u a : Usize), u.val < k →
      P.families.val[f.val].units.val[u.val]? = some (.Term a) → (needs.val[a.val]!).val ≤ rs R f u))
    (by
      intro u x hu hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok u P.families.val[f.val].units.val.length hu (by scalar_tac)
      rcases hsc : P.families.val[f.val].units.val[u.val] with c | a
      · refine ⟨x, nx, by simp [check.raise_family_loop.body, vec_index _ _ hf, hu, vec_index_usize _ _ hu, hsc,
          check.raise_unit, hnx], hnxv, mono_weaken hx (fun q u' a hu' hua => ?_)⟩
        by_cases huu : u'.val < u.val
        · exact q u' a huu hua
        · have : u' = u := by scalar_tac
          subst this; rw [List.getElem?_eq_getElem hu, hsc] at hua; cases hua
      · have hal : a.val < needs.val.length := ha u.val a (by rw [List.getElem?_eq_getElem hu, hsc])
        obtain ⟨y, hy, hy1, hy2⟩ := raise_scale_ok P x f u needs.val[a.val] R hx.1 hR hf hu
        refine ⟨y, nx, by simp [check.raise_family_loop.body, vec_index _ _ hf, hu, vec_index_usize _ _ hu, hsc,
          check.raise_unit, slice_index needs a hal, hy, hnx], hnxv, ⟨hy1, fun h => ?_⟩⟩
        obtain ⟨h1, h2⟩ := hy2 h
        obtain ⟨h3, h4⟩ := hx.2 h1
        refine ⟨h3, fun u' a' hu' hua => ?_⟩
        by_cases huu : u'.val < u.val
        · exact h4 u' a' huu hua
        · have : u' = u := by scalar_tac
          subst this; rw [List.getElem?_eq_getElem hu, hsc] at hua; cases hua
          rw [get!_eq _ _ hal]; exact h2)
    (by
      intro u x hu
      have : ¬ (u.val < P.families.val[f.val].units.val.length) := by omega
      simp [check.raise_family_loop.body, vec_index _ _ hf, this])
    0#usize st ⟨hS, fun h => ⟨h, fun u a hu => by simp at hu⟩⟩ (by simp)
  exact ⟨st', hl, mono_weaken hi' (fun q u a hua => q u a (List.getElem?_eq_some_iff.1 hua).1 hua)⟩

theorem raise_params_spec (P : program.Program S) (hpre : FactsPre P) (st : check.Raise) (d : Usize)
    (needs : Slice Usize) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (ha : ∀ pd ∈ P.defs.val[d.val].params.val, (∀ a, pd.default = some a → a.val < needs.val.length) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < needs.val.length)
    (ho : ∀ pd ∈ P.defs.val[d.val].params.val, ∀ a, pd.origin = some a → a.val < needs.val.length) :
    ∃ st', check.raise_params st P d needs R = ok st' ∧
      Mono P st st' (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].params.val.length),
        ParamRaisedM P needs.val R d i P.defs.val[d.val].params.val[i.val]) := by
  unfold check.raise_params check.raise_params_loop
  obtain ⟨st', hl, hi'⟩ := index_inv (fun p => check.raise_params_loop.body P d needs R p.1 p.2)
    P.defs.val[d.val].params.val.length id
    (fun k x => Mono P st x (∀ (i : Usize) (hi : i.val < k) (hi' : i.val < P.defs.val[d.val].params.val.length),
        ParamRaisedM P needs.val R d i P.defs.val[d.val].params.val[i.val]))
    (by
      intro i x hi ⟨hx1, hx2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.defs.val[d.val].params.val.length hi (by scalar_tac)
      have hpd := ha _ (List.getElem_mem hi)
      have hpo := ho _ (List.getElem_mem hi)
      have hwm := fun (v : check.Raise) (hv : Shape P v.next) =>
        raise_measure_spec P hpre v d i R hv hR hd hi
      generalize hpe : P.defs.val[d.val].params.val[i.val] = pd at hpd hpo hwm
      have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].params i = ok pd := by
        rw [vec_index_usize _ _ hi, hpe]
      have fin : ∀ y z o w, Mono P x y (∀ a, pd.default = some a → (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P y z (∀ pr ∈ (alloc.vec.Vec.deref pd.preds).val, ∀ a ∈ predTerms pr,
            (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P z o (∀ a, pd.origin = some a → (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P o w (MeasRaised P R d i pd) →
          Mono P st w (∀ (i' : Usize) (hi1 : i'.val < i.val + 1)
            (hi2 : i'.val < P.defs.val[d.val].params.val.length),
            ParamRaisedM P needs.val R d i' P.defs.val[d.val].params.val[i'.val]) := by
        intro y z o w hym hzm hom hwm
        have hall := mono_trans ⟨hx1, hx2⟩ (mono_trans hym (mono_trans hzm (mono_trans hom hwm)))
        refine mono_weaken hall (fun ⟨q1, q2, q3, q4, q5⟩ i' hi1 hi2 => ?_)
        by_cases hii : i'.val < i.val
        · exact q1 i' hii hi2
        · have : i' = i := by scalar_tac
          subst this
          rw [hpe]
          exact ⟨⟨q2, fun pr hpr => q3 pr (by simpa using hpr)⟩, q4, q5⟩
      -- the origin's raise, after the default's and the predicates' raises reach `z`
      have step : ∀ z : check.Raise, Shape P z.next →
          (pd.origin = none → Mono P z z (∀ a, pd.origin = some a → (needs.val[a.val]!).val ≤ rp R d i)) ∧
          ∀ ao, pd.origin = some ao → ∀ hal : ao.val < needs.val.length, ∃ o,
            check.raise_param z d i needs.val[ao.val] R = ok o ∧
            Mono P z o (∀ a, pd.origin = some a → (needs.val[a.val]!).val ≤ rp R d i) := by
        intro z hz
        refine ⟨fun hor => ⟨hz, fun h => ⟨h, fun a h => by rw [hor] at h; cases h⟩⟩, fun ao hor hal => ?_⟩
        obtain ⟨o, ho', ho1, ho2⟩ := raise_param_ok P z d i needs.val[ao.val] R hz hR hd hi
        exact ⟨o, ho', ⟨ho1, fun h => ⟨(ho2 h).1, fun a' h' => by
          rw [hor] at h'; cases h'; rw [get!_eq _ _ hal]; exact (ho2 h).2⟩⟩⟩
      rcases hdf : pd.default with _ | a
      · obtain ⟨z, hz, hzm⟩ := raise_preds_spec P x d i (alloc.vec.Vec.deref pd.preds) needs R hx1 hR hd hi
          (fun pr hpr a ha' => hpd.2 pr (by simpa using hpr) a ha')
        rcases hor : pd.origin with _ | ao
        · have hom := (step z hzm.1).1 hor
          obtain ⟨w, hw, hwm'⟩ := hwm z hzm.1
          exact ⟨w, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf, hz, hor, hw, hnx],
            hnxv, fin x z z w ⟨hx1, fun h => ⟨h, fun a h => by rw [hdf] at h; cases h⟩⟩ hzm hom hwm'⟩
        · have hal' := hpo ao hor
          obtain ⟨o, hoo, hom⟩ := (step z hzm.1).2 ao hor hal'
          obtain ⟨w, hw, hwm'⟩ := hwm o hom.1
          exact ⟨w, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf, hz, hor,
            slice_index needs _ hal', hoo, hw, hnx],
            hnxv, fin x z o w ⟨hx1, fun h => ⟨h, fun a h => by rw [hdf] at h; cases h⟩⟩ hzm hom hwm'⟩
      · have hal := hpd.1 a hdf
        obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d i needs.val[a.val] R hx1 hR hd hi
        obtain ⟨z, hz, hzm⟩ := raise_preds_spec P y d i (alloc.vec.Vec.deref pd.preds) needs R hy1 hR hd hi
          (fun pr hpr a ha' => hpd.2 pr (by simpa using hpr) a ha')
        have hyd : Mono P x y (∀ a', pd.default = some a' → (needs.val[a'.val]!).val ≤ rp R d i) :=
          ⟨hy1, fun h => ⟨(hy2 h).1, fun a' h' => by rw [hdf] at h'; cases h'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩
        rcases hor : pd.origin with _ | ao
        · have hom := (step z hzm.1).1 hor
          obtain ⟨w, hw, hwm'⟩ := hwm z hzm.1
          exact ⟨w, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf,
            slice_index needs _ hal, hy, hz, hor, hw, hnx], hnxv, fin y z z w hyd hzm hom hwm'⟩
        · have hal' := hpo ao hor
          obtain ⟨o, hoo, hom⟩ := (step z hzm.1).2 ao hor hal'
          obtain ⟨w, hw, hwm'⟩ := hwm o hom.1
          exact ⟨w, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf,
            slice_index needs _ hal, hy, hz, hor, slice_index needs _ hal', hoo, hw, hnx], hnxv, fin y z o w hyd hzm hom hwm'⟩)
    (by
      intro i x hi
      have : ¬ (i.val < P.defs.val[d.val].params.val.length) := by omega
      simp [check.raise_params_loop.body, vec_index_usize _ _ hd, this])
    0#usize st ⟨hS, fun h => ⟨h, fun i hi => by simp at hi⟩⟩ (by simp)
  exact ⟨st', hl, mono_weaken hi' (fun q i hi => q i hi hi)⟩

theorem raise_results_spec (P : program.Program S) (st : check.Raise) (d : Usize) (needs : Slice Usize)
    (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (ha : ∀ rd ∈ P.defs.val[d.val].results.val, rd.body.val < needs.val.length) :
    ∃ st', check.raise_results st P d needs R = ok st' ∧
      Mono P st st' (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].results.val.length),
        (needs.val[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i) := by
  unfold check.raise_results check.raise_results_loop
  obtain ⟨st', hl, hi'⟩ := index_inv (fun p => check.raise_results_loop.body P d needs R p.1 p.2)
    P.defs.val[d.val].results.val.length id
    (fun k x => Mono P st x (∀ (i : Usize) (hi : i.val < k) (hi' : i.val < P.defs.val[d.val].results.val.length),
        (needs.val[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i))
    (by
      intro i x hi ⟨hx1, hx2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.defs.val[d.val].results.val.length hi (by scalar_tac)
      have hb := ha _ (List.getElem_mem hi)
      generalize hre : P.defs.val[d.val].results.val[i.val] = rd at hb
      have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].results i = ok rd := by
        rw [vec_index_usize _ _ hi, hre]
      obtain ⟨y, hy, hy1, hy2⟩ := raise_result_ok P x d i needs.val[rd.body.val] R hx1 hR hd hi
      refine ⟨y, nx, by simp [check.raise_results_loop.body, vec_index_usize _ _ hd, hi, hidx,
        slice_index needs _ hb, hy, hnx], hnxv, hy1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun i' hi1 hi2 => ?_⟩
      by_cases hii : i'.val < i.val
      · exact h4 i' hii hi2
      · have : i' = i := by scalar_tac
        subst this
        rw [hre, get!_eq _ _ hb]
        exact h2)
    (by
      intro i x hi
      have : ¬ (i.val < P.defs.val[d.val].results.val.length) := by omega
      simp [check.raise_results_loop.body, vec_index_usize _ _ hd, this])
    0#usize st ⟨hS, fun h => ⟨h, fun i hi => by simp at hi⟩⟩ (by simp)
  exact ⟨st', hl, mono_weaken hi' (fun q i hi => q i hi hi)⟩

/-- The bounds of context `c` (`check.ctx_needs`): the strict ones, or those of a
pass-through global. -/
def cN (needs : List Usize) (pn : List (alloc.vec.Vec Usize)) : Option Usize → List Usize
  | none => needs
  | some g => (pn[g.val]!).val

theorem ctx_needs_eq (needs : Slice Usize) (pn : Slice (alloc.vec.Vec Usize)) (o : Option Usize)
    (h : ∀ g, o = some g → g.val < pn.val.length) :
    ∃ s, check.ctx_needs needs pn o = ok s ∧ s.val = cN needs.val pn.val o := by
  cases o with
  | none => exact ⟨needs, rfl, rfl⟩
  | some g =>
    have hg := h g rfl
    exact ⟨alloc.vec.Vec.deref pn.val[g.val], by simp [check.ctx_needs, slice_index pn g hg],
      by simp [cN, get!_eq _ _ hg]⟩

theorem raise_bindings_spec (P : program.Program S) (st : check.Raise) (bs : Slice (Usize × Usize))
    (passes : Slice (Option Usize)) (needs : Slice Usize) (pn : Slice (alloc.vec.Vec Usize)) (R : check.Ranks)
    (hS : Shape P st.next) (hR : Shape P R)
    (ha : ∀ b ∈ bs.val, b.1.val < P.implicits.val.length ∧ b.1.val < passes.val.length ∧
      (∀ g, ctxOf passes.val b.1 = some g → g.val < pn.val.length) ∧
      b.2.val < (cN needs.val pn.val (ctxOf passes.val b.1)).length) :
    ∃ st', check.raise_bindings st bs passes needs pn R = ok st' ∧
      Mono P st st' (∀ b ∈ bs.val, ((cN needs.val pn.val (ctxOf passes.val b.1))[b.2.val]!).val ≤ ri R b.1) := by
  unfold check.raise_bindings check.raise_bindings_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hl, hi'⟩ := slice_inv (fun p => check.raise_bindings_loop.body passes needs pn R p.1 p.2) bs id
    (fun k x => Mono P st x (∀ b ∈ bs.val.take k,
      ((cN needs.val pn.val (ctxOf passes.val b.1))[b.2.val]!).val ≤ ri R b.1))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hb := ha _ (List.getElem_mem hk)
      rcases hbe : bs.val[k] with ⟨g, a⟩
      rw [hbe] at hb
      obtain ⟨hg1, hg2, hg3, hg4⟩ := hb
      obtain ⟨s, hs, hsv⟩ := ctx_needs_eq needs pn (ctxOf passes.val g) hg3
      have has : a.val < s.val.length := by rw [hsv]; exact hg4
      obtain ⟨y, hy, hy1, hy2⟩ := raise_implicit_ok P x g s.val[a.val] R hx1 hR hg1
      refine ⟨y, by simp [check.raise_bindings_loop.body, next_lt bs k hk, hbe, ctx_of_eq passes g hg2, hs,
        slice_index s _ has, hy], hy1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun b hbm => ?_⟩
      rcases (mem_take_succ bs.val k hk b).1 hbm with hbm | rfl
      · exact h4 b hbm
      · rw [hbe]; simp only; rw [← hsv, get!_eq _ _ has]; exact h2)
    (by intro k x hk; simp [check.raise_bindings_loop.body, next_ge bs k hk])
    0 st ⟨hS, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  exact ⟨st', hl, mono_weaken hi' (fun q b hb => q b (by rwa [List.take_of_length_le (Nat.le_refl _)]))⟩

theorem raise_args_spec (P : program.Program S) (st : check.Raise) (d : Usize) (args : Slice (Usize × Usize))
    (needs : Slice Usize) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (hd : d.val < P.defs.val.length)
    (ha : ∀ b ∈ args.val, b.1.val < P.defs.val[d.val].params.val.length ∧ b.2.val < needs.val.length) :
    ∃ st', check.raise_args st d args needs R = ok st' ∧
      Mono P st st' (∀ b ∈ args.val, (needs.val[b.2.val]!).val ≤ rp R d b.1) := by
  unfold check.raise_args check.raise_args_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hl, hi'⟩ := slice_inv (fun p => check.raise_args_loop.body d needs R p.1 p.2) args id
    (fun k x => Mono P st x (∀ b ∈ args.val.take k, (needs.val[b.2.val]!).val ≤ rp R d b.1))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hb := ha _ (List.getElem_mem hk)
      simp only [check.raise_args_loop.body, next_lt args k hk, bind_ok]
      rcases hbe : args.val[k] with ⟨j, a⟩
      rw [hbe] at hb
      obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d j needs.val[a.val] R hx1 hR hd hb.1
      refine ⟨y, by simp [slice_index needs _ hb.2, hy], hy1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun b hbm => ?_⟩
      rcases (mem_take_succ args.val k hk b).1 hbm with hbm | rfl
      · exact h4 b hbm
      · rw [hbe, get!_eq _ _ hb.2]; exact h2)
    (by intro k x hk; simp [check.raise_args_loop.body, next_ge args k hk])
    0 st ⟨hS, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  exact ⟨st', hl, mono_weaken hi' (fun q b hb => q b (by rwa [List.take_of_length_le (Nat.le_refl _)]))⟩

/-- The lengths `raise_all` reads in the facts and the bounds. -/
structure RaiseFacts (P : program.Program S) (F : check.Facts) (B : check.Bounds) : Prop where
  passes : F.passes.val.length = P.implicits.val.length
  needs : B.needs.val.length = P.terms.val.length
  pneeds : B.pass_needs.val.length = P.implicits.val.length
  pneed : ∀ (g : Usize), g.val < P.implicits.val.length → (F.passes.val[g.val]!).isSome = true →
    (B.pass_needs.val[g.val]!).val.length = P.terms.val.length
  reach : F.reaches.reach.val.length = P.terms.val.length
  preach : F.reaches.pass_reach.val.length = P.implicits.val.length
  preach1 : ∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val ≠ [] →
    (B.pass_needs.val[g.val]!).val.length = P.terms.val.length ∧
      (F.reaches.pass_reach.val[g.val]!).val.length = P.terms.val.length

/-- Every binding of a member is below its rank, in its context. -/
structure RaiseOK (P : program.Program S) (F : check.Facts) (B : check.Bounds) (R : check.Ranks) : Prop where
  params : ∀ (d : Usize) (hd : d.val < P.defs.val.length) (i : Usize)
    (hi : i.val < P.defs.val[d.val].params.val.length),
    ParamRaisedM P B.needs.val R d i P.defs.val[d.val].params.val[i.val]
  scales : ∀ (f : Usize) (hf : f.val < P.families.val.length) (u a : Usize),
    P.families.val[f.val].units.val[u.val]? = some (.Term a) → (B.needs.val[a.val]!).val ≤ rs R f u
  results : ∀ (d : Usize) (hd : d.val < P.defs.val.length) (i : Usize)
    (hi : i.val < P.defs.val[d.val].results.val.length),
    (B.needs.val[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i
  providers : ∀ (d : Usize) (hd : d.val < P.defs.val.length), ∀ b ∈ P.defs.val[d.val].providers.val,
    ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤ ri R b.1
  globals : ∀ (g : Usize) (hg : g.val < P.implicits.val.length) a,
    P.implicits.val[g.val].root = .Global a → (B.needs.val[a.val]!).val ≤ ri R g
  applies : ∀ t (ht : t < P.terms.val.length) d nm args provides callees,
    P.terms.val[t] = .Apply d nm args provides callees →
      (F.reaches.reach.val[t]! = true → ∀ b ∈ args.val, (B.needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
      (∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val[t]! = true →
        ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) ∧
      ∀ b ∈ provides.val, ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤ ri R b.1

theorem ctxOf_some {passes : List (Option Usize)} {g x : Usize} (h : ctxOf passes g = some x) :
    x = g ∧ (passes[g.val]!).isSome = true := by
  unfold ctxOf at h
  split at h
  · cases h; rename_i hs; exact ⟨rfl, hs⟩
  · cases h

theorem cN_len (P : program.Program S) (F : check.Facts) (B : check.Bounds) (hF : RaiseFacts P F B) (g : Usize)
    (hg : g.val < P.implicits.val.length) :
    (∀ x, ctxOf F.passes.val g = some x → x.val < B.pass_needs.val.length) ∧
      (cN B.needs.val B.pass_needs.val (ctxOf F.passes.val g)).length = P.terms.val.length := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨rfl, -⟩ := ctxOf_some hx; rw [hF.pneeds]; exact hg
  · rcases hc : ctxOf F.passes.val g with _ | x
    · exact hF.needs
    · obtain ⟨rfl, hs⟩ := ctxOf_some hc
      exact hF.pneed x hg hs

theorem raise_pass_arg_spec (P : program.Program S) (hpre : FactsPre P) (st : check.Raise) (t g : Usize)
    (F : check.Facts) (B : check.Bounds) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (hF : RaiseFacts P F B) (ht : t.val < P.terms.val.length) (hg : g.val < P.implicits.val.length)
    (d nm : Usize) (args provides : alloc.vec.Vec (Usize × Usize)) (callees : alloc.vec.Vec (program.CalleeLit S))
    (hte : P.terms.val[t.val] = .Apply d nm args provides callees) :
    ∃ st', check.raise_pass_arg st P t g B F.reaches R = ok st' ∧
      Mono P st st' ((F.reaches.pass_reach.val[g.val]!).val[t.val]! = true →
        ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) := by
  unfold check.raise_pass_arg
  have hgr : g.val < F.reaches.pass_reach.val.length := by rw [hF.preach]; exact hg
  have hgn : g.val < B.pass_needs.val.length := by rw [hF.pneeds]; exact hg
  simp only [vec_index _ _ hgr, bind_ok, is_empty_eq]
  by_cases he : (F.reaches.pass_reach.val[g.val]).val = []
  · refine ⟨st, by simp [he], mono_weaken (mono_refl hS) (fun _ h => ?_)⟩
    rw [get!_eq _ _ hgr, he] at h
    simp at h
  · obtain ⟨hl1, hl2⟩ := hF.preach1 g hg (by rw [get!_eq _ _ hgr]; exact he)
    rw [get!_eq _ _ hgr] at hl2
    rw [get!_eq _ _ hgn] at hl1
    have htr : t.val < (F.reaches.pass_reach.val[g.val]).val.length := by omega
    have hne : (F.reaches.pass_reach.val[g.val]).val.isEmpty = false := by
      cases h : (F.reaches.pass_reach.val[g.val]).val with
      | nil => exact absurd h he
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ite_false, vec_index _ _ htr, bind_ok]
    by_cases hr : (F.reaches.pass_reach.val[g.val]).val[t.val] = true
    · obtain ⟨hd, ha, -⟩ := hpre.applies t.val ht d nm args provides callees hte
      obtain ⟨y, hy, hym⟩ := raise_args_spec P st d (alloc.vec.Vec.deref args)
        (alloc.vec.Vec.deref B.pass_needs.val[g.val]) R hS hR hd
        (fun b hb => by
          have := ha b (by simpa using hb)
          exact ⟨this.1 hd, by simp; omega⟩)
      refine ⟨y, by simp [hr, vec_index _ _ ht, hte, vec_index _ _ hgn, hy], mono_weaken hym (fun q _ b hb => ?_)⟩
      rw [get!_eq _ _ hgn]
      simpa using q b (by simpa using hb)
    · simp only [hr, Bool.false_eq_true, ite_false]
      refine ⟨st, rfl, mono_weaken (mono_refl hS) (fun _ h => ?_)⟩
      rw [get!_eq _ _ hgr, get!_eq _ _ htr] at h
      exact absurd h hr

theorem raise_pass_args_spec (P : program.Program S) (hpre : FactsPre P) (st : check.Raise) (t : Usize)
    (F : check.Facts) (B : check.Bounds) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (hF : RaiseFacts P F B) (ht : t.val < P.terms.val.length)
    (d nm : Usize) (args provides : alloc.vec.Vec (Usize × Usize)) (callees : alloc.vec.Vec (program.CalleeLit S))
    (hte : P.terms.val[t.val] = .Apply d nm args provides callees) :
    ∃ st', check.raise_pass_args st P t B F.reaches R = ok st' ∧
      Mono P st st' (∀ (g : Usize), g.val < P.implicits.val.length →
        (F.reaches.pass_reach.val[g.val]!).val[t.val]! = true →
        ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) := by
  unfold check.raise_pass_args check.raise_pass_args_loop
  obtain ⟨st', hl, hi'⟩ := index_inv (fun p => check.raise_pass_args_loop.body P t B F.reaches R p.1 p.2)
    P.implicits.val.length id
    (fun k x => Mono P st x (∀ (g : Usize), g.val < k → (F.reaches.pass_reach.val[g.val]!).val[t.val]! = true →
        ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1))
    (by
      intro g x hg hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok g P.implicits.val.length hg (by scalar_tac)
      obtain ⟨y, hy, hym⟩ := raise_pass_arg_spec P hpre x t g F B R hx.1 hR hF ht hg d nm args provides callees hte
      refine ⟨y, nx, by simp [check.raise_pass_args_loop.body, hg, hy, hnx], hnxv, ?_⟩
      refine mono_weaken (mono_trans hx hym) (fun ⟨q1, q2⟩ g' hg' => ?_)
      by_cases hgg : g'.val < g.val
      · exact q1 g' hgg
      · have : g' = g := by scalar_tac
        subst this
        exact q2)
    (by
      intro g x hg
      have : ¬ (g.val < P.implicits.val.length) := by omega
      simp [check.raise_pass_args_loop.body, this])
    0#usize st ⟨hS, fun h => ⟨h, fun g hg => by simp at hg⟩⟩ (by simp)
  exact ⟨st', hl, mono_weaken hi' (fun q g hg => q g hg)⟩

theorem raise_all_spec (P : program.Program S) (hpre : FactsPre P) (F : check.Facts) (B : check.Bounds)
    (R : check.Ranks) (hR : Shape P R) (hF : RaiseFacts P F B) :
    ∃ st, check.raise_all P F B R = ok st ∧ Shape P st.next ∧ (st.failed = none → RaiseOK P F B R) := by
  unfold check.raise_all check.raise_all_loop0 check.raise_all_loop1 check.raise_all_loop2 check.raise_all_loop3
  obtain ⟨Z, hZ, hZs⟩ := zero_ranks_spec P
  have hbind : ∀ (bs : alloc.vec.Vec (Usize × Usize)), (∀ b ∈ bs.val, b.1.val < P.implicits.val.length ∧
      b.2.val < P.terms.val.length) → ∀ b ∈ (alloc.vec.Vec.deref bs).val, b.1.val < P.implicits.val.length ∧
      b.1.val < (alloc.vec.Vec.deref F.passes).val.length ∧
      (∀ g, ctxOf (alloc.vec.Vec.deref F.passes).val b.1 = some g →
        g.val < (alloc.vec.Vec.deref B.pass_needs).val.length) ∧
      b.2.val < (cN (alloc.vec.Vec.deref B.needs).val (alloc.vec.Vec.deref B.pass_needs).val
        (ctxOf (alloc.vec.Vec.deref F.passes).val b.1)).length := by
    intro bs hbs b hb
    have h := hbs b (by simpa using hb)
    obtain ⟨c1, c2⟩ := cN_len P F B hF b.1 h.1
    simp only [deref_val]
    exact ⟨h.1, by rw [hF.passes]; exact h.1, c1, by rw [c2]; exact h.2⟩
  -- definitions
  obtain ⟨st1, hl1, hi1⟩ := index_inv (fun p => check.raise_all_loop0.body P R (alloc.vec.Vec.deref F.passes)
      (alloc.vec.Vec.deref B.needs) (alloc.vec.Vec.deref B.pass_needs) p.1 p.2)
    P.defs.val.length (fun st => (P.terms, P.defs, P.implicits, P.binders, P.names, P.families, st))
    (fun k x => Mono P ⟨Z, none⟩ x (∀ (d : Usize) (hd' : d.val < k) (hd : d.val < P.defs.val.length),
      (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].params.val.length),
        ParamRaisedM P B.needs.val R d i P.defs.val[d.val].params.val[i.val]) ∧
      (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].results.val.length),
        (B.needs.val[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i) ∧
      (∀ b ∈ P.defs.val[d.val].providers.val,
        ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤ ri R b.1)))
    (by
      intro d x hd hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok d P.defs.val.length hd (by scalar_tac)
      obtain ⟨y, hy, hym⟩ := raise_params_spec P hpre x d (alloc.vec.Vec.deref B.needs) R hx.1 hR hd
        (fun pd hpd => by
          have := hpre.params d.val hd pd hpd
          exact ⟨fun a ha => by have := this.1 a ha; simp [hF.needs]; omega,
            fun pr hpr a ha => by have := this.2 pr hpr a ha; simp [hF.needs]; omega⟩)
        (fun pd hpd a ha => by have := hpre.origins d.val hd pd hpd a ha; simp [hF.needs]; omega)
      obtain ⟨z, hz, hzm⟩ := raise_results_spec P y d (alloc.vec.Vec.deref B.needs) R hym.1 hR hd
        (fun rd hrd => by have := hpre.results d.val hd rd hrd; simp [hF.needs]; omega)
      obtain ⟨w, hw, hwm⟩ := raise_bindings_spec P z (alloc.vec.Vec.deref P.defs.val[d.val].providers)
        (alloc.vec.Vec.deref F.passes) (alloc.vec.Vec.deref B.needs) (alloc.vec.Vec.deref B.pass_needs) R hzm.1 hR
        (hbind P.defs.val[d.val].providers (fun b hb => hpre.providers d.val hd b hb))
      refine ⟨w, nx, by simp [check.raise_all_loop0.body, hd, hy, hz, vec_index _ _ hd, hw, hnx], hnxv, ?_⟩
      have hall := mono_trans hx (mono_trans hym (mono_trans hzm hwm))
      refine mono_weaken hall (fun ⟨q0, q1, q2, q3⟩ d' hd1 hd2 => ?_)
      by_cases hdd : d'.val < d.val
      · exact q0 d' hdd hd2
      · have : d' = d := by scalar_tac
        subst this
        exact ⟨fun i hi => by simpa using q1 i hi, fun i hi => by simpa using q2 i hi,
          fun b hb => by simpa using q3 b (by simpa using hb)⟩)
    (by
      intro d x hd
      have : ¬ (d.val < P.defs.val.length) := by omega
      simp [check.raise_all_loop0.body, this])
    0#usize ⟨Z, none⟩ ⟨hZs, fun h => ⟨h, fun d hd => by simp at hd⟩⟩ (by simp)
  -- families
  have hP : (⟨P.terms, P.defs, P.implicits, P.binders, P.names, P.families⟩ : program.Program S) = P := rfl
  obtain ⟨st1f, hl1f, hi1f⟩ := index_inv (fun p => check.raise_all_loop1.body P.terms P.defs P.implicits
      P.binders P.names P.families R (alloc.vec.Vec.deref B.needs) p.1 p.2)
    P.families.val.length id
    (fun k x => Mono P st1 x (∀ (f : Usize) (hf' : f.val < k) (hf : f.val < P.families.val.length) (u a : Usize),
      P.families.val[f.val].units.val[u.val]? = some (.Term a) → (B.needs.val[a.val]!).val ≤ rs R f u))
    (by
      intro f x hf hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok f P.families.val.length hf (by scalar_tac)
      obtain ⟨y, hy, hym⟩ := raise_family_spec P x f (alloc.vec.Vec.deref B.needs) R hx.1 hR hf
        (fun u a hua => by have := (hpre.families f.val hf).2 u a hua; simp [hF.needs]; omega)
      refine ⟨y, nx, by simp [check.raise_all_loop1.body, hf, hP, hy, hnx], hnxv, ?_⟩
      refine mono_weaken (mono_trans hx hym) (fun ⟨q1, q2⟩ f' hf1 hf2 u a hua => ?_)
      by_cases hff : f'.val < f.val
      · exact q1 f' hff hf2 u a hua
      · have : f' = f := by scalar_tac
        subst this
        simpa using q2 u a hua)
    (by
      intro f x hf
      have : ¬ (f.val < P.families.val.length) := by omega
      simp [check.raise_all_loop1.body, this])
    0#usize st1 ⟨hi1.1, fun h => ⟨h, fun f hf => by simp at hf⟩⟩ (by simp)
  -- implicits
  obtain ⟨st2, hl2, hi2⟩ := index_inv (fun p => check.raise_all_loop2.body P.implicits R
      (alloc.vec.Vec.deref B.needs) p.1 p.2)
    P.implicits.val.length id
    (fun k x => Mono P st1f x (∀ (g : Usize) (hg' : g.val < k) (hg : g.val < P.implicits.val.length) a,
      P.implicits.val[g.val].root = .Global a → (B.needs.val[a.val]!).val ≤ ri R g))
    (by
      intro g x hg hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok g P.implicits.val.length hg (by scalar_tac)
      generalize hie : P.implicits.val[g.val] = ig
      have hidx : alloc.vec.Vec.index_usize P.implicits g = ok ig := by rw [vec_index_usize _ _ hg, hie]
      have fin : ∀ y, Mono P x y (∀ a, ig.root = .Global a → (B.needs.val[a.val]!).val ≤ ri R g) →
          Mono P st1f y (∀ (g' : Usize) (hg' : g'.val < g.val + 1) (hg2 : g'.val < P.implicits.val.length) a,
            P.implicits.val[g'.val].root = .Global a → (B.needs.val[a.val]!).val ≤ ri R g') := by
        intro y hy
        refine mono_weaken (mono_trans hx hy) (fun ⟨q1, q2⟩ g' hg1 hg2 a ha => ?_)
        by_cases hgg : g'.val < g.val
        · exact q1 g' hgg hg2 a ha
        · have : g' = g := by scalar_tac
          subst this
          rw [hie] at ha
          exact q2 a ha
      rcases hr : ig.root with _ | _ | a
      · exact ⟨x, nx, by simp [check.raise_all_loop2.body, hg, hidx, hr, hnx], hnxv,
          fin x ⟨hx.1, fun h => ⟨h, fun a h => by rw [hr] at h; cases h⟩⟩⟩
      · exact ⟨x, nx, by simp [check.raise_all_loop2.body, hg, hidx, hr, hnx], hnxv,
          fin x ⟨hx.1, fun h => ⟨h, fun a h => by rw [hr] at h; cases h⟩⟩⟩
      · have hal : a.val < B.needs.val.length := by
          rw [hF.needs]; exact hpre.globals g.val hg a (by rw [hie, hr])
        obtain ⟨y, hy, hy1, hy2⟩ := raise_implicit_ok P x g B.needs.val[a.val] R hx.1 hR hg
        exact ⟨y, nx, by simp [check.raise_all_loop2.body, hg, hidx, hr, slice_index (alloc.vec.Vec.deref B.needs) a (by simpa using hal), hy,
          hnx], hnxv, fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' h' => by
            rw [hr] at h'; cases h'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩)
    (by
      intro g x hg
      have : ¬ (g.val < P.implicits.val.length) := by omega
      simp [check.raise_all_loop2.body, this])
    0#usize st1f ⟨hi1f.1, fun h => ⟨h, fun g hg => by simp at hg⟩⟩ (by simp)
  -- terms
  obtain ⟨st3, hl3, hi3⟩ := index_inv_const (fun p => check.raise_all_loop3.body P.terms P.defs P.implicits
      P.binders P.names P.families B.needs B.pass_needs R (alloc.vec.Vec.deref F.passes) (alloc.vec.Vec.deref B.needs)
      (alloc.vec.Vec.deref B.pass_needs) p.1 p.2.1 p.2.2)
    P.terms.val.length id F.reaches
    (fun k (x : check.Raise) => Mono P st2 x
      (∀ t (ht' : t < k) (ht : t < P.terms.val.length) d nm args provides callees,
        P.terms.val[t] = .Apply d nm args provides callees →
        (F.reaches.reach.val[t]! = true → ∀ b ∈ args.val, (B.needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
        (∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val[t]! = true →
          ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) ∧
        ∀ b ∈ provides.val, ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤ ri R b.1))
    (by
      intro t x ht hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok t P.terms.val.length ht (by scalar_tac)
      have fin : ∀ y, Mono P x y (∀ d nm args provides callees, P.terms.val[t.val] = .Apply d nm args provides callees →
          (F.reaches.reach.val[t.val]! = true → ∀ b ∈ args.val, (B.needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
          (∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val[t.val]! = true →
            ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) ∧
          ∀ b ∈ provides.val, ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤
            ri R b.1) →
          Mono P st2 y (∀ t' (ht' : t' < t.val + 1) (ht : t' < P.terms.val.length) d nm args provides callees,
            P.terms.val[t'] = .Apply d nm args provides callees →
            (F.reaches.reach.val[t']! = true → ∀ b ∈ args.val, (B.needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
            (∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val[t']! = true →
              ∀ b ∈ args.val, ((B.pass_needs.val[g.val]!).val[b.2.val]!).val ≤ rp R d b.1) ∧
            ∀ b ∈ provides.val, ((cN B.needs.val B.pass_needs.val (ctxOf F.passes.val b.1))[b.2.val]!).val ≤
              ri R b.1) := by
        intro y hy
        refine mono_weaken (mono_trans hx hy) (fun ⟨q1, q2⟩ t' ht1 ht2 => ?_)
        by_cases htk : t' < t.val
        · exact q1 t' htk ht2
        · have : t' = t.val := by omega
          subst this
          exact q2
      simp only [check.raise_all_loop3.body]
      have hlt' : t < alloc.vec.Vec.len P.terms := by scalar_tac
      simp only [hlt', ↓reduceIte]
      simp only [vec_index _ _ ht, bind_ok]
      rcases hte : P.terms.val[t.val] with _ | _ | _ | _ | _ | _ | _ | ⟨d, nm, args, provides, callees⟩
      all_goals try
        (refine ⟨x, nx, ?_, hnxv, fin x ⟨hx.1, fun h => ⟨h, ?_⟩⟩⟩
         · simp [hnx]
         · intro d nm args provides callees he; have := he.symm.trans hte; cases this)
      obtain ⟨hd, ha, hp⟩ := hpre.applies t.val ht d nm args provides callees hte
      have htr : t.val < F.reaches.reach.val.length := by rw [hF.reach]; exact ht
      -- the strict arguments
      have hstrict : ∃ y, (if F.reaches.reach.val[t.val] = true then
            check.raise_args x d (alloc.vec.Vec.deref args) (alloc.vec.Vec.deref B.needs) R else ok x) = ok y ∧
          Mono P x y (F.reaches.reach.val[t.val]! = true → ∀ b ∈ args.val, (B.needs.val[b.2.val]!).val ≤ rp R d b.1) := by
        by_cases hr : F.reaches.reach.val[t.val] = true
        · obtain ⟨y, hy, hym⟩ := raise_args_spec P x d (alloc.vec.Vec.deref args) (alloc.vec.Vec.deref B.needs) R
            hx.1 hR hd (fun b hb => by
              have := ha b (by simpa using hb)
              exact ⟨this.1 hd, by simp [hF.needs]; omega⟩)
          exact ⟨y, by simp [hr, hy], mono_weaken hym (fun q _ b hb => by simpa using q b (by simpa using hb))⟩
        · refine ⟨x, by simp [hr], mono_weaken (mono_refl hx.1) (fun _ h => ?_)⟩
          rw [get!_eq _ _ htr] at h
          exact absurd h hr
      obtain ⟨y, hy, hym⟩ := hstrict
      obtain ⟨z, hz, hzm⟩ := raise_pass_args_spec P hpre y t F B R hym.1 hR hF ht d nm args provides callees hte
      obtain ⟨w, hw, hwm⟩ := raise_bindings_spec P z (alloc.vec.Vec.deref provides)
        (alloc.vec.Vec.deref F.passes) (alloc.vec.Vec.deref B.needs) (alloc.vec.Vec.deref B.pass_needs) R hzm.1 hR
        (hbind provides (fun b hb => by have := hp b hb; exact ⟨this.1, by omega⟩))
      refine ⟨w, nx, ?_, hnxv, fin w (mono_weaken (mono_trans hym (mono_trans hzm hwm))
        (fun ⟨q1, q2, q3⟩ d' nm' args' provides' callees' he => ?_))⟩
      · simp only [vec_index _ _ htr, bind_ok, hy, hz, hw, hnx]
        rfl
      · have he' := he.symm.trans hte
        simp only [program.Term.Apply.injEq] at he'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he'
        exact ⟨q1, q2, fun b hb => by simpa using q3 b (by simpa using hb)⟩)
    (by
      intro t x ht
      have : ¬ (t.val < P.terms.val.length) := by omega
      simp [check.raise_all_loop3.body, this])
    0#usize st2 ⟨hi2.1, fun h => ⟨h, fun t ht => by simp at ht⟩⟩ (by simp)
  refine ⟨st3, ?_, hi3.1, fun h => ?_⟩
  · simp only [hZ, bind_ok, hl1]
    change (do
      let st1'' ← loop (fun x => check.raise_all_loop1.body P.terms P.defs P.implicits P.binders P.names P.families
        R (alloc.vec.Vec.deref B.needs) x.1 x.2) (st1, 0#usize)
      let st1' ← loop (fun x => check.raise_all_loop2.body P.implicits R (alloc.vec.Vec.deref B.needs) x.1 x.2)
        (st1'', 0#usize)
      loop (fun x => check.raise_all_loop3.body P.terms P.defs P.implicits P.binders P.names P.families B.needs
        B.pass_needs R (alloc.vec.Vec.deref F.passes) (alloc.vec.Vec.deref B.needs) (alloc.vec.Vec.deref B.pass_needs)
        x.1 x.2.1 x.2.2) (F.reaches, st1', 0#usize)) = ok st3
    rw [hl1f]
    simp only [id, bind_ok]
    rw [hl2]
    simp only [id, bind_ok]
    exact hl3
  · obtain ⟨h2, q3⟩ := hi3.2 h
    obtain ⟨h1f, q2⟩ := hi2.2 h2
    obtain ⟨h1, q1f⟩ := hi1f.2 h1f
    obtain ⟨-, q1⟩ := hi1.2 h1
    exact ⟨fun d hd i hi => (q1 d hd hd).1 i hi, fun f hf u a hua => q1f f hf hf u a hua,
      fun d hd i hi => (q1 d hd hd).2.1 i hi,
      fun d hd => (q1 d hd hd).2.2, fun g hg a ha => q2 g hg hg a ha,
      fun t ht => q3 t ht ht⟩

/-- What the bounds pass establishes: the strict bounds, and the bounds of every
pass-through global's context, read at the strict bounds of lists. -/
structure BoundsOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (F : check.Facts) (R : check.Ranks) (B : check.Bounds) : Prop where
  needs : NeedsOK P syns lists F.passes.val R none B.needs.val B.needs.val
  pneeds : B.pass_needs.val.length = P.implicits.val.length
  pnone : ∀ (g : Usize), g.val < P.implicits.val.length → F.passes.val[g.val]! = none →
    (B.pass_needs.val[g.val]!).val = []
  psome : ∀ (g : Usize), g.val < P.implicits.val.length → (F.passes.val[g.val]!).isSome = true →
    NeedsOK P syns lists F.passes.val R (some g) (B.pass_needs.val[g.val]!).val B.needs.val

theorem bounds_of_spec (P : program.Program S) (F : check.Facts) (syns : List check.Syn)
    (lists : List (Option Usize)) (R : check.Ranks) (hR : Shape P R) (hF : FactsN P syns lists F)
    (hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j]) :
    ∃ x, check.bounds_of P F R = ok x ∧ ∀ B, x = .Ok B → BoundsOK P syns lists F R B := by
  unfold check.bounds_of check.bounds_of_loop
  obtain ⟨x, hx, hxi⟩ := needs_of_spec P F none (alloc.vec.Vec.deref (alloc.vec.Vec.new Usize)) syns lists R hR hF
    (fun h => absurd rfl h) hk hv
  cases x with
  | Err e => exact ⟨.Err e, by simp [hx], fun B h => by cases h⟩
  | Ok needs =>
    have hn := hxi needs rfl
    have hnl : P.terms.val.length ≤ (alloc.vec.Vec.deref needs).val.length := by simp [hn.1]
    obtain ⟨r, hl, hr⟩ := index_result (fun p => check.bounds_of_loop.body P F R needs p.1 p.2)
      P.implicits.val.length id
      (fun i (out : alloc.vec.Vec (alloc.vec.Vec Usize)) => out.val.length = i ∧
        (∀ (g : Usize), g.val < i → F.passes.val[g.val]! = none → (out.val[g.val]!).val = []) ∧
        ∀ (g : Usize), g.val < i → (F.passes.val[g.val]!).isSome = true →
          NeedsOK P syns lists F.passes.val R (some g) (out.val[g.val]!).val needs.val)
      (by
        intro i out hi ⟨h1, h2, h3⟩
        obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
        have hip : i.val < F.passes.val.length := by rw [hF.passes]; exact hi
        have hmax : out.val.length < Usize.max := by have := P.implicits.property; omega
        have fin : ∀ v : alloc.vec.Vec Usize, (F.passes.val[i.val]! = none → v.val = []) →
            ((F.passes.val[i.val]!).isSome = true → NeedsOK P syns lists F.passes.val R (some i) v.val needs.val) →
            ∃ w, alloc.vec.Vec.push out v = ok w ∧ w.val.length = i.val + 1 ∧
              (∀ (g : Usize), g.val < i.val + 1 → F.passes.val[g.val]! = none → (w.val[g.val]!).val = []) ∧
              ∀ (g : Usize), g.val < i.val + 1 → (F.passes.val[g.val]!).isSome = true →
                NeedsOK P syns lists F.passes.val R (some g) (w.val[g.val]!).val needs.val := by
          intro v hv1 hv2
          obtain ⟨w, hw, hwv⟩ := push_eq out v hmax
          refine ⟨w, hw, by simp [hwv, h1], fun g hg hn' => ?_, fun g hg hs => ?_⟩
          · rw [hwv]
            by_cases hgi : g.val < i.val
            · rw [get_append_lt _ _ _ (by omega)]; exact h2 g hgi hn'
            · have : g = i := (usize_eq_iff _ _).2 (by omega)
              subst this
              rw [get_len_append _ _ _ h1]; exact hv1 hn'
          · rw [hwv]
            by_cases hgi : g.val < i.val
            · rw [get_append_lt _ _ _ (by omega)]; exact h3 g hgi hs
            · have : g = i := (usize_eq_iff _ _).2 (by omega)
              subst this
              rw [get_len_append _ _ _ h1]; exact hv2 hs
        rcases hpi : F.passes.val[i.val] with _ | rd
        · obtain ⟨w, hw, hw1, hw2, hw3⟩ := fin (alloc.vec.Vec.new Usize) (fun _ => rfl)
            (fun h => by simp [get!_eq _ _ hip, hpi] at h)
          exact ⟨.Ok w, nx, by simp [check.bounds_of_loop.body, hi, check.pass_needs_step,
            vec_index _ _ hip, hpi, hw, hnx], hnxv, fun a h => by cases h; exact ⟨hw1, hw2, hw3⟩⟩
        · obtain ⟨y, hy, hyi⟩ := needs_of_spec P F (some i) (alloc.vec.Vec.deref needs) syns lists R hR hF
            (fun _ => hnl) hk hv
          cases y with
          | Err e =>
            exact ⟨.Err e, nx, by simp [check.bounds_of_loop.body, hi, check.pass_needs_step,
              vec_index _ _ hip, hpi, hy, hnx], hnxv, fun a h => by cases h⟩
          | Ok v =>
            obtain ⟨w, hw, hw1, hw2, hw3⟩ := fin v (fun h => by simp [get!_eq _ _ hip, hpi] at h)
              (fun _ => by simpa using hyi v rfl)
            exact ⟨.Ok w, nx, by simp [check.bounds_of_loop.body, hi, check.pass_needs_step,
              vec_index _ _ hip, hpi, hy, hw, hnx], hnxv, fun a h => by cases h; exact ⟨hw1, hw2, hw3⟩⟩)
      (by
        intro i e hi
        obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
        exact ⟨e, nx, by simp [check.bounds_of_loop.body, hi, check.pass_needs_step, hnx], hnxv⟩)
      (by
        intro i st hi
        have : ¬ (i.val < P.implicits.val.length) := by omega
        simp [check.bounds_of_loop.body, this])
      (alloc.vec.Vec.new _) ⟨by simp, fun g hg => by simp at hg, fun g hg => by simp at hg⟩
    cases r with
    | Err e => exact ⟨.Err e, by simp [hx, hl], fun B h => by cases h⟩
    | Ok pn =>
      refine ⟨.Ok ⟨needs, pn⟩, by simp [hx, hl], fun B h => ?_⟩
      cases h
      obtain ⟨h1, h2, h3⟩ := hr pn rfl
      exact ⟨hn, h1, h2, h3⟩

/-- What ranking establishes: bounds and ranks with every constraint of `Bnd`. -/
def RankedOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (F : check.Facts) (B : check.Bounds) (R : check.Ranks) : Prop :=
  Shape P R ∧ BoundsOK P syns lists F R B ∧ RaiseOK P F B R

/-- The facts `raise_all` reads, which the facts passes establish. -/
structure FactsR (P : program.Program S) (F : check.Facts) : Prop where
  passes : F.passes.val.length = P.implicits.val.length
  reach : F.reaches.reach.val.length = P.terms.val.length
  preach : F.reaches.pass_reach.val.length = P.implicits.val.length
  preach1 : ∀ (g : Usize), g.val < P.implicits.val.length → (F.reaches.pass_reach.val[g.val]!).val ≠ [] →
    (F.passes.val[g.val]!).isSome = true ∧ (F.reaches.pass_reach.val[g.val]!).val.length = P.terms.val.length

theorem raise_facts (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (F : check.Facts) (R : check.Ranks) (B : check.Bounds) (hF : FactsR P F) (hB : BoundsOK P syns lists F R B) :
    RaiseFacts P F B :=
  ⟨hF.passes, hB.needs.1, hB.pneeds, fun g hg hs => (hB.psome g hg hs).1, hF.reach, hF.preach,
    fun g hg hne => ⟨(hB.psome g hg (hF.preach1 g hg hne).1).1, (hF.preach1 g hg hne).2⟩⟩

/-- Ranking so far: ranks of the right shape to try, or an outcome that, if accepted,
is ranked. -/
def RankingOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (F : check.Facts) : check.Ranking → Prop
  | .Trying R => Shape P R
  | .Done o => ∀ B R, o = .Ok (B, R) → RankedOK P syns lists F B R

theorem rank_step_spec (P : program.Program S) (hpre : FactsPre P) (F : check.Facts) (syns : List check.Syn)
    (lists : List (Option Usize)) (hF : FactsN P syns lists F) (hFR : FactsR P F)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j])
    (st : check.Ranking) (hst : RankingOK P syns lists F st) :
    ∃ st', check.rank_step st P F = ok st' ∧ RankingOK P syns lists F st' := by
  unfold check.rank_step
  cases st with
  | Done o => exact ⟨_, rfl, hst⟩
  | Trying R =>
    obtain ⟨r, hr, hri⟩ := bounds_of_spec P F syns lists R hst hF hpre.kids hv
    cases r with
    | Err e => exact ⟨.Done (.Err e), by simp [hr], fun B R (h : core.result.Result.Err e = _) => by cases h⟩
    | Ok B =>
      have hB := hri B rfl
      obtain ⟨st', hs, hs1, hs2⟩ := raise_all_spec P hpre F B R hst (raise_facts P syns lists F R B hFR hB)
      rcases hf : st'.failed with _ | site
      · refine ⟨.Done (.Ok (B, R)), by simp [hr, hs, hf], fun B' R' h => ?_⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hst, hB, hs2 hf⟩
      · exact ⟨.Trying st'.next, by simp [hr, hs, hf], hs1⟩

theorem add_or_max_ok (a b : Usize) : ∃ c, check.add_or_max a b = ok c := by
  unfold check.add_or_max
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok core.num.Usize.MAX b (by simp; scalar_tac)
  simp only [hi, bind_ok]
  split
  · obtain ⟨z, hz, -⟩ := usize_add_ok a b (by simp at hiv; scalar_tac)
    exact ⟨z, hz⟩
  · exact ⟨_, rfl⟩

/-- What `check.add_or_max` returns. -/
noncomputable def addOrMaxV (a b : Usize) : Usize := Classical.choose (add_or_max_ok a b)

theorem add_or_max_eq (a b : Usize) : check.add_or_max a b = ok (addOrMaxV a b) :=
  Classical.choose_spec (add_or_max_ok a b)

/-- The number of passes `check.rank` takes: the checker returns on every program. -/
theorem member_count_ok (P : program.Program S) : ∃ n, check.member_count P = ok n := by
  unfold check.member_count check.member_count_loop0 check.member_count_loop1
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨n1, hl1, -⟩ := slice_inv (fun p => check.member_count_loop0.body p.1 p.2)
    (alloc.vec.Vec.deref P.defs) id (fun _ _ => True)
    (fun k n hk _ => ⟨_, by simp [check.member_count_loop0.body, next_lt _ k hk, add_or_max_eq]; rfl, trivial⟩)
    (by intro k n hk; simp [check.member_count_loop0.body, next_ge _ k hk])
    0 (alloc.vec.Vec.len P.implicits) trivial (Nat.zero_le _)
  obtain ⟨n2, hl2, -⟩ := slice_inv (fun p => check.member_count_loop1.body p.1 p.2)
    (alloc.vec.Vec.deref P.families) id (fun _ _ => True)
    (fun k n hk _ => ⟨_, by simp [check.member_count_loop1.body, next_lt _ k hk, add_or_max_eq]; rfl, trivial⟩)
    (by intro k n hk; simp [check.member_count_loop1.body, next_ge _ k hk])
    0 n1 trivial (Nat.zero_le _)
  exact ⟨n2, by simp only [id] at hl1 hl2; rw [hl1]; simp only [bind_ok]; exact hl2⟩

theorem rank_spec (P : program.Program S) (hpre : FactsPre P) (F : check.Facts) (syns : List check.Syn)
    (lists : List (Option Usize)) (hF : FactsN P syns lists F) (hFR : FactsR P F)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j]) :
    ∃ r, check.rank P F = ok r ∧ ∀ B R, r = .Ok (B, R) → RankedOK P syns lists F B R := by
  unfold check.rank check.rank_loop
  obtain ⟨Z, hZ, hZs⟩ := zero_ranks_spec P
  obtain ⟨M, hM⟩ := member_count_ok P
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.rank_loop.body P F M p.1 p.2) M.val id
    (fun _ st => RankingOK P syns lists F st)
    (by
      intro i st hi hst
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i M.val hi (by scalar_tac)
      obtain ⟨st', hs, hs'⟩ := rank_step_spec P hpre F syns lists hF hFR hv st hst
      have hlt : i < M := hi
      exact ⟨st', nx, by simp [check.rank_loop.body, hlt, hs, hnx], hnxv, hs'⟩)
    (by
      intro i st hi
      have : ¬ (i < M) := by scalar_tac
      simp [check.rank_loop.body, this])
    0#usize (.Trying Z) hZs (by simp)
  simp only [id] at hl
  cases st with
  | Done o => exact ⟨o, by simp [hZ, hM, hl], hi⟩
  | Trying R =>
    obtain ⟨r, hr, hri⟩ := bounds_of_spec P F syns lists R hi hF hpre.kids hv
    cases r with
    | Err e => exact ⟨_, by simp [hZ, hM, hl, hr]; rfl, fun B R h => by cases h⟩
    | Ok B =>
      have hB := hri B rfl
      obtain ⟨st', hs, hs1, hs2⟩ := raise_all_spec P hpre F B R hi (raise_facts P syns lists F R B hFR hB)
      rcases hf : st'.failed with _ | site
      · exact ⟨_, by simp [hZ, hM, hl, hr, hs, hf]; rfl, fun B' R' h => by
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hi, hB, hs2 hf⟩⟩
      · exact ⟨_, by simp [hZ, hM, hl, hr, hs, hf]; rfl, fun B R h => by simp at h⟩

end LemmaVerified
