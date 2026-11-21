import LemmaVerified.CheckerNeeds

/-!
# Proof 2: ranks

`check.raise_all` raises a copy of the ranks to the bounds of the terms that bind each
member and records the first member whose current rank is below such a bound. When it
records none, the current ranks cover every binding (`RaiseOK`). `check.rank` repeats
until then, or rejects the program.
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
  refine ⟨by simp [hS.params], hS.results, hS.implicits, fun k h h' => ?_, hS.result⟩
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
  refine ⟨hS.params, by simp [hS.results], hS.implicits, hS.param, fun k h h' => ?_⟩
  simp only [set_val] at h ⊢
  by_cases hk : k = d.val
  · subst hk
    simp only [List.getElem_set_self, set_val, List.length_set]
    exact hS.result _ hd h'
  · rw [List.getElem_set_ne (Ne.symm hk)]
    exact hS.result k (by simpa using h) h'

theorem shape_set_implicit (P : program.Program S) (R : check.Ranks) (hS : Shape P R) (g x : Usize) :
    Shape P { R with implicits := Aeneas.Std.alloc.vec.Vec.set R.implicits g x } :=
  ⟨hS.params, hS.results, by simp [hS.implicits], hS.param, hS.result⟩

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

theorem zeros_spec (n : Usize) : ∃ v, check.zeros n = ok v ∧ v.val.length = n.val := by
  unfold check.zeros alloc.vec.from_elem
  refine ⟨_, by simp [list_clone_eq clone_usize_lawful]; rfl, ?_⟩
  simp

theorem zero_ranks_spec (P : program.Program S) : ∃ R, check.zero_ranks P = ok R ∧ Shape P R := by
  unfold check.zero_ranks check.zero_ranks_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.zero_ranks_loop.body p.1 p.2.1 p.2.2)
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
      refine ⟨(p1, p2), by simp [check.zero_ranks_loop.body, next_lt _ k hk, hz1, hz2, hp1, hp2], ?_⟩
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
      simp [check.zero_ranks_loop.body, next_ge _ k hk])
    0 (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ⟨by simp, by simp, fun m h => by simp at h⟩ (Nat.zero_le _)
  obtain ⟨z, hz, hzl⟩ := zeros_spec (alloc.vec.Vec.len P.implicits)
  obtain ⟨h1, h2, h3⟩ := hi
  rcases st with ⟨ps, rs⟩
  refine ⟨⟨ps, rs, z⟩, by simp [hl, hz], ⟨by simpa using h1, by simpa using h2, by simpa using hzl,
    fun m hm hm' => (h3 m hm (by simp at h1 h2 ⊢; omega) hm').1,
    fun m hm hm' => (h3 m (by simp at h1 h2 ⊢; omega) hm hm').2⟩⟩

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

theorem raise_params_spec (P : program.Program S) (st : check.Raise) (d : Usize) (needs : Slice Usize)
    (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R) (hd : d.val < P.defs.val.length)
    (ha : ∀ pd ∈ P.defs.val[d.val].params.val, (∀ a, pd.default = some a → a.val < needs.val.length) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < needs.val.length) :
    ∃ st', check.raise_params st P d needs R = ok st' ∧
      Mono P st st' (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].params.val.length),
        ParamRaised needs.val R d i P.defs.val[d.val].params.val[i.val]) := by
  unfold check.raise_params check.raise_params_loop
  obtain ⟨st', hl, hi'⟩ := index_inv (fun p => check.raise_params_loop.body P d needs R p.1 p.2)
    P.defs.val[d.val].params.val.length id
    (fun k x => Mono P st x (∀ (i : Usize) (hi : i.val < k) (hi' : i.val < P.defs.val[d.val].params.val.length),
        ParamRaised needs.val R d i P.defs.val[d.val].params.val[i.val]))
    (by
      intro i x hi ⟨hx1, hx2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.defs.val[d.val].params.val.length hi (by scalar_tac)
      have hpd := ha _ (List.getElem_mem hi)
      generalize hpe : P.defs.val[d.val].params.val[i.val] = pd at hpd
      have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].params i = ok pd := by
        rw [vec_index_usize _ _ hi, hpe]
      have fin : ∀ y z, Mono P x y (∀ a, pd.default = some a → (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P y z (∀ pr ∈ (alloc.vec.Vec.deref pd.preds).val, ∀ a ∈ predTerms pr,
            (needs.val[a.val]!).val ≤ rp R d i) →
          Mono P st z (∀ (i' : Usize) (hi1 : i'.val < i.val + 1)
            (hi2 : i'.val < P.defs.val[d.val].params.val.length),
            ParamRaised needs.val R d i' P.defs.val[d.val].params.val[i'.val]) := by
        intro y z hym hzm
        have hall := mono_trans ⟨hx1, hx2⟩ (mono_trans hym hzm)
        refine mono_weaken hall (fun ⟨q1, q2, q3⟩ i' hi1 hi2 => ?_)
        by_cases hii : i'.val < i.val
        · exact q1 i' hii hi2
        · have : i' = i := by scalar_tac
          subst this
          rw [hpe]
          exact ⟨q2, fun pr hpr => q3 pr (by simpa using hpr)⟩
      rcases hdf : pd.default with _ | a
      · obtain ⟨z, hz, hzm⟩ := raise_preds_spec P x d i (alloc.vec.Vec.deref pd.preds) needs R hx1 hR hd hi
          (fun pr hpr a ha' => hpd.2 pr (by simpa using hpr) a ha')
        refine ⟨z, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf, hz, hnx],
          hnxv, fin x z ⟨hx1, fun h => ⟨h, fun a h => by rw [hdf] at h; cases h⟩⟩ hzm⟩
      · have hal := hpd.1 a hdf
        obtain ⟨y, hy, hy1, hy2⟩ := raise_param_ok P x d i needs.val[a.val] R hx1 hR hd hi
        obtain ⟨z, hz, hzm⟩ := raise_preds_spec P y d i (alloc.vec.Vec.deref pd.preds) needs R hy1 hR hd hi
          (fun pr hpr a ha' => hpd.2 pr (by simpa using hpr) a ha')
        refine ⟨z, nx, by simp [check.raise_params_loop.body, vec_index_usize _ _ hd, hi, hidx, hdf,
          slice_index needs _ hal, hy, hz, hnx], hnxv, fin y z ⟨hy1, fun h => ⟨(hy2 h).1, fun a' h' => by
            rw [hdf] at h'; cases h'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩ hzm⟩)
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

theorem raise_bindings_spec (P : program.Program S) (st : check.Raise) (bs : Slice (Usize × Usize))
    (needs : Slice Usize) (R : check.Ranks) (hS : Shape P st.next) (hR : Shape P R)
    (ha : ∀ b ∈ bs.val, b.1.val < P.implicits.val.length ∧ b.2.val < needs.val.length) :
    ∃ st', check.raise_bindings st bs needs R = ok st' ∧
      Mono P st st' (∀ b ∈ bs.val, (needs.val[b.2.val]!).val ≤ ri R b.1) := by
  unfold check.raise_bindings check.raise_bindings_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hl, hi'⟩ := slice_inv (fun p => check.raise_bindings_loop.body needs R p.1 p.2) bs id
    (fun k x => Mono P st x (∀ b ∈ bs.val.take k, (needs.val[b.2.val]!).val ≤ ri R b.1))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hb := ha _ (List.getElem_mem hk)
      simp only [check.raise_bindings_loop.body, next_lt bs k hk, bind_ok]
      rcases hbe : bs.val[k] with ⟨g, a⟩
      rw [hbe] at hb
      obtain ⟨y, hy, hy1, hy2⟩ := raise_implicit_ok P x g needs.val[a.val] R hx1 hR hb.1
      refine ⟨y, by simp [slice_index needs _ hb.2, hy], hy1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun b hbm => ?_⟩
      rcases (mem_take_succ bs.val k hk b).1 hbm with hbm | rfl
      · exact h4 b hbm
      · rw [hbe, get!_eq _ _ hb.2]; exact h2)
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

/-- The indices `raise_all` reads, which the term and member passes establish. -/
structure RaisePre (P : program.Program S) (n : Nat) : Prop where
  params : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val,
    (∀ a, pd.default = some a → a.val < n) ∧ ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < n
  results : ∀ d (hd : d < P.defs.val.length), ∀ rd ∈ P.defs.val[d].results.val, rd.body.val < n
  providers : ∀ d (hd : d < P.defs.val.length), ∀ pv ∈ P.defs.val[d].providers.val,
    pv.1.val < P.implicits.val.length ∧ pv.2.val < n
  globals : ∀ g (hg : g < P.implicits.val.length) a, P.implicits.val[g].root = .Global a → a.val < n
  applies : ∀ t (ht : t < P.terms.val.length) d nm args provides,
    P.terms.val[t] = .Apply d nm args provides → d.val < P.defs.val.length ∧
      (∀ b ∈ args.val, ∀ (hd : d.val < P.defs.val.length), b.1.val < P.defs.val[d.val].params.val.length ∧
        b.2.val < n) ∧ ∀ b ∈ provides.val, b.1.val < P.implicits.val.length ∧ b.2.val < n

/-- Every binding of a member is below its rank. -/
structure RaiseOK (P : program.Program S) (needs : List Usize) (R : check.Ranks) : Prop where
  params : ∀ (d : Usize) (hd : d.val < P.defs.val.length) (i : Usize)
    (hi : i.val < P.defs.val[d.val].params.val.length),
    ParamRaised needs R d i P.defs.val[d.val].params.val[i.val]
  results : ∀ (d : Usize) (hd : d.val < P.defs.val.length) (i : Usize)
    (hi : i.val < P.defs.val[d.val].results.val.length),
    (needs[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i
  providers : ∀ (d : Usize) (hd : d.val < P.defs.val.length), ∀ b ∈ P.defs.val[d.val].providers.val,
    (needs[b.2.val]!).val ≤ ri R b.1
  globals : ∀ (g : Usize) (hg : g.val < P.implicits.val.length) a,
    P.implicits.val[g.val].root = .Global a → (needs[a.val]!).val ≤ ri R g
  applies : ∀ t (ht : t < P.terms.val.length) d nm args provides,
    P.terms.val[t] = .Apply d nm args provides →
      (∀ b ∈ args.val, (needs[b.2.val]!).val ≤ rp R d b.1) ∧ ∀ b ∈ provides.val, (needs[b.2.val]!).val ≤ ri R b.1

theorem raise_all_spec (P : program.Program S) (needs : Slice Usize) (R : check.Ranks) (hR : Shape P R)
    (hpre : RaisePre P needs.val.length) :
    ∃ st, check.raise_all P needs R = ok st ∧ Shape P st.next ∧ (st.failed = none → RaiseOK P needs.val R) := by
  unfold check.raise_all check.raise_all_loop0 check.raise_all_loop1 check.raise_all_loop2
  obtain ⟨Z, hZ, hZs⟩ := zero_ranks_spec P
  -- definitions
  obtain ⟨st1, hl1, hi1⟩ := index_inv (fun p => check.raise_all_loop0.body P needs R p.1 p.2)
    P.defs.val.length (fun st => (P.terms, P.implicits, st))
    (fun k x => Mono P ⟨Z, none⟩ x (∀ (d : Usize) (hd' : d.val < k) (hd : d.val < P.defs.val.length),
      (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].params.val.length),
        ParamRaised needs.val R d i P.defs.val[d.val].params.val[i.val]) ∧
      (∀ (i : Usize) (hi : i.val < P.defs.val[d.val].results.val.length),
        (needs.val[(P.defs.val[d.val].results.val[i.val]).body.val]!).val ≤ rr R d i) ∧
      (∀ b ∈ P.defs.val[d.val].providers.val, (needs.val[b.2.val]!).val ≤ ri R b.1)))
    (by
      intro d x hd hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok d P.defs.val.length hd (by scalar_tac)
      obtain ⟨y, hy, hym⟩ := raise_params_spec P x d needs R hx.1 hR hd (hpre.params d.val hd)
      obtain ⟨z, hz, hzm⟩ := raise_results_spec P y d needs R hym.1 hR hd (hpre.results d.val hd)
      obtain ⟨w, hw, hwm⟩ := raise_bindings_spec P z (alloc.vec.Vec.deref P.defs.val[d.val].providers) needs R
        hzm.1 hR (fun b hb => hpre.providers d.val hd b (by simpa using hb))
      refine ⟨w, nx, by simp [check.raise_all_loop0.body, hd, hy, hz, vec_index_usize _ _ hd, hw, hnx], hnxv, ?_⟩
      have hall := mono_trans hx (mono_trans hym (mono_trans hzm hwm))
      refine mono_weaken hall (fun ⟨q0, q1, q2, q3⟩ d' hd1 hd2 => ?_)
      by_cases hdd : d'.val < d.val
      · exact q0 d' hdd hd2
      · have : d' = d := by scalar_tac
        subst this
        exact ⟨q1, q2, fun b hb => q3 b (by simpa using hb)⟩)
    (by
      intro d x hd
      have : ¬ (d.val < P.defs.val.length) := by omega
      simp [check.raise_all_loop0.body, this])
    0#usize ⟨Z, none⟩ ⟨hZs, fun h => ⟨h, fun d hd => by simp at hd⟩⟩ (by simp)
  -- implicits
  obtain ⟨st2, hl2, hi2⟩ := index_inv (fun p => check.raise_all_loop1.body P.implicits needs R p.1 p.2)
    P.implicits.val.length id
    (fun k x => Mono P st1 x (∀ (g : Usize) (hg' : g.val < k) (hg : g.val < P.implicits.val.length) a,
      P.implicits.val[g.val].root = .Global a → (needs.val[a.val]!).val ≤ ri R g))
    (by
      intro g x hg hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok g P.implicits.val.length hg (by scalar_tac)
      generalize hie : P.implicits.val[g.val] = ig
      have hidx : alloc.vec.Vec.index_usize P.implicits g = ok ig := by rw [vec_index_usize _ _ hg, hie]
      have fin : ∀ y, Mono P x y (∀ a, ig.root = .Global a → (needs.val[a.val]!).val ≤ ri R g) →
          Mono P st1 y (∀ (g' : Usize) (hg' : g'.val < g.val + 1) (hg2 : g'.val < P.implicits.val.length) a,
            P.implicits.val[g'.val].root = .Global a → (needs.val[a.val]!).val ≤ ri R g') := by
        intro y hy
        refine mono_weaken (mono_trans hx hy) (fun ⟨q1, q2⟩ g' hg1 hg2 a ha => ?_)
        by_cases hgg : g'.val < g.val
        · exact q1 g' hgg hg2 a ha
        · have : g' = g := by scalar_tac
          subst this
          rw [hie] at ha
          exact q2 a ha
      rcases hr : ig.root with _ | _ | a
      · exact ⟨x, nx, by simp [check.raise_all_loop1.body, hg, hidx, hr, hnx], hnxv,
          fin x ⟨hx.1, fun h => ⟨h, fun a h => by rw [hr] at h; cases h⟩⟩⟩
      · exact ⟨x, nx, by simp [check.raise_all_loop1.body, hg, hidx, hr, hnx], hnxv,
          fin x ⟨hx.1, fun h => ⟨h, fun a h => by rw [hr] at h; cases h⟩⟩⟩
      · have hal : a.val < needs.val.length := hpre.globals g.val hg a (by rw [hie, hr])
        obtain ⟨y, hy, hy1, hy2⟩ := raise_implicit_ok P x g needs.val[a.val] R hx.1 hR hg
        exact ⟨y, nx, by simp [check.raise_all_loop1.body, hg, hidx, hr, slice_index needs _ hal, hy, hnx], hnxv,
          fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' h' => by
            rw [hr] at h'; cases h'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩)
    (by
      intro g x hg
      have : ¬ (g.val < P.implicits.val.length) := by omega
      simp [check.raise_all_loop1.body, this])
    0#usize st1 ⟨hi1.1, fun h => ⟨h, fun g hg => by simp at hg⟩⟩ (by simp)
  -- terms
  obtain ⟨st3, hl3, hi3⟩ := slice_inv (fun p => check.raise_all_loop2.body needs R p.1 p.2)
    (alloc.vec.Vec.deref P.terms) id
    (fun k x => Mono P st2 x (∀ t (ht' : t < k) (ht : t < P.terms.val.length) d nm args provides,
      P.terms.val[t] = .Apply d nm args provides →
        (∀ b ∈ args.val, (needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
          ∀ b ∈ provides.val, (needs.val[b.2.val]!).val ≤ ri R b.1))
    (by
      intro k x hk hx
      have hk' : k < P.terms.val.length := by simpa using hk
      have fin : ∀ y, Mono P x y (∀ d nm args provides, P.terms.val[k] = .Apply d nm args provides →
          (∀ b ∈ args.val, (needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
            ∀ b ∈ provides.val, (needs.val[b.2.val]!).val ≤ ri R b.1) →
          Mono P st2 y (∀ t (ht' : t < k + 1) (ht : t < P.terms.val.length) d nm args provides,
            P.terms.val[t] = .Apply d nm args provides →
              (∀ b ∈ args.val, (needs.val[b.2.val]!).val ≤ rp R d b.1) ∧
                ∀ b ∈ provides.val, (needs.val[b.2.val]!).val ≤ ri R b.1) := by
        intro y hy
        refine mono_weaken (mono_trans hx hy) (fun ⟨q1, q2⟩ t ht1 ht2 => ?_)
        by_cases htk : t < k
        · exact q1 t htk ht2
        · have : t = k := by omega
          subst this
          exact q2
      simp only [check.raise_all_loop2.body, next_lt _ k hk, bind_ok]
      have hget : (alloc.vec.Vec.deref P.terms).val[k] = P.terms.val[k] := by simp
      rw [hget]
      rcases hte : P.terms.val[k] with _ | _ | _ | _ | _ | _ | _ | ⟨d, nm, args, provides⟩
      all_goals try exact ⟨x, rfl, fin x ⟨hx.1, fun h => ⟨h, fun d nm args provides he => by
        rw [hte] at he; cases he⟩⟩⟩
      obtain ⟨hd, ha, hp⟩ := hpre.applies k hk' d nm args provides hte
      obtain ⟨y, hy, hym⟩ := raise_args_spec P x d (alloc.vec.Vec.deref args) needs R hx.1 hR hd
        (fun b hb => ha b (by simpa using hb) hd)
      obtain ⟨z, hz, hzm⟩ := raise_bindings_spec P y (alloc.vec.Vec.deref provides) needs R hym.1 hR
        (fun b hb => hp b (by simpa using hb))
      refine ⟨z, by simp [hy, hz], fin z (mono_weaken (mono_trans hym hzm) (fun ⟨q1, q2⟩ d' nm' args' provides' he => ?_))⟩
      rw [hte] at he
      simp only [program.Term.Apply.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨fun b hb => q1 b (by simpa using hb), fun b hb => q2 b (by simpa using hb)⟩)
    (by intro k x hk; simp [check.raise_all_loop2.body, next_ge _ k hk])
    0 st2 ⟨hi2.1, fun h => ⟨h, fun t ht => by omega⟩⟩ (Nat.zero_le _)
  refine ⟨st3, ?_, hi3.1, fun h => ?_⟩
  · simp only [hZ, bind_ok]
    rw [hl1]
    simp only [bind_ok]
    change (do
      let st1' ← loop (fun x => check.raise_all_loop1.body P.implicits needs R x.1 x.2) (st1, 0#usize)
      let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        (alloc.vec.Vec.deref P.terms)
      loop (fun x => check.raise_all_loop2.body needs R x.1 x.2) (iter, st1')) = ok st3
    rw [hl2]
    simp only [id, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact hl3
  · obtain ⟨h2, q3⟩ := hi3.2 h
    obtain ⟨h1, q2⟩ := hi2.2 h2
    obtain ⟨-, q1⟩ := hi1.2 h1
    exact ⟨fun d hd i hi => (q1 d hd hd).1 i hi, fun d hd i hi => (q1 d hd hd).2.1 i hi,
      fun d hd => (q1 d hd hd).2.2, fun g hg a ha => q2 g hg hg a ha,
      fun t ht => q3 t (by simpa using ht) ht⟩

/-- What ranking establishes: bounds and ranks with every constraint of `Bnd`. -/
def RankedOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (needs : List Usize) (R : check.Ranks) : Prop :=
  Shape P R ∧ NeedsOK P syns lists R needs ∧ RaiseOK P needs R

/-- Ranking so far: ranks of the right shape to try, or an outcome that, if accepted,
is ranked. -/
def RankingOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize)) :
    check.Ranking → Prop
  | .Trying R => Shape P R
  | .Done o => ∀ needs R, o = .Ok (needs, R) → RankedOK P syns lists needs.val R

theorem rank_step_spec (P : program.Program S) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (hsy : P.terms.val.length ≤ syns.val.length)
    (hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns.val lists.val j P.terms.val[j])
    (hpre : RaisePre P P.terms.val.length) (st : check.Ranking) (hst : RankingOK P syns.val lists.val st) :
    ∃ st', check.rank_step st P syns lists = ok st' ∧ RankingOK P syns.val lists.val st' := by
  unfold check.rank_step
  cases st with
  | Done o => exact ⟨_, rfl, hst⟩
  | Trying R =>
    obtain ⟨r, hr, hri⟩ := needs_of_spec P syns lists R hst hsy hk hv
    cases r with
    | Err e => exact ⟨.Done (.Err e), by simp [hr], fun needs R (h : core.result.Result.Err e = _) => by cases h⟩
    | Ok needs =>
      have hn := hri needs rfl
      obtain ⟨st', hs, hs1, hs2⟩ := raise_all_spec P (alloc.vec.Vec.deref needs) R hst
        (by simpa [hn.1] using hpre)
      rcases hf : st'.failed with _ | site
      · refine ⟨.Done (.Ok (needs, R)), by simp [hr, hs, hf], fun needs' R' h => ?_⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hst, hn, by simpa using hs2 hf⟩
      · exact ⟨.Trying st'.next, by simp [hr, hs, hf], hs1⟩

theorem rank_spec (P : program.Program S) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (hsy : P.terms.val.length ≤ syns.val.length)
    (hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns.val lists.val j P.terms.val[j])
    (hpre : RaisePre P P.terms.val.length) :
    ∃ r, check.rank P syns lists = ok r ∧ ∀ needs R, r = .Ok (needs, R) →
      RankedOK P syns.val lists.val needs.val R := by
  unfold check.rank check.rank_loop
  obtain ⟨Z, hZ, hZs⟩ := zero_ranks_spec P
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.rank_loop.body P syns lists p.1 p.2) P.terms.val.length
    (fun st => (P.terms, P.defs, P.implicits, P.binders, P.names, st))
    (fun _ st => RankingOK P syns.val lists.val st)
    (by
      intro i st hi hst
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      obtain ⟨st', hs, hs'⟩ := rank_step_spec P syns lists hsy hk hv hpre st hst
      exact ⟨st', nx, by simp [check.rank_loop.body, hi, hs, hnx], hnxv, hs'⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.terms.val.length) := by omega
      simp [check.rank_loop.body, this])
    0#usize (.Trying Z) hZs (by simp)
  cases st with
  | Done o => exact ⟨o, by simp [hZ, hl], hi⟩
  | Trying R =>
    obtain ⟨r, hr, hri⟩ := needs_of_spec P syns lists R hi hsy hk hv
    cases r with
    | Err e => exact ⟨_, by simp [hZ, hl, hr]; rfl, fun needs R h => by cases h⟩
    | Ok needs =>
      have hn := hri needs rfl
      obtain ⟨st', hs, hs1, hs2⟩ := raise_all_spec P (alloc.vec.Vec.deref needs) R hi
        (by simpa [hn.1] using hpre)
      rcases hf : st'.failed with _ | site
      · exact ⟨_, by simp [hZ, hl, hr, hs, hf]; rfl, fun needs' R' h => by
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hi, hn, by simpa using hs2 hf⟩⟩
      · exact ⟨_, by simp [hZ, hl, hr, hs, hf]; rfl, fun needs R h => by simp at h⟩

end LemmaVerified
