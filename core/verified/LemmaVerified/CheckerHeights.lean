import LemmaVerified.CheckerReach

/-!
# Proof 2: the heights of definitions

`check.aheights_of` gives every term the height it needs (`LemmaCore.Bnd`'s `α`): at
least its children's, and above the height of every definition it applies.
`check.lift_all` raises a copy of the heights of definitions to the heights their
member terms need and records the first definition below one. `check.heights_of`
repeats until none is (`HeightsOK`), or rejects the program.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- What `check.heights_of` establishes of the term heights `ah` and the definition
heights `hs`. -/
structure HeightsOK (P : program.Program S) (ah hs : List Usize) : Prop where
  ahlen : ah.length = P.terms.val.length
  hlen : hs.length = P.defs.val.length
  kids : ∀ t (ht : t < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[t], (ah[k.1.val]!).val ≤ (ah[t]!).val
  applies : ∀ t (ht : t < P.terms.val.length) d nm args provides callees,
    P.terms.val[t] = .Apply d nm args provides callees → (hs[d.val]!).val < (ah[t]!).val
  params : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val,
    (∀ a, pd.default = some a → (ah[a.val]!).val ≤ (hs[d]!).val) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah[a.val]!).val ≤ (hs[d]!).val
  results : ∀ d (hd : d < P.defs.val.length), ∀ rd ∈ P.defs.val[d].results.val,
    (ah[rd.body.val]!).val ≤ (hs[d]!).val
  providers : ∀ d (hd : d < P.defs.val.length), ∀ b ∈ P.defs.val[d].providers.val,
    (ah[b.2.val]!).val ≤ (hs[d]!).val
  origins : ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val, ∀ a, pd.origin = some a →
    (ah[a.val]!).val ≤ (hs[d]!).val
  scales : ∀ f (hf : f < P.families.val.length) (u : Nat) a, P.families.val[f].units.val[u]? = some (.Term a) →
    (ah[a.val]!).val ≤ (hs[P.families.val[f].owner.val]!).val

/-! ## Term heights -/

theorem aheight_kids_spec (acc : Usize) (kids : Slice Kid) (ah : Slice Usize)
    (hs : ∀ k ∈ kids.val, k.1.val < ah.val.length) :
    ∃ r, check.aheight_kids acc kids ah = ok r ∧ acc.val ≤ r.val ∧
      ∀ k ∈ kids.val, (ah.val[k.1.val]!).val ≤ r.val := by
  unfold check.aheight_kids check.aheight_kids_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.aheight_kids_loop.body ah p.1 p.2) kids id
    (fun i (a : Usize) => acc.val ≤ a.val ∧ ∀ k ∈ kids.val.take i, (ah.val[k.1.val]!).val ≤ a.val)
    (by
      intro i a hi ⟨h1, h2⟩
      rcases hki : kids.val[i] with ⟨c, b⟩
      have hc : c.val < ah.val.length := by
        have := hs _ (List.getElem_mem hi); rw [hki] at this; exact this
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq a ah.val[c.val]
      refine ⟨r, by simp [check.aheight_kids_loop.body, next_lt kids i hi, hki, slice_index ah _ hc, hr],
        by omega, fun k hk => ?_⟩
      rcases (mem_take_succ kids.val i hi k).1 hk with hk | rfl
      · have := h2 k hk; omega
      · rw [hki, get!_eq _ _ hc]; exact hr2)
    (by intro i st hi; simp [check.aheight_kids_loop.body, next_ge kids i hi])
    0 acc ⟨le_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun c hc => hi.2 c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem aheight_term_spec (term : program.Term S) (t : Usize) (ah hs : Slice Usize)
    (hk : ∀ k ∈ kidsOf term, k.1.val < ah.val.length)
    (happ : ∀ d nm args provides callees, term = .Apply d nm args provides callees → d.val < hs.val.length) :
    ∃ x, check.aheight_term term t ah hs = ok x ∧ ∀ n, x = .Ok n →
      (∀ k ∈ kidsOf term, (ah.val[k.1.val]!).val ≤ n.val) ∧
      ∀ d nm args provides callees, term = .Apply d nm args provides callees → (hs.val[d.val]!).val < n.val := by
  unfold check.aheight_term
  obtain ⟨x, hx, hxv⟩ := children_spec term t
  cases x with
  | Err e => exact ⟨.Err e, by simp [hx], fun n h => by cases h⟩
  | Ok kids =>
    have hkv := hxv kids rfl
    obtain ⟨b, hb, -, hb2⟩ := aheight_kids_spec 0#usize (alloc.vec.Vec.deref kids) ah
      (fun k h => hk k (by simpa [hkv] using h))
    have hb2' : ∀ k ∈ kidsOf term, (ah.val[k.1.val]!).val ≤ b.val := fun k h => hb2 k (by simpa [hkv] using h)
    simp only [hx, branch_ok, bind_ok, hb]
    by_cases hap : ∃ d nm args provides callees, term = .Apply d nm args provides callees
    · obtain ⟨d, nm, args, provides, callees, rfl⟩ := hap
      have hd := happ d nm args provides callees rfl
      obtain ⟨s, hs', hsi⟩ := succ_spec hs.val[d.val] t
      cases s with
      | Err e => exact ⟨.Err e, by simp [slice_index hs d hd, hs'], fun n h => by cases h⟩
      | Ok m =>
        obtain ⟨r, hr, hr1, hr2⟩ := larger_eq b m
        refine ⟨.Ok r, by simp [slice_index hs d hd, hs', hr], fun n h => ?_⟩
        cases h
        have := hsi m rfl
        refine ⟨fun k h => by have := hb2' k h; omega, fun d' nm' args' provides' callees' he => ?_⟩
        simp only [program.Term.Apply.injEq] at he
        obtain ⟨rfl, -, -, -, -⟩ := he
        rw [get!_eq _ _ hd]; omega
    · have hne : ∀ d nm args provides callees, term ≠ .Apply d nm args provides callees := fun d nm args provides callees h =>
        hap ⟨d, nm, args, provides, callees, h⟩
      refine ⟨.Ok b, ?_, fun n h => ?_⟩
      · cases term <;> first | rfl | exact absurd rfl (hne _ _ _ _ _)
      · cases h
        exact ⟨hb2', fun d nm args provides callees he => absurd he (hne d nm args provides callees)⟩

/-- The heights of the terms before `i`. -/
def AhInv (P : program.Program S) (hs : List Usize) (i : Nat) (ah : List Usize) : Prop :=
  ah.length = i ∧ ∀ t (h : t < i) (ht : t < P.terms.val.length),
    (∀ k ∈ kidsOf P.terms.val[t], (ah[k.1.val]!).val ≤ (ah[t]!).val) ∧
    ∀ d nm args provides callees, P.terms.val[t] = .Apply d nm args provides callees → (hs[d.val]!).val < (ah[t]!).val

theorem aheights_of_spec (P : program.Program S) (hpre : FactsPre P) (hs : Slice Usize)
    (hl : hs.val.length = P.defs.val.length) :
    ∃ x, check.aheights_of P hs = ok x ∧ ∀ ah, x = .Ok ah → AhInv P hs.val P.terms.val.length ah.val := by
  unfold check.aheights_of check.aheights_of_loop
  obtain ⟨r, hlp, hr⟩ := index_result (fun p => check.aheights_of_loop.body P hs p.1 p.2)
    P.terms.val.length id (fun i (ah : alloc.vec.Vec Usize) => AhInv P hs.val i ah.val)
    (by
      intro i ah hi ⟨h1, h2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      have hk : ∀ k ∈ kidsOf P.terms.val[i.val], k.1.val < (alloc.vec.Vec.deref ah).val.length := by
        intro k h; have := hpre.kids i.val hi k h; simp; omega
      obtain ⟨x, hx, hxi⟩ := aheight_term_spec P.terms.val[i.val] i (alloc.vec.Vec.deref ah) hs hk
        (fun d nm args provides callees he => by
          have := (hpre.applies i.val hi d nm args provides callees he).1; omega)
      cases x with
      | Err e =>
        exact ⟨.Err e, nx, by simp [check.aheights_of_loop.body, hi, check.aheight_step,
          vec_index _ _ hi, hx, hnx], hnxv, fun a h => by cases h⟩
      | Ok n =>
        have hmax : ah.val.length < Usize.max := by have := P.terms.property; omega
        obtain ⟨v, hv, hvv⟩ := push_eq ah n hmax
        refine ⟨.Ok v, nx, by simp [check.aheights_of_loop.body, hi, check.aheight_step,
          vec_index _ _ hi, hx, hv, hnx], hnxv, fun a h => ?_⟩
        cases h
        obtain ⟨q1, q2⟩ := hxi n rfl
        refine ⟨by simp [hvv, h1], fun t ht ht' => ?_⟩
        rw [hvv]
        have hkid : ∀ k ∈ kidsOf P.terms.val[t], (ah.val ++ [n])[k.1.val]! = ah.val[k.1.val]! := by
          intro k hk'
          have := hpre.kids t ht' k hk'
          exact get_append_lt _ _ _ (by omega)
        by_cases hti : t < i.val
        · rw [get_append_lt _ _ _ (by omega)]
          obtain ⟨p1, p2⟩ := h2 t hti ht'
          exact ⟨fun k hk' => by rw [hkid k hk']; exact p1 k hk', p2⟩
        · have hte : t = i.val := by omega
          subst hte
          rw [get_len_append _ _ _ h1]
          exact ⟨fun k hk' => by rw [hkid k hk']; simpa using q1 k hk', q2⟩)
    (by
      intro i e hi
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      exact ⟨e, nx, by simp [check.aheights_of_loop.body, hi, check.aheight_step, hnx], hnxv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.terms.val.length) := by omega
      simp [check.aheights_of_loop.body, this])
    (alloc.vec.Vec.new _) ⟨by simp, fun t h => by omega⟩
  exact ⟨r, hlp, hr⟩

/-! ## Lifting heights -/

/-- A lift state of the right length that, while nothing failed, has `Q` and had nothing
failed at `st0`. -/
def LMono (P : program.Program S) (st0 st : check.Lift) (Q : Prop) : Prop :=
  st.next.val.length = P.defs.val.length ∧ (st.failed = none → st0.failed = none ∧ Q)

theorem lmono_trans {P : program.Program S} {st0 st1 st2 : check.Lift} {Q1 Q2 : Prop}
    (h1 : LMono P st0 st1 Q1) (h2 : LMono P st1 st2 Q2) : LMono P st0 st2 (Q1 ∧ Q2) := by
  refine ⟨h2.1, fun h => ?_⟩
  obtain ⟨a, b⟩ := h2.2 h
  obtain ⟨c, e⟩ := h1.2 a
  exact ⟨c, e, b⟩

theorem lmono_weaken {P : program.Program S} {st0 st : check.Lift} {Q Q' : Prop} (h : LMono P st0 st Q)
    (hq : Q → Q') : LMono P st0 st Q' :=
  ⟨h.1, fun hf => ⟨(h.2 hf).1, hq (h.2 hf).2⟩⟩

theorem lift_spec (P : program.Program S) (st : check.Lift) (d need : Usize) (hs : Slice Usize)
    (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) :
    ∃ st', check.lift_height st d need hs = ok st' ∧ LMono P st st' (need.val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_height
  have hd1 : d.val < st.next.val.length := by omega
  have hd2 : d.val < hs.val.length := by omega
  obtain ⟨x, hx, -, -⟩ := larger_eq st.next.val[d.val] need
  rcases hf : st.failed with _ | f
  · by_cases hn : need.val ≤ (hs.val[d.val]).val
    · refine ⟨⟨Aeneas.Std.alloc.vec.Vec.set st.next d x, none⟩, ?_, by simp [hl], fun _ => ⟨hf, ?_⟩⟩
      · simp [vec_index _ _ hd1, hx, vec_index_mut _ _ hd1, slice_index hs d hd2, hn]
      · rw [get!_eq _ _ hd2]; exact hn
    · refine ⟨⟨Aeneas.Std.alloc.vec.Vec.set st.next d x, some d⟩, ?_, by simp [hl], fun h => by cases h⟩
      simp [vec_index _ _ hd1, hx, vec_index_mut _ _ hd1, slice_index hs d hd2, hn]
  · refine ⟨⟨Aeneas.Std.alloc.vec.Vec.set st.next d x, some f⟩, ?_, by simp [hl], fun h => by cases h⟩
    simp [vec_index _ _ hd1, hx, vec_index_mut _ _ hd1]

theorem lift_terms_spec (P : program.Program S) (st : check.Lift) (d : Usize) (ts : Slice Usize)
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) (ha : ∀ a ∈ ts.val, a.val < ah.val.length) :
    ∃ st', check.lift_terms st d ts ah hs = ok st' ∧
      LMono P st st' (∀ a ∈ ts.val, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_terms check.lift_terms_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_terms_loop.body d ah hs p.1 p.2) ts id
    (fun k x => LMono P st x (∀ a ∈ ts.val.take k, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[ts.val[k].val] hs hx1 hhs hd
      refine ⟨y, by simp [check.lift_terms_loop.body, next_lt ts k hk, slice_index ah _ hak, hy], hy1,
        fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun a ham => ?_⟩
      rcases (mem_take_succ ts.val k hk a).1 ham with ham | rfl
      · exact h4 a ham
      · rw [get!_eq _ _ hak]; exact h2)
    (by intro k x hk; simp [check.lift_terms_loop.body, next_ge ts k hk])
    0 st ⟨hl, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem lift_preds_spec (P : program.Program S) (st : check.Lift) (d : Usize) (preds : Slice program.Pred)
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) (ha : ∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, a.val < ah.val.length) :
    ∃ st', check.lift_preds st d preds ah hs = ok st' ∧
      LMono P st st' (∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_preds check.lift_preds_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_preds_loop.body d ah hs p.1 p.2) preds id
    (fun k x => LMono P st x (∀ pr ∈ preds.val.take k, ∀ a ∈ predTerms pr,
      (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      have fin : ∀ y, LMono P x y (∀ a ∈ predTerms preds.val[k], (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) →
          LMono P st y (∀ pr ∈ preds.val.take (k + 1), ∀ a ∈ predTerms pr,
            (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
        intro y ⟨hy1, hy2⟩
        refine ⟨hy1, fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hy2 h
        obtain ⟨h3, h4⟩ := hx2 h1
        refine ⟨h3, fun pr hpr => ?_⟩
        rcases (mem_take_succ preds.val k hk pr).1 hpr with hpr | rfl
        · exact h4 pr hpr
        · exact h2
      simp only [check.lift_preds_loop.body, next_lt preds k hk, bind_ok]
      rcases hp : preds.val[k] with a | a | ts
      · rw [hp] at hak fin
        have hal := hak a (by simp [predTerms])
        obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[a.val] hs hx1 hhs hd
        exact ⟨y, by simp [slice_index ah _ hal, hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' => by
          simp [predTerms] at ha'; subst ha'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩
      · rw [hp] at hak fin
        have hal := hak a (by simp [predTerms])
        obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[a.val] hs hx1 hhs hd
        exact ⟨y, by simp [slice_index ah _ hal, hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' => by
          simp [predTerms] at ha'; subst ha'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩⟩
      · rw [hp] at hak fin
        obtain ⟨y, hy, hy1, hy2⟩ := lift_terms_spec P x d (alloc.vec.Vec.deref ts) ah hs hx1 hhs hd
          (fun a h => hak a (by simpa [predTerms] using h))
        exact ⟨y, by simp [hy], fin y ⟨hy1, fun h => ⟨(hy2 h).1, fun a' ha' =>
          (hy2 h).2 a' (by simpa [predTerms] using ha')⟩⟩⟩)
    (by intro k x hk; simp [check.lift_preds_loop.body, next_ge preds k hk])
    0 st ⟨hl, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem lift_params_spec (P : program.Program S) (st : check.Lift) (d : Usize) (params : Slice program.ParamDecl)
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length)
    (ha : ∀ pd ∈ params.val, (∀ a, pd.default = some a → a.val < ah.val.length) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < ah.val.length)
    (ho : ∀ pd ∈ params.val, ∀ a, pd.origin = some a → a.val < ah.val.length) :
    ∃ st', check.lift_params st d params ah hs = ok st' ∧
      LMono P st st' ((∀ pd ∈ params.val, (∀ a, pd.default = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
        ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
        ∀ pd ∈ params.val, ∀ a, pd.origin = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_params check.lift_params_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_params_loop.body d ah hs p.1 p.2) params id
    (fun k x => LMono P st x ((∀ pd ∈ params.val.take k,
      (∀ a, pd.default = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
        ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
      ∀ pd ∈ params.val.take k, ∀ a, pd.origin = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      have hok := ho _ (List.getElem_mem hk)
      generalize hpe : params.val[k] = pd at hak hok
      have fin : ∀ y z w, LMono P x y (∀ a, pd.default = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) →
          LMono P y z (∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) →
          LMono P z w (∀ a, pd.origin = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) →
          LMono P st w ((∀ pd' ∈ params.val.take (k + 1),
            (∀ a, pd'.default = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
              ∀ pr ∈ pd'.preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
            ∀ pd' ∈ params.val.take (k + 1), ∀ a, pd'.origin = some a →
              (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
        intro y z w hym hzm hwm
        refine lmono_weaken (lmono_trans ⟨hx1, hx2⟩ (lmono_trans hym (lmono_trans hzm hwm)))
          (fun ⟨⟨q1, q1o⟩, q2, q3, q4⟩ => ⟨fun pd' hpd => ?_, fun pd' hpd => ?_⟩)
        · rcases (mem_take_succ params.val k hk pd').1 hpd with hpd | rfl
          · exact q1 pd' hpd
          · rw [hpe]; exact ⟨q2, q3⟩
        · rcases (mem_take_succ params.val k hk pd').1 hpd with hpd | rfl
          · exact q1o pd' hpd
          · rw [hpe]; exact q4
      have orig : ∀ z : check.Lift, z.next.val.length = P.defs.val.length →
          ∃ w, ((match pd.origin with
            | none => ok (cont (({ slice := params, i := k + 1 } : core.slice.iter.Iter program.ParamDecl), z))
            | some a => do
              let i ← Slice.index_usize ah a
              let st3 ← check.lift_height z d i hs
              ok (cont (({ slice := params, i := k + 1 } : core.slice.iter.Iter program.ParamDecl), st3))) :
              Result (ControlFlow (core.slice.iter.Iter program.ParamDecl × check.Lift) check.Lift)) =
            ok (cont (⟨params, k + 1⟩, w)) ∧
            LMono P z w (∀ a, pd.origin = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
        intro z hzl
        rcases hor : pd.origin with _ | a
        · exact ⟨z, rfl, hzl, fun h => ⟨h, fun a h => by cases h⟩⟩
        · have hal := hok a hor
          obtain ⟨w, hw, hw1, hw2⟩ := lift_spec P z d ah.val[a.val] hs hzl hhs hd
          exact ⟨w, by simp [slice_index ah _ hal, hw], hw1, fun h => ⟨(hw2 h).1, fun a' h' => by
            cases h'; rw [get!_eq _ _ hal]; exact (hw2 h).2⟩⟩
      simp only [check.lift_params_loop.body, next_lt params k hk, bind_ok, hpe]
      rcases hdf : pd.default with _ | a
      · obtain ⟨z, hz, hzm⟩ := lift_preds_spec P x d (alloc.vec.Vec.deref pd.preds) ah hs hx1 hhs hd
          (fun pr h a ha' => hak.2 pr (by simpa using h) a ha')
        obtain ⟨w, hw, hwm⟩ := orig z hzm.1
        refine ⟨w, by simp [hdf, hz]; exact hw, fin x z w ⟨hx1, fun h => ⟨h, fun a h => by rw [hdf] at h; cases h⟩⟩
          (lmono_weaken hzm (fun q pr h => q pr (by simpa using h))) hwm⟩
      · have hal := hak.1 a hdf
        obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[a.val] hs hx1 hhs hd
        obtain ⟨z, hz, hzm⟩ := lift_preds_spec P y d (alloc.vec.Vec.deref pd.preds) ah hs hy1 hhs hd
          (fun pr h a ha' => hak.2 pr (by simpa using h) a ha')
        obtain ⟨w, hw, hwm⟩ := orig z hzm.1
        refine ⟨w, by simp [hdf, slice_index ah _ hal, hy, hz]; exact hw, fin y z w ⟨hy1, fun h => ⟨(hy2 h).1, fun a' h' => by
          rw [hdf] at h'; cases h'; rw [get!_eq _ _ hal]; exact (hy2 h).2⟩⟩
          (lmono_weaken hzm (fun q pr h => q pr (by simpa using h))) hwm⟩)
    (by intro k x hk; simp [check.lift_params_loop.body, next_ge params k hk])
    0 st ⟨hl, fun h => ⟨h, by simp, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)]),
    fun a ha => h3 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem lift_scales_spec (P : program.Program S) (st : check.Lift) (d : Usize) (units : Slice (program.Scale S))
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) (ha : ∀ (u : Nat) a, units.val[u]? = some (.Term a) → a.val < ah.val.length) :
    ∃ st', check.lift_scales st d units ah hs = ok st' ∧
      LMono P st st' (∀ (u : Nat) a, units.val[u]? = some (.Term a) → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_scales check.lift_scales_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_scales_loop.body d ah hs p.1 p.2) units id
    (fun k x => LMono P st x (∀ (u : Nat) a, u < k → units.val[u]? = some (.Term a) →
      (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      rcases hsc : units.val[k] with c | a
      · refine ⟨x, by simp [check.lift_scales_loop.body, next_lt units k hk, hsc], hx1, fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hx2 h
        refine ⟨h1, fun u a hu hua => ?_⟩
        by_cases huk : u < k
        · exact h2 u a huk hua
        · have : u = k := by omega
          subst this; rw [List.getElem?_eq_getElem hk, hsc] at hua; cases hua
      · have hal : a.val < ah.val.length := ha k a (by rw [List.getElem?_eq_getElem hk, hsc])
        obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[a.val] hs hx1 hhs hd
        refine ⟨y, by simp [check.lift_scales_loop.body, next_lt units k hk, hsc, slice_index ah _ hal, hy], hy1,
          fun h => ?_⟩
        obtain ⟨h1, h2⟩ := hy2 h
        obtain ⟨h3, h4⟩ := hx2 h1
        refine ⟨h3, fun u a' hu hua => ?_⟩
        by_cases huk : u < k
        · exact h4 u a' huk hua
        · have : u = k := by omega
          subst this; rw [List.getElem?_eq_getElem hk, hsc] at hua; cases hua
          rw [get!_eq _ _ hal]; exact h2)
    (by intro k x hk; simp [check.lift_scales_loop.body, next_ge units k hk])
    0 st ⟨hl, fun h => ⟨h, fun u a hu => by omega⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun u a hua => h2 u a (List.getElem?_eq_some_iff.1 hua).1 hua⟩

theorem lift_results_spec (P : program.Program S) (st : check.Lift) (d : Usize) (results : Slice program.ResultDecl)
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) (ha : ∀ rd ∈ results.val, rd.body.val < ah.val.length) :
    ∃ st', check.lift_results st d results ah hs = ok st' ∧
      LMono P st st' (∀ rd ∈ results.val, (ah.val[rd.body.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_results check.lift_results_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_results_loop.body d ah hs p.1 p.2) results id
    (fun k x => LMono P st x (∀ rd ∈ results.val.take k, (ah.val[rd.body.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[results.val[k].body.val] hs hx1 hhs hd
      refine ⟨y, by simp [check.lift_results_loop.body, next_lt results k hk, slice_index ah _ hak, hy], hy1,
        fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun rd hrd => ?_⟩
      rcases (mem_take_succ results.val k hk rd).1 hrd with hrd | rfl
      · exact h4 rd hrd
      · rw [get!_eq _ _ hak]; exact h2)
    (by intro k x hk; simp [check.lift_results_loop.body, next_ge results k hk])
    0 st ⟨hl, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem lift_providers_spec (P : program.Program S) (st : check.Lift) (d : Usize) (bs : Slice (Usize × Usize))
    (ah hs : Slice Usize) (hl : st.next.val.length = P.defs.val.length) (hhs : hs.val.length = P.defs.val.length)
    (hd : d.val < P.defs.val.length) (ha : ∀ b ∈ bs.val, b.2.val < ah.val.length) :
    ∃ st', check.lift_providers st d bs ah hs = ok st' ∧
      LMono P st st' (∀ b ∈ bs.val, (ah.val[b.2.val]!).val ≤ (hs.val[d.val]!).val) := by
  unfold check.lift_providers check.lift_providers_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st', hlp, hi'⟩ := slice_inv (fun p => check.lift_providers_loop.body d ah hs p.1 p.2) bs id
    (fun k x => LMono P st x (∀ b ∈ bs.val.take k, (ah.val[b.2.val]!).val ≤ (hs.val[d.val]!).val))
    (by
      intro k x hk ⟨hx1, hx2⟩
      have hak := ha _ (List.getElem_mem hk)
      rcases hbe : bs.val[k] with ⟨g, a⟩
      rw [hbe] at hak
      obtain ⟨y, hy, hy1, hy2⟩ := lift_spec P x d ah.val[a.val] hs hx1 hhs hd
      refine ⟨y, by simp [check.lift_providers_loop.body, next_lt bs k hk, hbe, slice_index ah _ hak, hy], hy1,
        fun h => ?_⟩
      obtain ⟨h1, h2⟩ := hy2 h
      obtain ⟨h3, h4⟩ := hx2 h1
      refine ⟨h3, fun b hbm => ?_⟩
      rcases (mem_take_succ bs.val k hk b).1 hbm with hbm | rfl
      · exact h4 b hbm
      · rw [hbe, get!_eq _ _ hak]; exact h2)
    (by intro k x hk; simp [check.lift_providers_loop.body, next_ge bs k hk])
    0 st ⟨hl, fun h => ⟨h, by simp⟩⟩ (Nat.zero_le _)
  refine ⟨st', hlp, hi'.1, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hi'.2 h
  exact ⟨h1, fun a ha => h2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

/-- Every member term of every definition is below its definition's height. -/
def LiftOK (P : program.Program S) (ah hs : List Usize) : Prop :=
  (∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val,
    (∀ a, pd.default = some a → (ah[a.val]!).val ≤ (hs[d]!).val) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah[a.val]!).val ≤ (hs[d]!).val) ∧
  (∀ d (hd : d < P.defs.val.length), ∀ rd ∈ P.defs.val[d].results.val, (ah[rd.body.val]!).val ≤ (hs[d]!).val) ∧
  (∀ d (hd : d < P.defs.val.length), ∀ b ∈ P.defs.val[d].providers.val, (ah[b.2.val]!).val ≤ (hs[d]!).val) ∧
  (∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val, ∀ a, pd.origin = some a →
    (ah[a.val]!).val ≤ (hs[d]!).val) ∧
  (∀ f (hf : f < P.families.val.length) (u : Nat) a, P.families.val[f].units.val[u]? = some (.Term a) →
    (ah[a.val]!).val ≤ (hs[P.families.val[f].owner.val]!).val)

theorem lift_all_spec (P : program.Program S) (hpre : FactsPre P) (ah hs : Slice Usize)
    (hal : ah.val.length = P.terms.val.length) (hhs : hs.val.length = P.defs.val.length) :
    ∃ st, check.lift_all P ah hs = ok st ∧ st.next.val.length = P.defs.val.length ∧
      (st.failed = none → LiftOK P ah.val hs.val) := by
  unfold check.lift_all check.lift_all_loop0 check.lift_all_loop1
  obtain ⟨Z, hZ, hZl⟩ := zeros_spec (alloc.vec.Vec.len P.defs)
  obtain ⟨st, hlp, hi⟩ := index_inv (fun p => check.lift_all_loop0.body P.defs ah hs p.1 p.2)
    P.defs.val.length id
    (fun k x => LMono P ⟨Z, none⟩ x (∀ (d : Usize) (hd' : d.val < k) (hd : d.val < P.defs.val.length),
      (∀ pd ∈ P.defs.val[d.val].params.val,
        (∀ a, pd.default = some a → (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
          ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val) ∧
      (∀ rd ∈ P.defs.val[d.val].results.val, (ah.val[rd.body.val]!).val ≤ (hs.val[d.val]!).val) ∧
      (∀ b ∈ P.defs.val[d.val].providers.val, (ah.val[b.2.val]!).val ≤ (hs.val[d.val]!).val) ∧
      (∀ pd ∈ P.defs.val[d.val].params.val, ∀ a, pd.origin = some a →
        (ah.val[a.val]!).val ≤ (hs.val[d.val]!).val)))
    (by
      intro d x hd hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok d P.defs.val.length hd (by scalar_tac)
      obtain ⟨y, hy, hym⟩ := lift_params_spec P x d (alloc.vec.Vec.deref P.defs.val[d.val].params) ah hs hx.1 hhs hd
        (fun pd hpd => by
          have := hpre.params d.val hd pd (by simpa using hpd)
          exact ⟨fun a ha => by have := this.1 a ha; omega, fun pr hpr a ha => by
            have := this.2 pr hpr a ha; omega⟩)
        (fun pd hpd a ha => by have := hpre.origins d.val hd pd (by simpa using hpd) a ha; omega)
      obtain ⟨z, hz, hzm⟩ := lift_results_spec P y d (alloc.vec.Vec.deref P.defs.val[d.val].results) ah hs hym.1
        hhs hd (fun rd hrd => by have := hpre.results d.val hd rd (by simpa using hrd); omega)
      obtain ⟨w, hw, hwm⟩ := lift_providers_spec P z d (alloc.vec.Vec.deref P.defs.val[d.val].providers) ah hs
        hzm.1 hhs hd (fun b hb => by have := hpre.providers d.val hd b (by simpa using hb); omega)
      refine ⟨w, nx, by simp [check.lift_all_loop0.body, hd, vec_index _ _ hd, hy, hz, hw, hnx], hnxv, ?_⟩
      have hall := lmono_trans hx (lmono_trans hym (lmono_trans hzm hwm))
      refine lmono_weaken hall (fun ⟨q0, ⟨q1, q1o⟩, q2, q3⟩ d' hd1 hd2 => ?_)
      by_cases hdd : d'.val < d.val
      · exact q0 d' hdd hd2
      · have : d' = d := by scalar_tac
        subst this
        exact ⟨fun pd hpd => q1 pd (by simpa using hpd), fun rd hrd => q2 rd (by simpa using hrd),
          fun b hb => q3 b (by simpa using hb), fun pd hpd => q1o pd (by simpa using hpd)⟩)
    (by
      intro d x hd
      have : ¬ (d.val < P.defs.val.length) := by omega
      simp [check.lift_all_loop0.body, this])
    0#usize ⟨Z, none⟩ ⟨by simpa using hZl, fun h => ⟨h, fun d hd => by simp at hd⟩⟩ (by simp)
  obtain ⟨st2, hlp2, hi2⟩ := index_inv (fun p => check.lift_all_loop1.body P.families ah hs p.1 p.2)
    P.families.val.length id
    (fun k x => LMono P st x (∀ (f : Usize) (hf' : f.val < k) (hf : f.val < P.families.val.length) (u : Nat) a,
      P.families.val[f.val].units.val[u]? = some (.Term a) →
        (ah.val[a.val]!).val ≤ (hs.val[P.families.val[f.val].owner.val]!).val))
    (by
      intro f x hf hx
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok f P.families.val.length hf (by scalar_tac)
      have hfo := hpre.families f.val hf
      obtain ⟨y, hy, hym⟩ := lift_scales_spec P x P.families.val[f.val].owner
        (alloc.vec.Vec.deref P.families.val[f.val].units) ah hs hx.1 hhs hfo.1
        (fun u a hua => by have := hfo.2 u a (by simpa using hua); omega)
      refine ⟨y, nx, by simp [check.lift_all_loop1.body, hf, vec_index _ _ hf, hy, hnx], hnxv, ?_⟩
      refine lmono_weaken (lmono_trans hx hym) (fun ⟨q0, q1⟩ f' hf1 hf2 u a hua => ?_)
      by_cases hff : f'.val < f.val
      · exact q0 f' hff hf2 u a hua
      · have : f' = f := by scalar_tac
        subst this
        exact q1 u a (by simpa using hua))
    (by
      intro f x hf
      have : ¬ (f.val < P.families.val.length) := by omega
      simp [check.lift_all_loop1.body, this])
    0#usize st ⟨hi.1, fun h => ⟨h, fun f hf => by simp at hf⟩⟩ (by simp)
  refine ⟨st2, by simp [hZ, hlp, hlp2], hi2.1, fun h => ?_⟩
  obtain ⟨h0, q2⟩ := hi2.2 h
  obtain ⟨-, q⟩ := hi.2 h0
  have hu : ∀ d (hd : d < P.defs.val.length), ∃ du : Usize, du.val = d := fun d hd =>
    ⟨⟨d, by scalar_tac⟩, rfl⟩
  have hf : ∀ f (hf : f < P.families.val.length), ∃ fu : Usize, fu.val = f := fun f hf =>
    ⟨⟨f, by scalar_tac⟩, rfl⟩
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun f hf' => ?_⟩
  · obtain ⟨du, rfl⟩ := hu d hd; exact (q du hd hd).1
  · obtain ⟨du, rfl⟩ := hu d hd; exact (q du hd hd).2.1
  · obtain ⟨du, rfl⟩ := hu d hd; exact (q du hd hd).2.2.1
  · obtain ⟨du, rfl⟩ := hu d hd; exact (q du hd hd).2.2.2
  · obtain ⟨fu, rfl⟩ := hf f hf'; exact q2 fu hf' hf'

/-- Heights so far: heights of the right length to try, or an outcome that, if
accepted, satisfies `HeightsOK`. -/
def HeightingOK (P : program.Program S) : check.Heighting → Prop
  | .Trying hs => hs.val.length = P.defs.val.length
  | .Done o => ∀ ah hs, o = .Ok (ah, hs) → HeightsOK P ah.val hs.val

theorem heights_ok_of (P : program.Program S) (ah hs : alloc.vec.Vec Usize)
    (h1 : AhInv P hs.val P.terms.val.length ah.val) (h2 : LiftOK P ah.val hs.val)
    (hhs : hs.val.length = P.defs.val.length) : HeightsOK P ah.val hs.val :=
  ⟨h1.1, hhs, fun t ht => (h1.2 t ht ht).1, fun t ht => (h1.2 t ht ht).2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
    h2.2.2.2.2⟩

theorem height_step_spec (P : program.Program S) (hpre : FactsPre P) (st : check.Heighting)
    (hst : HeightingOK P st) : ∃ st', check.height_step st P = ok st' ∧ HeightingOK P st' := by
  unfold check.height_step
  cases st with
  | Done o => exact ⟨_, rfl, hst⟩
  | Trying hs =>
    obtain ⟨x, hx, hxi⟩ := aheights_of_spec P hpre (alloc.vec.Vec.deref hs) (by simpa [HeightingOK] using hst)
    cases x with
    | Err e => exact ⟨.Done (.Err e), by simp [hx], fun ah hs h => by cases h⟩
    | Ok ah =>
      have hah := hxi ah rfl
      obtain ⟨st', hs', hs1, hs2⟩ := lift_all_spec P hpre (alloc.vec.Vec.deref ah) (alloc.vec.Vec.deref hs)
        (by simpa using hah.1) (by simpa [HeightingOK] using hst)
      rcases hf : st'.failed with _ | f
      · refine ⟨.Done (.Ok (ah, hs)), by simp [hx, hs', hf], fun ah' hs'' h => ?_⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact heights_ok_of P ah hs (by simpa using hah) (by simpa using hs2 hf) (by simpa [HeightingOK] using hst)
      · exact ⟨.Trying st'.next, by simp [hx, hs', hf], hs1⟩

theorem heights_of_spec (P : program.Program S) (hpre : FactsPre P) :
    ∃ x, check.heights_of P = ok x ∧ ∀ ah hs, x = .Ok (ah, hs) → HeightsOK P ah.val hs.val := by
  unfold check.heights_of check.heights_of_loop
  obtain ⟨Z, hZ, hZl⟩ := zeros_spec (alloc.vec.Vec.len P.defs)
  obtain ⟨st, hlp, hi⟩ := index_inv (fun p => check.heights_of_loop.body P.terms P.defs P.implicits
      P.binders P.names P.families p.1 p.2) P.defs.val.length id
    (fun _ st => HeightingOK P st)
    (by
      intro i st hi hst
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.defs.val.length hi (by scalar_tac)
      obtain ⟨st', hs, hs'⟩ := height_step_spec P hpre st hst
      exact ⟨st', nx, by simp [check.heights_of_loop.body, hi, hs, hnx], hnxv, hs'⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val.length) := by omega
      simp [check.heights_of_loop.body, this])
    0#usize (.Trying Z) (by simpa [HeightingOK] using hZl) (by simp)
  cases st with
  | Done o => exact ⟨o, by simp [hZ, hlp], hi⟩
  | Trying hs =>
    obtain ⟨x, hx, hxi⟩ := aheights_of_spec P hpre (alloc.vec.Vec.deref hs) (by simpa [HeightingOK] using hi)
    cases x with
    | Err e => exact ⟨_, by simp [hZ, hlp, hx]; rfl, fun ah hs h => by cases h⟩
    | Ok ah =>
      have hah := hxi ah rfl
      obtain ⟨st', hs', hs1, hs2⟩ := lift_all_spec P hpre (alloc.vec.Vec.deref ah) (alloc.vec.Vec.deref hs)
        (by simpa using hah.1) (by simpa [HeightingOK] using hi)
      rcases hf : st'.failed with _ | f
      · exact ⟨_, by simp [hZ, hlp, hx, hs', hf]; rfl, fun ah' hs'' h => by
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact heights_ok_of P ah hs (by simpa using hah) (by simpa using hs2 hf) (by simpa [HeightingOK] using hi)⟩
      · exact ⟨_, by simp [hZ, hlp, hx, hs', hf]; rfl, fun ah hs h => by simp at h⟩

end LemmaVerified
