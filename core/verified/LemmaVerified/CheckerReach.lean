import LemmaVerified.CheckerFacts

/-!
# Proof 2: the terms each context evaluates

`check.roots_of` marks the roots of a context (`RootsOK`): in the strict context the
members' terms and the root bindings of globals, and in every context the bindings of
the implicits whose context it is. `check.reach_of` then marks, from the last term
down, what each marked term evaluates in the same context (`reachKids`): its
children, except an application's bindings, which are roots of their own contexts.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- The children a term evaluates in its own context. -/
def reachKids : program.Term S → List Usize
  | .Apply _ _ args _ _ => args.val.map (·.2)
  | t => (kidsOf t).map (·.1)

/-- The roots of context `c` are marked in `r`. -/
structure RootsOK (P : program.Program S) (passes : List (Option Usize)) (c : Option Usize)
    (r : List Bool) : Prop where
  params : c = none → ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val,
    (∀ a, pd.default = some a → r[a.val]! = true) ∧ ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, r[a.val]! = true
  results : c = none → ∀ d (hd : d < P.defs.val.length), ∀ rd ∈ P.defs.val[d].results.val,
    r[rd.body.val]! = true
  globals : c = none → ∀ g (hg : g < P.implicits.val.length) a, P.implicits.val[g].root = .Global a →
    r[a.val]! = true
  providers : ∀ d (hd : d < P.defs.val.length), ∀ b ∈ P.defs.val[d].providers.val, ctxOf passes b.1 = c →
    r[b.2.val]! = true
  provides : ∀ t (ht : t < P.terms.val.length) d nm args provides callees, P.terms.val[t] = .Apply d nm args provides callees →
    ∀ b ∈ provides.val, ctxOf passes b.1 = c → r[b.2.val]! = true
  origins : c = none → ∀ d (hd : d < P.defs.val.length), ∀ pd ∈ P.defs.val[d].params.val, ∀ a,
    pd.origin = some a → r[a.val]! = true
  scales : c = none → ∀ f (hf : f < P.families.val.length) (u : Nat) a,
    P.families.val[f].units.val[u]? = some (.Term a) → r[a.val]! = true

/-- The terms marked in `r` are those context `c` evaluates: its roots, and what every
marked term evaluates in the same context. -/
structure ReachOK (P : program.Program S) (passes : List (Option Usize)) (c : Option Usize)
    (r : List Bool) : Prop where
  len : r.length = P.terms.val.length
  roots : RootsOK P passes c r
  closed : ∀ t (ht : t < P.terms.val.length), r[t]! = true → ∀ x ∈ reachKids P.terms.val[t], r[x.val]! = true

/-! ## Marking -/

/-- `r'` keeps every mark of `r`. -/
def Grows (r r' : List Bool) : Prop := r'.length = r.length ∧ ∀ a : Nat, r[a]! = true → r'[a]! = true

theorem grows_refl (r : List Bool) : Grows r r := ⟨rfl, fun _ h => h⟩

theorem grows_trans {r1 r2 r3 : List Bool} (h1 : Grows r1 r2) (h2 : Grows r2 r3) : Grows r1 r3 :=
  ⟨h2.1.trans h1.1, fun a h => h2.2 a (h1.2 a h)⟩

theorem set_true_get (l : List Bool) (t a : Nat) : (l.set t true)[a]! = true ↔ l[a]! = true ∨ (a = t ∧ t < l.length) := by
  by_cases ha : a < l.length
  · have ha' : a < (l.set t true).length := by simp; omega
    rw [get!_eq _ _ ha', get!_eq _ _ ha, List.getElem_set]
    by_cases hta : t = a
    · subst hta; simp [ha]
    · simp [hta, Ne.symm hta]
  · simp [ha]
    intro h
    omega

theorem mark_spec (r : alloc.vec.Vec Bool) (t : Usize) (ht : t.val < r.val.length) :
    ∃ r', check.mark r t = ok r' ∧ Grows r.val r'.val ∧ r'.val[t.val]! = true ∧
      ∀ a, r'.val[a]! = true → r.val[a]! = true ∨ a = t.val := by
  refine ⟨Aeneas.Std.alloc.vec.Vec.set r t true, by simp [check.mark, vec_index_mut _ _ ht], ?_, ?_, ?_⟩
  · refine ⟨by simp, fun a h => ?_⟩
    rw [set_val, set_true_get]; exact Or.inl h
  · rw [set_val, set_true_get]; exact Or.inr ⟨rfl, ht⟩
  · intro a h
    rw [set_val, set_true_get] at h
    rcases h with h | ⟨rfl, -⟩
    · exact Or.inl h
    · exact Or.inr rfl

theorem mark_terms_spec (r : alloc.vec.Vec Bool) (ts : Slice Usize) (ha : ∀ a ∈ ts.val, a.val < r.val.length) :
    ∃ r', check.mark_terms r ts = ok r' ∧ Grows r.val r'.val ∧ ∀ a ∈ ts.val, r'.val[a.val]! = true := by
  unfold check.mark_terms check.mark_terms_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_terms_loop.body p.1 p.2) ts id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧ ∀ a ∈ ts.val.take i, x.val[a.val]! = true)
    (by
      intro i x hi ⟨h1, h2⟩
      have hal : ts.val[i].val < x.val.length := by rw [h1.1]; exact ha _ (List.getElem_mem hi)
      obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x ts.val[i] hal
      refine ⟨y, by simp [check.mark_terms_loop.body, next_lt ts i hi, hy], grows_trans h1 hy1, fun a ham => ?_⟩
      rcases (mem_take_succ ts.val i hi a).1 ham with ham | rfl
      · exact hy1.2 _ (h2 a ham)
      · exact hy2)
    (by intro i st hi; simp [check.mark_terms_loop.body, next_ge ts i hi])
    0 r ⟨grows_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun a h => hi.2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem mark_preds_spec (r : alloc.vec.Vec Bool) (preds : Slice program.Pred)
    (ha : ∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, a.val < r.val.length) :
    ∃ r', check.mark_preds r preds = ok r' ∧ Grows r.val r'.val ∧
      ∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, r'.val[a.val]! = true := by
  unfold check.mark_preds check.mark_preds_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_preds_loop.body p.1 p.2) preds id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧
      ∀ pr ∈ preds.val.take i, ∀ a ∈ predTerms pr, x.val[a.val]! = true)
    (by
      intro i x hi ⟨h1, h2⟩
      have hak : ∀ a ∈ predTerms preds.val[i], a.val < x.val.length := fun a h => by
        rw [h1.1]; exact ha _ (List.getElem_mem hi) a h
      have fin : ∀ y : alloc.vec.Vec Bool, Grows x.val y.val → (∀ a ∈ predTerms preds.val[i], y.val[a.val]! = true) →
          Grows r.val y.val ∧ ∀ pr ∈ preds.val.take (i + 1), ∀ a ∈ predTerms pr, y.val[a.val]! = true := by
        intro y hy1 hy2
        refine ⟨grows_trans h1 hy1, fun pr hpr => ?_⟩
        rcases (mem_take_succ preds.val i hi pr).1 hpr with hpr | rfl
        · exact fun a h => hy1.2 _ (h2 pr hpr a h)
        · exact hy2
      simp only [check.mark_preds_loop.body, next_lt preds i hi, bind_ok]
      rcases hp : preds.val[i] with a | a | ts
      · rw [hp] at hak fin
        obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a (hak a (by simp [predTerms]))
        exact ⟨y, by simp [hy], fin y hy1 (fun a' h => by simp [predTerms] at h; subst h; exact hy2)⟩
      · rw [hp] at hak fin
        obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a (hak a (by simp [predTerms]))
        exact ⟨y, by simp [hy], fin y hy1 (fun a' h => by simp [predTerms] at h; subst h; exact hy2)⟩
      · rw [hp] at hak fin
        obtain ⟨y, hy, hy1, hy2⟩ := mark_terms_spec x (alloc.vec.Vec.deref ts)
          (fun a h => hak a (by simpa [predTerms] using h))
        exact ⟨y, by simp [hy], fin y hy1 (fun a h => hy2 a (by simpa [predTerms] using h))⟩)
    (by intro i st hi; simp [check.mark_preds_loop.body, next_ge preds i hi])
    0 r ⟨grows_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun a h => hi.2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem mark_params_spec (r : alloc.vec.Vec Bool) (params : Slice program.ParamDecl)
    (ha : ∀ pd ∈ params.val, (∀ a, pd.default = some a → a.val < r.val.length) ∧
      ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, a.val < r.val.length)
    (ho : ∀ pd ∈ params.val, ∀ a, pd.origin = some a → a.val < r.val.length) :
    ∃ r', check.mark_params r params = ok r' ∧ Grows r.val r'.val ∧ (∀ pd ∈ params.val,
      (∀ a, pd.default = some a → r'.val[a.val]! = true) ∧
        ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, r'.val[a.val]! = true) ∧
      ∀ pd ∈ params.val, ∀ a, pd.origin = some a → r'.val[a.val]! = true := by
  unfold check.mark_params check.mark_params_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_params_loop.body p.1 p.2) params id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧ (∀ pd ∈ params.val.take i,
      (∀ a, pd.default = some a → x.val[a.val]! = true) ∧
        ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, x.val[a.val]! = true) ∧
      ∀ pd ∈ params.val.take i, ∀ a, pd.origin = some a → x.val[a.val]! = true)
    (by
      intro i x hi ⟨h1, h2, h2o⟩
      have hak := ha _ (List.getElem_mem hi)
      have hok := ho _ (List.getElem_mem hi)
      generalize hpe : params.val[i] = pd at hak hok
      have fin : ∀ y z w : alloc.vec.Vec Bool, Grows x.val y.val → (∀ a, pd.default = some a → y.val[a.val]! = true) →
          Grows y.val z.val → (∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, z.val[a.val]! = true) →
          Grows z.val w.val → (∀ a, pd.origin = some a → w.val[a.val]! = true) →
          Grows r.val w.val ∧ (∀ pd' ∈ params.val.take (i + 1),
            (∀ a, pd'.default = some a → w.val[a.val]! = true) ∧
              ∀ pr ∈ pd'.preds.val, ∀ a ∈ predTerms pr, w.val[a.val]! = true) ∧
            ∀ pd' ∈ params.val.take (i + 1), ∀ a, pd'.origin = some a → w.val[a.val]! = true := by
        intro y z w hy1 hy2 hz1 hz2 hw1 hw2
        refine ⟨grows_trans h1 (grows_trans hy1 (grows_trans hz1 hw1)), fun pd' hpd => ?_, fun pd' hpd => ?_⟩
        · rcases (mem_take_succ params.val i hi pd').1 hpd with hpd | rfl
          · obtain ⟨q1, q2⟩ := h2 pd' hpd
            exact ⟨fun a h => hw1.2 _ (hz1.2 _ (hy1.2 _ (q1 a h))),
              fun pr h a ha => hw1.2 _ (hz1.2 _ (hy1.2 _ (q2 pr h a ha)))⟩
          · rw [hpe]; exact ⟨fun a h => hw1.2 _ (hz1.2 _ (hy2 a h)), fun pr h a ha => hw1.2 _ (hz2 pr h a ha)⟩
        · rcases (mem_take_succ params.val i hi pd').1 hpd with hpd | rfl
          · exact fun a h => hw1.2 _ (hz1.2 _ (hy1.2 _ (h2o pd' hpd a h)))
          · rw [hpe]; exact hw2
      have orig : ∀ z : alloc.vec.Vec Bool, z.val.length = r.val.length →
          ∃ w, ((match pd.origin with
            | none => ok (cont (({ slice := params, i := i + 1 } : core.slice.iter.Iter program.ParamDecl), z))
            | some a => do
              let reach3 ← check.mark z a
              ok (cont (({ slice := params, i := i + 1 } : core.slice.iter.Iter program.ParamDecl), reach3))) :
              Result (ControlFlow (core.slice.iter.Iter program.ParamDecl × alloc.vec.Vec Bool) (alloc.vec.Vec Bool))) =
            ok (cont (⟨params, i + 1⟩, w)) ∧ Grows z.val w.val ∧ ∀ a, pd.origin = some a → w.val[a.val]! = true := by
        intro z hzl
        rcases hor : pd.origin with _ | a
        · exact ⟨z, rfl, grows_refl _, fun a h => by cases h⟩
        · obtain ⟨w, hw, hw1, hw2, -⟩ := mark_spec z a (by rw [hzl]; exact hok a hor)
          exact ⟨w, by simp [hw], hw1, fun a' h => by cases h; exact hw2⟩
      simp only [check.mark_params_loop.body, next_lt params i hi, bind_ok, hpe]
      rcases hdf : pd.default with _ | a
      · obtain ⟨z, hz, hz1, hz2⟩ := mark_preds_spec x (alloc.vec.Vec.deref pd.preds)
          (fun pr h a ha => by rw [h1.1]; exact hak.2 pr (by simpa using h) a ha)
        obtain ⟨w, hw, hw1, hw2⟩ := orig z (by rw [hz1.1, h1.1])
        exact ⟨w, by simp [hz, hdf]; exact hw, fin x z w (grows_refl _) (fun a h => by rw [hdf] at h; cases h) hz1
          (fun pr h => hz2 pr (by simpa using h)) hw1 hw2⟩
      · obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a (by rw [h1.1]; exact hak.1 a hdf)
        obtain ⟨z, hz, hz1, hz2⟩ := mark_preds_spec y (alloc.vec.Vec.deref pd.preds)
          (fun pr h a ha => by rw [hy1.1, h1.1]; exact hak.2 pr (by simpa using h) a ha)
        obtain ⟨w, hw, hw1, hw2⟩ := orig z (by rw [hz1.1, hy1.1, h1.1])
        exact ⟨w, by simp [hy, hz, hdf]; exact hw, fin y z w hy1 (fun a' h => by rw [hdf] at h; cases h; exact hy2) hz1
          (fun pr h => hz2 pr (by simpa using h)) hw1 hw2⟩)
    (by intro i st hi; simp [check.mark_params_loop.body, next_ge params i hi])
    0 r ⟨grows_refl _, by simp, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun a h => hi.2.1 a (by rwa [List.take_of_length_le (Nat.le_refl _)]),
    fun a h => hi.2.2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem mark_scales_spec (r : alloc.vec.Vec Bool) (units : Slice (program.Scale S))
    (ha : ∀ (u : Nat) a, units.val[u]? = some (.Term a) → a.val < r.val.length) :
    ∃ r', check.mark_scales r units = ok r' ∧ Grows r.val r'.val ∧
      ∀ (u : Nat) a, units.val[u]? = some (.Term a) → r'.val[a.val]! = true := by
  unfold check.mark_scales check.mark_scales_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_scales_loop.body p.1 p.2) units id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧
      ∀ (u : Nat) a, u < i → units.val[u]? = some (.Term a) → x.val[a.val]! = true)
    (by
      intro i x hi ⟨h1, h2⟩
      rcases hsc : units.val[i] with s | a
      · refine ⟨x, by simp [check.mark_scales_loop.body, next_lt units i hi, hsc], h1, fun u a hu hua => ?_⟩
        by_cases hui : u < i
        · exact h2 u a hui hua
        · have : u = i := by omega
          subst this; rw [List.getElem?_eq_getElem hi, hsc] at hua; cases hua
      · have hal : a.val < x.val.length := by
          rw [h1.1]; exact ha i a (by rw [List.getElem?_eq_getElem hi, hsc])
        obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a hal
        refine ⟨y, by simp [check.mark_scales_loop.body, next_lt units i hi, hsc, hy], grows_trans h1 hy1,
          fun u a' hu hua => ?_⟩
        by_cases hui : u < i
        · exact hy1.2 _ (h2 u a' hui hua)
        · have : u = i := by omega
          subst this; rw [List.getElem?_eq_getElem hi, hsc] at hua; cases hua; exact hy2)
    (by intro i st hi; simp [check.mark_scales_loop.body, next_ge units i hi])
    0 r ⟨grows_refl _, fun u a hu => by omega⟩ (Nat.zero_le _)
  refine ⟨st, hl, hi.1, fun u a hua => hi.2 u a ?_ hua⟩
  exact (List.getElem?_eq_some_iff.1 hua).1

theorem mark_results_spec (r : alloc.vec.Vec Bool) (results : Slice program.ResultDecl)
    (ha : ∀ rd ∈ results.val, rd.body.val < r.val.length) :
    ∃ r', check.mark_results r results = ok r' ∧ Grows r.val r'.val ∧
      ∀ rd ∈ results.val, r'.val[rd.body.val]! = true := by
  unfold check.mark_results check.mark_results_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_results_loop.body p.1 p.2) results id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧ ∀ rd ∈ results.val.take i, x.val[rd.body.val]! = true)
    (by
      intro i x hi ⟨h1, h2⟩
      have hal : results.val[i].body.val < x.val.length := by rw [h1.1]; exact ha _ (List.getElem_mem hi)
      obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x results.val[i].body hal
      refine ⟨y, by simp [check.mark_results_loop.body, next_lt results i hi, hy], grows_trans h1 hy1,
        fun rd hrd => ?_⟩
      rcases (mem_take_succ results.val i hi rd).1 hrd with hrd | rfl
      · exact hy1.2 _ (h2 rd hrd)
      · exact hy2)
    (by intro i st hi; simp [check.mark_results_loop.body, next_ge results i hi])
    0 r ⟨grows_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun a h => hi.2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem mark_bindings_spec (r : alloc.vec.Vec Bool) (bs : Slice (Usize × Usize)) (passes : Slice (Option Usize))
    (c : Option Usize) (ha : ∀ b ∈ bs.val, b.1.val < passes.val.length ∧ b.2.val < r.val.length) :
    ∃ r', check.mark_bindings r bs passes c = ok r' ∧ Grows r.val r'.val ∧
      ∀ b ∈ bs.val, ctxOf passes.val b.1 = c → r'.val[b.2.val]! = true := by
  unfold check.mark_bindings check.mark_bindings_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.mark_bindings_loop.body passes c p.1 p.2) bs id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧
      ∀ b ∈ bs.val.take i, ctxOf passes.val b.1 = c → x.val[b.2.val]! = true)
    (by
      intro i x hi ⟨h1, h2⟩
      have hb := ha _ (List.getElem_mem hi)
      rcases hbe : bs.val[i] with ⟨g, a⟩
      rw [hbe] at hb
      have hg1 : g.val < passes.val.length := hb.1
      simp only [check.mark_bindings_loop.body, next_lt bs i hi, bind_ok, hbe]
      by_cases hc : ctxOf passes.val g = c
      · obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a (by rw [h1.1]; exact hb.2)
        refine ⟨y, by simp [ctx_of_eq passes g hg1, same_ctx_eq, hc, hy], grows_trans h1 hy1, fun b hbm hbc => ?_⟩
        rcases (mem_take_succ bs.val i hi b).1 hbm with hbm | rfl
        · exact hy1.2 _ (h2 b hbm hbc)
        · rw [hbe]; exact hy2
      · refine ⟨x, by simp [ctx_of_eq passes g hg1, same_ctx_eq, hc], h1, fun b hbm hbc => ?_⟩
        rcases (mem_take_succ bs.val i hi b).1 hbm with hbm | rfl
        · exact h2 b hbm hbc
        · rw [hbe] at hbc; exact absurd hbc hc)
    (by intro i st hi; simp [check.mark_bindings_loop.body, next_ge bs i hi])
    0 r ⟨grows_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun a h => hi.2 a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem roots_grow {P : program.Program S} {passes : List (Option Usize)} {c : Option Usize}
    {r r' : List Bool} (h : RootsOK P passes c r) (hg : Grows r r') : RootsOK P passes c r' :=
  ⟨fun hc d hd pd hpd => ⟨fun a ha => hg.2 _ ((h.params hc d hd pd hpd).1 a ha),
      fun pr hpr a ha => hg.2 _ ((h.params hc d hd pd hpd).2 pr hpr a ha)⟩,
    fun hc d hd rd hrd => hg.2 _ (h.results hc d hd rd hrd),
    fun hc g hg' a ha => hg.2 _ (h.globals hc g hg' a ha),
    fun d hd b hb hc => hg.2 _ (h.providers d hd b hb hc),
    fun t ht d nm args provides callees he b hb hc => hg.2 _ (h.provides t ht d nm args provides callees he b hb hc),
    fun hc d hd pd hpd a ha => hg.2 _ (h.origins hc d hd pd hpd a ha),
    fun hc f hf u a ha => hg.2 _ (h.scales hc f hf u a ha)⟩

theorem roots_of_spec (P : program.Program S) (hpre : FactsPre P) (passes : Slice (Option Usize))
    (hp : passes.val.length = P.implicits.val.length) (c : Option Usize) :
    ∃ r, check.roots_of P passes c = ok r ∧ r.val.length = P.terms.val.length ∧ RootsOK P passes.val c r.val := by
  unfold check.roots_of check.roots_of_loop0 check.roots_of_loop1 check.roots_of_loop2 check.roots_of_loop3
  have hz : alloc.vec.from_elem core.clone.CloneBool false (alloc.vec.Vec.len P.terms) =
      ok (alloc.vec.Vec.from (List.replicate P.terms.val.length false) (by simp)) := by
    unfold alloc.vec.from_elem
    simp [list_clone_eq (show LawfulClone core.clone.CloneBool from fun _ => rfl)]
  simp only [hz, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  generalize hr0 : (alloc.vec.Vec.from (List.replicate P.terms.val.length false) _ : alloc.vec.Vec Bool) = r0
  have hr0l : r0.val.length = P.terms.val.length := by rw [← hr0]; simp
  -- definitions
  obtain ⟨r1, hl1, hi1⟩ := slice_inv (fun p => check.roots_of_loop0.body passes c p.1 p.2)
    (alloc.vec.Vec.deref P.defs) id
    (fun k (x : alloc.vec.Vec Bool) => Grows r0.val x.val ∧ ∀ d (hd' : d < k) (hd : d < P.defs.val.length),
      (c = none → ∀ pd ∈ P.defs.val[d].params.val, ((∀ a, pd.default = some a → x.val[a.val]! = true) ∧
        ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, x.val[a.val]! = true) ∧
        ∀ a, pd.origin = some a → x.val[a.val]! = true) ∧
      (c = none → ∀ rd ∈ P.defs.val[d].results.val, x.val[rd.body.val]! = true) ∧
      ∀ b ∈ P.defs.val[d].providers.val, ctxOf passes.val b.1 = c → x.val[b.2.val]! = true)
    (by
      intro k x hk ⟨h1, h2⟩
      have hk' : k < P.defs.val.length := by simpa using hk
      have hxl : x.val.length = P.terms.val.length := by rw [h1.1, hr0l]
      have hdef : (alloc.vec.Vec.deref P.defs).val[k] = P.defs.val[k] := by simp
      have fin : ∀ y z : alloc.vec.Vec Bool, Grows x.val y.val → Grows y.val z.val →
          (c = none → ∀ pd ∈ P.defs.val[k].params.val, ((∀ a, pd.default = some a → y.val[a.val]! = true) ∧
            ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, y.val[a.val]! = true) ∧
            ∀ a, pd.origin = some a → y.val[a.val]! = true) →
          (c = none → ∀ rd ∈ P.defs.val[k].results.val, y.val[rd.body.val]! = true) →
          (∀ b ∈ P.defs.val[k].providers.val, ctxOf passes.val b.1 = c → z.val[b.2.val]! = true) →
          Grows r0.val z.val ∧ ∀ d (hd' : d < k + 1) (hd : d < P.defs.val.length),
            (c = none → ∀ pd ∈ P.defs.val[d].params.val, ((∀ a, pd.default = some a → z.val[a.val]! = true) ∧
              ∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, z.val[a.val]! = true) ∧
              ∀ a, pd.origin = some a → z.val[a.val]! = true) ∧
            (c = none → ∀ rd ∈ P.defs.val[d].results.val, z.val[rd.body.val]! = true) ∧
            ∀ b ∈ P.defs.val[d].providers.val, ctxOf passes.val b.1 = c → z.val[b.2.val]! = true := by
        intro y z hy hz q1 q2 q3
        refine ⟨grows_trans h1 (grows_trans hy hz), fun d hd1 hd2 => ?_⟩
        by_cases hdk : d < k
        · obtain ⟨p1, p2, p3⟩ := h2 d hdk hd2
          refine ⟨fun hc pd hpd => ⟨⟨fun a ha => hz.2 _ (hy.2 _ ((p1 hc pd hpd).1.1 a ha)),
            fun pr hpr a ha => hz.2 _ (hy.2 _ ((p1 hc pd hpd).1.2 pr hpr a ha))⟩,
            fun a ha => hz.2 _ (hy.2 _ ((p1 hc pd hpd).2 a ha))⟩,
            fun hc rd hrd => hz.2 _ (hy.2 _ (p2 hc rd hrd)), fun b hb hc => hz.2 _ (hy.2 _ (p3 b hb hc))⟩
        · have : d = k := by omega
          subst this
          exact ⟨fun hc pd hpd => ⟨⟨fun a ha => hz.2 _ ((q1 hc pd hpd).1.1 a ha),
            fun pr hpr a ha => hz.2 _ ((q1 hc pd hpd).1.2 pr hpr a ha)⟩,
            fun a ha => hz.2 _ ((q1 hc pd hpd).2 a ha)⟩,
            fun hc rd hrd => hz.2 _ (q2 hc rd hrd), q3⟩
      have hprov : ∀ y : alloc.vec.Vec Bool, y.val.length = P.terms.val.length →
          ∃ z, check.mark_bindings y (alloc.vec.Vec.deref P.defs.val[k].providers) passes c = ok z ∧
            Grows y.val z.val ∧ ∀ b ∈ P.defs.val[k].providers.val, ctxOf passes.val b.1 = c → z.val[b.2.val]! = true := by
        intro y hyl
        obtain ⟨z, hz, hz1, hz2⟩ := mark_bindings_spec y (alloc.vec.Vec.deref P.defs.val[k].providers) passes c
          (fun b hb => by
            have := hpre.providers k hk' b (by simpa using hb)
            exact ⟨by omega, by omega⟩)
        exact ⟨z, hz, hz1, fun b hb => hz2 b (by simpa using hb)⟩
      simp only [check.roots_of_loop0.body, next_lt _ k hk, bind_ok, hdef, same_ctx_eq]
      by_cases hc : c = none
      · subst hc
        obtain ⟨y1, hy1, hy11, hy12, hy13⟩ := mark_params_spec x (alloc.vec.Vec.deref P.defs.val[k].params)
          (fun pd hpd => by
            have := hpre.params k hk' pd (by simpa using hpd)
            exact ⟨fun a ha => by have := this.1 a ha; omega, fun pr hpr a ha => by
              have := this.2 pr hpr a ha; omega⟩)
          (fun pd hpd a ha => by have := hpre.origins k hk' pd (by simpa using hpd) a ha; omega)
        obtain ⟨y2, hy2, hy21, hy22⟩ := mark_results_spec y1 (alloc.vec.Vec.deref P.defs.val[k].results)
          (fun rd hrd => by
            have := hpre.results k hk' rd (by simpa using hrd)
            rw [hy11.1]; omega)
        obtain ⟨z, hz, hz1, hz2⟩ := hprov y2 (by rw [hy21.1, hy11.1, hxl])
        refine ⟨z, by simp [hy1, hy2, hz], fin y2 z (grows_trans hy11 hy21) hz1
          (fun _ pd hpd => ⟨⟨fun a ha => hy21.2 _ ((hy12 pd (by simpa using hpd)).1 a ha),
            fun pr hpr a ha => hy21.2 _ ((hy12 pd (by simpa using hpd)).2 pr hpr a ha)⟩,
            fun a ha => hy21.2 _ (hy13 pd (by simpa using hpd) a ha)⟩)
          (fun _ rd hrd => hy22 rd (by simpa using hrd)) hz2⟩
      · obtain ⟨z, hz, hz1, hz2⟩ := hprov x hxl
        refine ⟨z, by simp [hc, hz], fin x z (grows_refl _) hz1 (fun h => absurd h hc) (fun h => absurd h hc) hz2⟩)
    (by intro k x hk; simp [check.roots_of_loop0.body, next_ge _ k hk])
    0 r0 ⟨grows_refl _, fun d hd => by omega⟩ (Nat.zero_le _)
  -- implicits
  obtain ⟨r2, hl2, hi2⟩ := slice_inv (fun p => check.roots_of_loop1.body c p.1 p.2)
    (alloc.vec.Vec.deref P.implicits) id
    (fun k (x : alloc.vec.Vec Bool) => Grows r1.val x.val ∧ ∀ g (hg' : g < k) (hg : g < P.implicits.val.length) a,
      c = none → P.implicits.val[g].root = .Global a → x.val[a.val]! = true)
    (by
      intro k x hk ⟨h1, h2⟩
      have hk' : k < P.implicits.val.length := by simpa using hk
      have hxl : x.val.length = P.terms.val.length := by rw [h1.1, hi1.1.1, hr0l]
      have himp : (alloc.vec.Vec.deref P.implicits).val[k] = P.implicits.val[k] := by simp
      simp only [check.roots_of_loop1.body, next_lt _ k hk, bind_ok, himp, same_ctx_eq]
      by_cases hc : c = none
      · subst hc
        rcases hroot : P.implicits.val[k].root with _ | _ | a
        · refine ⟨x, by simp [hroot], h1, fun g hg1 hg2 a' _ ha' => ?_⟩
          by_cases hgk : g < k
          · exact h2 g hgk hg2 a' rfl ha'
          · have : g = k := by omega
            subst this; rw [hroot] at ha'; cases ha'
        · refine ⟨x, by simp [hroot], h1, fun g hg1 hg2 a' _ ha' => ?_⟩
          by_cases hgk : g < k
          · exact h2 g hgk hg2 a' rfl ha'
          · have : g = k := by omega
            subst this; rw [hroot] at ha'; cases ha'
        · obtain ⟨y, hy, hy1, hy2, -⟩ := mark_spec x a (by rw [hxl]; exact hpre.globals k hk' a hroot)
          refine ⟨y, by simp [hroot, hy], grows_trans h1 hy1, fun g hg1 hg2 a' _ ha' => ?_⟩
          by_cases hgk : g < k
          · exact hy1.2 _ (h2 g hgk hg2 a' rfl ha')
          · have : g = k := by omega
            subst this; rw [hroot] at ha'; cases ha'; exact hy2
      · refine ⟨x, by simp [hc], h1, fun g hg1 hg2 a' hc' _ => absurd hc' hc⟩)
    (by intro k x hk; simp [check.roots_of_loop1.body, next_ge _ k hk])
    0 r1 ⟨grows_refl _, fun g hg => by omega⟩ (Nat.zero_le _)
  -- families
  obtain ⟨r2f, hl2f, hi2f⟩ := slice_inv (fun p => check.roots_of_loop2.body c p.1 p.2)
    (alloc.vec.Vec.deref P.families) id
    (fun k (x : alloc.vec.Vec Bool) => Grows r2.val x.val ∧ ∀ f (hf' : f < k) (hf : f < P.families.val.length)
      (u : Nat) a, c = none → P.families.val[f].units.val[u]? = some (.Term a) → x.val[a.val]! = true)
    (by
      intro k x hk ⟨h1, h2⟩
      have hk' : k < P.families.val.length := by simpa using hk
      have hxl : x.val.length = P.terms.val.length := by rw [h1.1, hi2.1.1, hi1.1.1, hr0l]
      have hfam : (alloc.vec.Vec.deref P.families).val[k] = P.families.val[k] := by simp
      simp only [check.roots_of_loop2.body, next_lt _ k hk, bind_ok, hfam, same_ctx_eq]
      by_cases hc : c = none
      · subst hc
        obtain ⟨y, hy, hy1, hy2⟩ := mark_scales_spec x (alloc.vec.Vec.deref P.families.val[k].units)
          (fun u a hua => by have := (hpre.families k hk').2 u a (by simpa using hua); omega)
        refine ⟨y, by simp [hy], grows_trans h1 hy1, fun f hf1 hf2 u a _ hua => ?_⟩
        by_cases hfk : f < k
        · exact hy1.2 _ (h2 f hfk hf2 u a rfl hua)
        · have : f = k := by omega
          subst this; exact hy2 u a (by simpa using hua)
      · refine ⟨x, by simp [hc], h1, fun f hf1 hf2 u a hc' _ => absurd hc' hc⟩)
    (by intro k x hk; simp [check.roots_of_loop2.body, next_ge _ k hk])
    0 r2 ⟨grows_refl _, fun f hf => by omega⟩ (Nat.zero_le _)
  -- terms
  obtain ⟨r3, hl3, hi3⟩ := slice_inv (fun p => check.roots_of_loop3.body passes c p.1 p.2)
    (alloc.vec.Vec.deref P.terms) id
    (fun k (x : alloc.vec.Vec Bool) => Grows r2f.val x.val ∧ ∀ t (ht' : t < k) (ht : t < P.terms.val.length)
      d nm args provides callees, P.terms.val[t] = .Apply d nm args provides callees →
      ∀ b ∈ provides.val, ctxOf passes.val b.1 = c → x.val[b.2.val]! = true)
    (by
      intro k x hk ⟨h1, h2⟩
      have hk' : k < P.terms.val.length := by simpa using hk
      have hxl : x.val.length = P.terms.val.length := by rw [h1.1, hi2f.1.1, hi2.1.1, hi1.1.1, hr0l]
      have hget : (alloc.vec.Vec.deref P.terms).val[k] = P.terms.val[k] := by simp
      simp only [check.roots_of_loop3.body, next_lt _ k hk, bind_ok, hget]
      rcases hte : P.terms.val[k] with _ | _ | _ | _ | _ | _ | _ | ⟨d, nm, args, provides, callees⟩
      all_goals try exact ⟨x, rfl, h1, fun t ht1 ht2 d nm args provides callees he => by
        by_cases htk : t < k
        · exact h2 t htk ht2 d nm args provides callees he
        · have : t = k := by omega
          subst this; rw [hte] at he; cases he⟩
      obtain ⟨-, -, hpv⟩ := hpre.applies k hk' d nm args provides callees hte
      obtain ⟨y, hy, hy1, hy2⟩ := mark_bindings_spec x (alloc.vec.Vec.deref provides) passes c
        (fun b hb => by have := hpv b (by simpa using hb); exact ⟨by omega, by omega⟩)
      refine ⟨y, by simp [hy], grows_trans h1 hy1, fun t ht1 ht2 d' nm' args' provides' callees' he => ?_⟩
      by_cases htk : t < k
      · exact fun b hb hc => hy1.2 _ (h2 t htk ht2 d' nm' args' provides' callees' he b hb hc)
      · have : t = k := by omega
        subst this
        rw [hte] at he
        simp only [program.Term.Apply.injEq] at he
        obtain ⟨-, -, -, rfl, -⟩ := he
        exact fun b hb hc => hy2 b (by simpa using hb) hc)
    (by intro k x hk; simp [check.roots_of_loop3.body, next_ge _ k hk])
    0 r2f ⟨grows_refl _, fun t ht => by omega⟩ (Nat.zero_le _)
  refine ⟨r3, ?_, by rw [hi3.1.1, hi2f.1.1, hi2.1.1, hi1.1.1, hr0l], ?_⟩
  · simp only [hl1, id, bind_ok, hl2, hl2f, hl3]
  · have g3 := hi3.1
    have g23 := grows_trans hi2f.1 g3
    have g13 := grows_trans hi2.1 g23
    refine ⟨fun hc d hd pd hpd => ?_, fun hc d hd rd hrd => g13.2 _ ((hi1.2 d (by simpa using hd) hd).2.1 hc rd hrd),
      fun hc g hg a ha => g23.2 _ (hi2.2 g (by simpa using hg) hg a hc ha),
      fun d hd b hb hc => g13.2 _ ((hi1.2 d (by simpa using hd) hd).2.2 b hb hc),
      fun t ht d nm args provides callees he b hb hc => hi3.2 t (by simpa using ht) ht d nm args provides callees he b hb hc,
      fun hc d hd pd hpd a ha => g13.2 _ (((hi1.2 d (by simpa using hd) hd).1 hc pd hpd).2 a ha),
      fun hc f hf u a ha => g3.2 _ (hi2f.2 f (by simpa using hf) hf u a hc ha)⟩
    obtain ⟨p1, p2⟩ := ((hi1.2 d (by simpa using hd) hd).1 hc pd hpd).1
    exact ⟨fun a ha => g13.2 _ (p1 a ha), fun pr hpr a ha => g13.2 _ (p2 pr hpr a ha)⟩

/-! ## Reaching -/

/-- Marking every kid in `kids` (`check.mark_children`'s loops). -/
theorem mark_kids_loop
    (body : core.slice.iter.Iter Kid × alloc.vec.Vec Bool →
      Result (ControlFlow (core.slice.iter.Iter Kid × alloc.vec.Vec Bool) (alloc.vec.Vec Bool)))
    (kids : Slice Kid) (r : alloc.vec.Vec Bool)
    (hb : ∀ i (h : i < kids.val.length) x, body (⟨kids, i⟩, x) =
      (do let y ← check.mark x kids.val[i].1; ok (cont (⟨kids, i + 1⟩, y))))
    (hd : ∀ i x, kids.val.length ≤ i → body (⟨kids, i⟩, x) = ok (done x))
    (ha : ∀ k ∈ kids.val, k.1.val < r.val.length) :
    ∃ r', loop body (⟨kids, 0⟩, r) = ok r' ∧ Grows r.val r'.val ∧ (∀ k ∈ kids.val, r'.val[k.1.val]! = true) ∧
      ∀ a, r'.val[a]! = true → r.val[a]! = true ∨ ∃ k ∈ kids.val, k.1.val = a := by
  obtain ⟨st, hl, hi⟩ := slice_inv body kids id
    (fun i (x : alloc.vec.Vec Bool) => Grows r.val x.val ∧ (∀ k ∈ kids.val.take i, x.val[k.1.val]! = true) ∧
      ∀ a, x.val[a]! = true → r.val[a]! = true ∨ ∃ k ∈ kids.val.take i, k.1.val = a)
    (by
      intro i x hi ⟨h1, h2, h3⟩
      have hal : kids.val[i].1.val < x.val.length := by rw [h1.1]; exact ha _ (List.getElem_mem hi)
      obtain ⟨y, hy, hy1, hy2, hy3⟩ := mark_spec x kids.val[i].1 hal
      refine ⟨y, by rw [hb i hi x, hy, bind_ok], grows_trans h1 hy1, fun k hk => ?_, fun a h => ?_⟩
      · rcases (mem_take_succ kids.val i hi k).1 hk with hk | rfl
        · exact hy1.2 _ (h2 k hk)
        · exact hy2
      · rcases hy3 a h with h | rfl
        · rcases h3 a h with h | ⟨k, hk, hka⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, (mem_take_succ kids.val i hi k).2 (Or.inl hk), hka⟩
        · exact Or.inr ⟨kids.val[i], (mem_take_succ kids.val i hi _).2 (Or.inr rfl), rfl⟩)
    (by intro i x hi; exact hd i x hi)
    0 r ⟨grows_refl _, by simp, fun a h => Or.inl h⟩ (Nat.zero_le _)
  refine ⟨st, hl, hi.1, fun k hk => hi.2.1 k (by rwa [List.take_of_length_le (Nat.le_refl _)]), fun a h => ?_⟩
  rcases hi.2.2 a h with h | ⟨k, hk, hka⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, by rwa [List.take_of_length_le (Nat.le_refl _)] at hk, hka⟩

theorem reachKids_apply (d nm : Usize) (args provides : alloc.vec.Vec (Usize × Usize)) (callees : alloc.vec.Vec (program.CalleeLit S)) :
    reachKids (program.Term.Apply d nm args provides callees : program.Term S) = args.val.map (·.2) := rfl

theorem reachKids_other (term : program.Term S) (h : ∀ d nm args provides callees, term ≠ .Apply d nm args provides callees) :
    reachKids term = (kidsOf term).map (·.1) := by
  cases term <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

theorem mark_children_spec (r : alloc.vec.Vec Bool) (term : program.Term S) (t : Usize)
    (ha : ∀ k ∈ kidsOf term, k.1.val < r.val.length) :
    ∃ x, check.mark_children r term t = ok x ∧ ∀ r', x = .Ok r' → Grows r.val r'.val ∧
      (∀ k ∈ reachKids term, r'.val[k.val]! = true) ∧
      ∀ a, r'.val[a]! = true → r.val[a]! = true ∨ ∃ k ∈ reachKids term, k.val = a := by
  unfold check.mark_children
  by_cases hap : ∃ d nm args provides callees, term = .Apply d nm args provides callees
  · obtain ⟨d, nm, args, provides, callees, rfl⟩ := hap
    obtain ⟨x, hx, hxv⟩ := kids_pairs_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref args) t
    cases x with
    | Err e => exact ⟨.Err e, by simp [check.is_apply, check.arg_kids, hx], fun r' h => by cases h⟩
    | Ok kids =>
      have hk := hxv kids rfl
      simp at hk
      have hka : ∀ k ∈ (alloc.vec.Vec.deref kids).val, k.1.val < r.val.length := by
        intro k hkm
        simp only [deref_val, hk, List.mem_map] at hkm
        obtain ⟨p, hp, rfl⟩ := hkm
        exact ha (p.2, none) (by simp [kidsOf]; exact Or.inl ⟨p.1, hp⟩)
      obtain ⟨r', hl, h1, h2, h3⟩ := mark_kids_loop (fun p => check.mark_children_loop0.body p.1 p.2)
        (alloc.vec.Vec.deref kids) r
        (by intro i h x; simp [check.mark_children_loop0.body, next_lt _ i h]; rfl)
        (by intro i x h; simp [check.mark_children_loop0.body, next_ge _ i h]) hka
      refine ⟨.Ok r', ?_, fun r'' h => ?_⟩
      · simp only [check.is_apply, check.arg_kids, ite_true, bind_ok, hx, branch_ok,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, check.mark_children_loop0]
        rw [hl, bind_ok]
      cases h
      rw [reachKids_apply]
      refine ⟨h1, fun k hkm => ?_, fun a h => ?_⟩
      · simp only [List.mem_map] at hkm
        obtain ⟨p, hp, rfl⟩ := hkm
        exact h2 (p.2, none) (by simp [hk]; exact ⟨p.1, hp⟩)
      · rcases h3 a h with h | ⟨k, hkm, hka⟩
        · exact Or.inl h
        · simp only [deref_val, hk, List.mem_map] at hkm
          obtain ⟨p, hp, rfl⟩ := hkm
          exact Or.inr ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, hka⟩
  · have hne : ∀ d nm args provides callees, term ≠ .Apply d nm args provides callees := fun d nm args provides callees h =>
      hap ⟨d, nm, args, provides, callees, h⟩
    have hia : check.is_apply term = ok false := by
      cases term <;> first | rfl | exact absurd rfl (hne _ _ _ _ _)
    obtain ⟨x, hx, hxv⟩ := children_spec term t
    cases x with
    | Err e => exact ⟨.Err e, by simp [hia, hx], fun r' h => by cases h⟩
    | Ok kids =>
      have hk := hxv kids rfl
      obtain ⟨r', hl, h1, h2, h3⟩ := mark_kids_loop (fun p => check.mark_children_loop1.body p.1 p.2)
        (alloc.vec.Vec.deref kids) r
        (by intro i h x; simp [check.mark_children_loop1.body, next_lt _ i h]; rfl)
        (by intro i x h; simp [check.mark_children_loop1.body, next_ge _ i h])
        (fun k hkm => ha k (by simpa [hk] using hkm))
      refine ⟨.Ok r', ?_, fun r'' h => ?_⟩
      · simp only [hia, bind_ok, hx, branch_ok, Bool.false_eq_true, ite_false,
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, check.mark_children_loop1]
        rw [hl, bind_ok]
      cases h
      rw [reachKids_other term hne]
      refine ⟨h1, fun k hkm => ?_, fun a h => ?_⟩
      · simp only [List.mem_map] at hkm
        obtain ⟨p, hp, rfl⟩ := hkm
        exact h2 p (by simpa [hk] using hp)
      · rcases h3 a h with h | ⟨k, hkm, hka⟩
        · exact Or.inl h
        · exact Or.inr ⟨k.1, List.mem_map.2 ⟨k, by simpa [hk] using hkm, rfl⟩, hka⟩

/-- The reach so far, after the terms from `k` up: the roots, and closed from `k` up. -/
def ReachInv (P : program.Program S) (r0 : List Bool) (k : Nat) (r : List Bool) : Prop :=
  Grows r0 r ∧ r.length = P.terms.val.length ∧ ∀ t (ht : t < P.terms.val.length), k ≤ t → r[t]! = true →
    ∀ x ∈ reachKids P.terms.val[t], r[x.val]! = true

theorem reach_kids_lt (P : program.Program S) (hpre : FactsPre P) (t : Nat) (ht : t < P.terms.val.length) :
    ∀ x ∈ reachKids P.terms.val[t], x.val < t := by
  intro x hx
  by_cases hap : ∃ d nm args provides callees, P.terms.val[t] = .Apply d nm args provides callees
  · obtain ⟨d, nm, args, provides, callees, he⟩ := hap
    rw [he, reachKids_apply] at hx
    simp only [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ((hpre.applies t ht d nm args provides callees he).2.1 p hp).2
  · rw [reachKids_other _ (fun d nm args provides callees h => hap ⟨d, nm, args, provides, callees, h⟩)] at hx
    simp only [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hpre.kids t ht k hk

theorem reach_of_loop_spec (P : program.Program S) (hpre : FactsPre P) (r0 : List Bool) :
    ∀ n (t : Usize) (st : core.result.Result (alloc.vec.Vec Bool) check.Rejection), t.val = n →
      n ≤ P.terms.val.length → (∀ r, st = .Ok r → ReachInv P r0 n r.val) →
      ∃ x, check.reach_of_loop P.terms P.defs P.implicits P.binders P.names P.families st t = ok x ∧
        ∀ r, x = .Ok r → ReachInv P r0 0 r.val := by
  intro n
  induction n with
  | zero =>
    intro t st ht _ hst
    refine ⟨st, ?_, hst⟩
    unfold check.reach_of_loop
    rw [loop]
    have : ¬ (t > 0#usize) := by simp; scalar_tac
    simp [check.reach_of_loop.body, this]
  | succ n ih =>
    intro t st ht hn hst
    have htp : t > 0#usize := by simp; scalar_tac
    obtain ⟨t1, ht1, ht1v⟩ := usize_sub_ok t 1#usize (by simp; omega)
    have ht1n : t1.val = n := by simp at ht1v; omega
    have hnl : n < P.terms.val.length := by omega
    -- one step
    have step : ∃ st', check.reach_step st P t1 = ok st' ∧ ∀ r, st' = .Ok r → ReachInv P r0 n r.val := by
      cases st with
      | Err e => exact ⟨.Err e, by simp [check.reach_step], fun r h => by cases h⟩
      | Ok r =>
        obtain ⟨h1, h2, h3⟩ := hst r rfl
        have hrl : t1.val < r.val.length := by omega
        have htl : t1.val < P.terms.val.length := by omega
        simp only [check.reach_step, branch_ok, bind_ok, vec_index _ _ hrl]
        by_cases hb : r.val[t1.val] = true
        · simp only [hb, ite_true, vec_index _ _ htl, bind_ok]
          have hka : ∀ k ∈ kidsOf P.terms.val[t1.val], k.1.val < r.val.length := fun k hk => by
            have := hpre.kids t1.val htl k hk; omega
          obtain ⟨x, hx, hxi⟩ := mark_children_spec r P.terms.val[t1.val] t1 hka
          refine ⟨x, hx, fun r' h => ?_⟩
          obtain ⟨g1, g2, g3⟩ := hxi r' h
          refine ⟨grows_trans h1 g1, by rw [g1.1, h2], fun j hj hnj hrj x hx => ?_⟩
          by_cases hjn : j = n
          · subst hjn
            have hj1 : P.terms.val[j] = P.terms.val[t1.val] := by simp [ht1n]
            rw [hj1] at hx
            exact g2 x hx
          · have hj' : n + 1 ≤ j := by omega
            have hrj' : r.val[j]! = true := by
              rcases g3 j hrj with h | ⟨k, hk, hkj⟩
              · exact h
              · have := reach_kids_lt P hpre t1.val htl k hk; omega
            exact g1.2 _ (h3 j hj hj' hrj' x hx)
        · simp only [hb, Bool.false_eq_true, ite_false]
          refine ⟨.Ok r, rfl, fun r' h => ?_⟩
          cases h
          refine ⟨h1, h2, fun j hj hnj hrj => ?_⟩
          by_cases hjn : j = n
          · subst hjn
            rw [← ht1n, get!_eq _ _ hrl] at hrj
            exact absurd hrj hb
          · exact h3 j hj (by omega) hrj
    obtain ⟨st', hs, hsi⟩ := step
    obtain ⟨x, hx, hxi⟩ := ih t1 st' ht1n (by omega) hsi
    refine ⟨x, ?_, hxi⟩
    unfold check.reach_of_loop at hx ⊢
    rw [loop]
    simp [check.reach_of_loop.body, htp, ht1, hs]
    exact hx

theorem reach_of_spec (P : program.Program S) (hpre : FactsPre P) (passes : Slice (Option Usize))
    (hp : passes.val.length = P.implicits.val.length) (c : Option Usize) :
    ∃ x, check.reach_of P passes c = ok x ∧ ∀ r, x = .Ok r → ReachOK P passes.val c r.val := by
  obtain ⟨r0, hr0, hr0l, hr0r⟩ := roots_of_spec P hpre passes hp c
  obtain ⟨x, hx, hxi⟩ := reach_of_loop_spec P hpre r0.val P.terms.val.length (alloc.vec.Vec.len P.terms)
    (.Ok r0) (by simp) (le_refl _) (fun r h => by
      cases h
      exact ⟨grows_refl _, hr0l, fun t ht h1 _ => by omega⟩)
  refine ⟨x, by simp [check.reach_of, hr0, hx], fun r h => ?_⟩
  obtain ⟨g, hl, hc⟩ := hxi r h
  exact ⟨hl, roots_grow hr0r g, fun t ht hrt => hc t ht (Nat.zero_le _) hrt⟩

/-- What `check.pass_reaches` establishes: the reach of every pass-through global's
context, and nothing for the other implicits. -/
structure PassReachOK (P : program.Program S) (passes : List (Option Usize)) (pr : List (alloc.vec.Vec Bool)) :
    Prop where
  len : pr.length = P.implicits.val.length
  none : ∀ (g : Usize), g.val < P.implicits.val.length → passes[g.val]! = none → (pr[g.val]!).val = []
  some : ∀ (g : Usize), g.val < P.implicits.val.length → (passes[g.val]!).isSome = true →
    ReachOK P passes (some g) (pr[g.val]!).val

theorem pass_reaches_spec (P : program.Program S) (hpre : FactsPre P) (passes : Slice (Option Usize))
    (hp : passes.val.length = P.implicits.val.length) :
    ∃ x, check.pass_reaches P passes = ok x ∧ ∀ pr, x = .Ok pr → PassReachOK P passes.val pr.val := by
  unfold check.pass_reaches check.pass_reaches_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.pass_reaches_loop.body P passes p.1 p.2)
    P.implicits.val.length id
    (fun i (out : alloc.vec.Vec (alloc.vec.Vec Bool)) => out.val.length = i ∧
      (∀ (g : Usize), g.val < i → passes.val[g.val]! = none → (out.val[g.val]!).val = []) ∧
      ∀ (g : Usize), g.val < i → (passes.val[g.val]!).isSome = true → ReachOK P passes.val (some g) (out.val[g.val]!).val)
    (by
      intro i out hi ⟨h1, h2, h3⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
      have hip : i.val < passes.val.length := by omega
      have hmax : out.val.length < Usize.max := by have := P.implicits.property; omega
      have fin : ∀ v : alloc.vec.Vec Bool, (passes.val[i.val]! = none → v.val = []) →
          ((passes.val[i.val]!).isSome = true → ReachOK P passes.val (some i) v.val) →
          ∃ w, alloc.vec.Vec.push out v = ok w ∧ w.val.length = i.val + 1 ∧
            (∀ (g : Usize), g.val < i.val + 1 → passes.val[g.val]! = none → (w.val[g.val]!).val = []) ∧
            ∀ (g : Usize), g.val < i.val + 1 → (passes.val[g.val]!).isSome = true →
              ReachOK P passes.val (some g) (w.val[g.val]!).val := by
        intro v hv1 hv2
        obtain ⟨w, hw, hwv⟩ := push_eq out v hmax
        refine ⟨w, hw, by simp [hwv, h1], fun g hg hn => ?_, fun g hg hs => ?_⟩
        · rw [hwv]
          by_cases hgi : g.val < i.val
          · rw [get_append_lt _ _ _ (by omega)]; exact h2 g hgi hn
          · have : g = i := (usize_eq_iff _ _).2 (by omega)
            subst this
            rw [get_len_append _ _ _ h1]; exact hv1 hn
        · rw [hwv]
          by_cases hgi : g.val < i.val
          · rw [get_append_lt _ _ _ (by omega)]; exact h3 g hgi hs
          · have : g = i := (usize_eq_iff _ _).2 (by omega)
            subst this
            rw [get_len_append _ _ _ h1]; exact hv2 hs
      rcases hpi : passes.val[i.val] with _ | rd
      · obtain ⟨w, hw, hw1, hw2, hw3⟩ := fin (alloc.vec.Vec.new Bool) (fun _ => rfl)
          (fun h => by simp [get!_eq _ _ hip, hpi] at h)
        exact ⟨.Ok w, nx, by simp [check.pass_reaches_loop.body, hi, check.pass_reach_step,
          slice_index passes i hip, hpi, hw, hnx], hnxv, fun a h => by cases h; exact ⟨hw1, hw2, hw3⟩⟩
      · obtain ⟨x, hx, hxi⟩ := reach_of_spec P hpre passes hp (some i)
        cases x with
        | Err e =>
          exact ⟨.Err e, nx, by simp [check.pass_reaches_loop.body, hi, check.pass_reach_step,
            slice_index passes i hip, hpi, hx, hnx], hnxv, fun a h => by cases h⟩
        | Ok v =>
          obtain ⟨w, hw, hw1, hw2, hw3⟩ := fin v (fun h => by simp [get!_eq _ _ hip, hpi] at h)
            (fun _ => hxi v rfl)
          exact ⟨.Ok w, nx, by simp [check.pass_reaches_loop.body, hi, check.pass_reach_step,
            slice_index passes i hip, hpi, hx, hw, hnx], hnxv, fun a h => by cases h; exact ⟨hw1, hw2, hw3⟩⟩)
    (by
      intro i e hi
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
      exact ⟨e, nx, by simp [check.pass_reaches_loop.body, hi, check.pass_reach_step, hnx], hnxv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.implicits.val.length) := by omega
      simp [check.pass_reaches_loop.body, this])
    (alloc.vec.Vec.new _) ⟨by simp, fun g hg => by simp at hg, fun g hg => by simp at hg⟩
  exact ⟨r, hl, fun pr h => ⟨(hr pr h).1, (hr pr h).2.1, (hr pr h).2.2⟩⟩

end LemmaVerified
