import LemmaVerified.CheckerType

/-!
# Proof 2: the term pass

`check.binder_lists` records the list of each binder; the main loop of `check.check`
gives every term a scope and a synthesized type. `TermsOK` collects what the pass
establishes for every term.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

theorem note_binder_spec (lists : alloc.vec.Vec (Option Usize)) (term : program.Term S) :
    ∃ v, check.note_binder lists term = ok v ∧ v.val.length = lists.val.length := by
  have key : ∀ (b l : Usize), ∃ v, (do
      let i := alloc.vec.Vec.len lists
      if b < i then
        let o ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Usize)) lists b
        let i1 ← match o with
          | none => ok l
          | some first => ok first
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option Usize)) lists b
        ok (index_mut_back (some i1))
      else ok lists) = ok v ∧ v.val.length = lists.val.length := by
    intro b l
    by_cases hb : b.val < lists.val.length
    · have hb' : b < alloc.vec.Vec.len lists := hb
      obtain ⟨o, ho⟩ : ∃ o, lists.val[b.val]? = some o := ⟨_, List.getElem?_eq_getElem hb⟩
      cases o with
      | none => exact ⟨_, by simp [hb', vec_index_of ho, vec_index_mut_of ho]; rfl, by simp⟩
      | some first => exact ⟨_, by simp [hb', vec_index_of ho, vec_index_mut_of ho]; rfl, by simp⟩
    · have hb' : ¬ b < alloc.vec.Vec.len lists := hb
      exact ⟨lists, by simp [hb'], rfl⟩
  cases term
  case Map l b body => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  case Fold k l b body z => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  case Filter l b body => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  case «Sort» l b body d => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  case Find l b body => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  case Mfold k l b body r z => obtain ⟨v, hv, hl⟩ := key b l; exact ⟨v, by simp only [check.note_binder, bind_ok]; exact hv, hl⟩
  all_goals exact ⟨lists, by simp [check.note_binder], rfl⟩

theorem binder_lists_spec (P : program.Program S) :
    ∃ v, check.binder_lists P = ok v ∧ v.val.length = P.binders.val.length := by
  unfold check.binder_lists check.binder_lists_loop0 check.binder_lists_loop1
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.binder_lists_loop0.body P p.1 p.2) P.binders.val.length
    (fun st => (P.terms, st)) (fun i (v : alloc.vec.Vec (Option Usize)) => v.val.length = i)
    (by
      intro i st hi hinv
      have hi' : i < alloc.vec.Vec.len P.binders := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.binders.val.length hi (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := push_eq st none (by have := P.binders.property; omega)
      exact ⟨v, j, by simp [check.binder_lists_loop0.body, hi', hv, hj], hjv, by simp [hvv, hinv]⟩)
    (by
      intro i st hi
      have : ¬ (i < alloc.vec.Vec.len P.binders) := by simp; omega
      simp [check.binder_lists_loop0.body, this])
    0#usize (alloc.vec.Vec.new _) (by simp) (by simp)
  obtain ⟨st2, hl2, hi2⟩ := slice_inv (fun p => check.binder_lists_loop1.body p.1 p.2)
    (alloc.vec.Vec.deref P.terms) id (fun _ (v : alloc.vec.Vec (Option Usize)) => v.val.length = P.binders.val.length)
    (by
      intro i st hi hinv
      obtain ⟨v, hv, hvv⟩ := note_binder_spec st (P.terms.val[i]'(by simpa using hi))
      exact ⟨v, by simp [check.binder_lists_loop1.body, next_lt _ i hi, hv], by rw [hvv, hinv]⟩)
    (by intro i st hi; simp [check.binder_lists_loop1.body, next_ge _ i hi])
    0 st hi (Nat.zero_le _)
  refine ⟨st2, ?_, hi2⟩
  simp only [hl, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact hl2

/-- What the term pass establishes for every term. -/
def TermsOK (inst : program.Scalar S) (P : program.Program S) (lists : List (Option Usize))
    (scopes : List check.Scope) (syns : List check.Syn) : Prop :=
  scopes.length = P.terms.val.length ∧ syns.length = P.terms.val.length ∧
  ∀ j (h : j < P.terms.val.length), ScopeOK P (scopes.take j) P.terms.val[j] j scopes[j]! ∧
    TLocal inst P (syns.take j) lists j syns[j]! P.terms.val[j]

theorem take_append_get {T : Type} [Inhabited T] (l : List T) (x : T) (j : Nat) (h : j ≤ l.length) :
    (l ++ [x]).take j = l.take j := by
  simp [List.take_append_of_le_length h]

theorem get_append_lt {T : Type} [Inhabited T] (l : List T) (x : T) (j : Nat) (h : j < l.length) :
    (l ++ [x])[j]! = l[j]! := by
  have h' : j < (l ++ [x]).length := by simp; omega
  rw [get!_eq _ _ h', get!_eq _ _ h, List.getElem_append_left h]

theorem get_append_eq {T : Type} [Inhabited T] (l : List T) (x : T) :
    (l ++ [x])[l.length]! = x := by
  simp

theorem take_len_append {T : Type} (l : List T) (x : T) (n : Nat) (h : l.length = n) :
    (l ++ [x]).take n = l := by
  subst h; simp

theorem get_len_append {T : Type} [Inhabited T] (l : List T) (x : T) (n : Nat) (h : l.length = n) :
    (l ++ [x])[n]! = x := by
  subst h; simp

theorem term_step_ok (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (scopes : alloc.vec.Vec check.Scope) (syns : alloc.vec.Vec check.Syn) (t : Usize)
    (lists : Slice (Option Usize)) (ht : t.val < P.terms.val.length)
    (hs1 : scopes.val.length = t.val) (hs2 : syns.val.length = t.val) :
    ∃ r, check.term_step inst (.Ok (scopes, syns)) P t lists = ok r ∧
      ∀ sc sy, r = .Ok (sc, sy) → ∃ scope syn, sc.val = scopes.val ++ [scope] ∧ sy.val = syns.val ++ [syn] ∧
        ScopeOK P scopes.val P.terms.val[t.val] t.val scope ∧
        TLocal inst P syns.val lists.val t.val syn P.terms.val[t.val] := by
  unfold check.term_step
  obtain ⟨r1, hr1, hi1⟩ := scope_term_spec P P.terms.val[t.val] t (alloc.vec.Vec.deref scopes) (by simpa using hs1)
  cases r1 with
  | Err e => exact ⟨_, by simp [vec_index _ _ ht, hr1]; rfl, fun sc sy h => by cases h⟩
  | Ok scope =>
    have hso := hi1 scope rfl
    obtain ⟨r2, hr2, hi2⟩ := type_term_spec inst hl P P.terms.val[t.val] t (alloc.vec.Vec.deref syns) lists
      (by simpa using hs2) hso.lt (by omega)
    cases r2 with
    | Err e => exact ⟨_, by simp [vec_index _ _ ht, hr1, hr2]; rfl, fun sc sy h => by cases h⟩
    | Ok syn =>
      have hmax : t.val < Usize.max := by have := P.terms.property; omega
      obtain ⟨v1, hv1, hv1v⟩ := push_eq scopes scope (by omega)
      obtain ⟨v2, hv2, hv2v⟩ := push_eq syns syn (by omega)
      refine ⟨_, by simp [vec_index _ _ ht, hr1, hr2, hv1, hv2]; rfl, fun sc sy h => ?_⟩
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨scope, syn, hv1v, hv2v, by simpa using hso, by simpa using hi2 syn rfl⟩

@[simp] theorem term_step_err (inst : program.Scalar S) (P : program.Program S) (e : check.Rejection)
    (t : Usize) (lists : Slice (Option Usize)) :
    check.term_step inst (.Err e) P t lists = ok (.Err e) := by
  simp [check.term_step]

theorem check_loop_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (lists : alloc.vec.Vec (Option Usize)) :
    ∃ r, check.check_loop inst P lists (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) 0#usize =
      ok ((P.terms, P.defs, P.implicits, P.binders, P.names, P.families, r)) ∧
      ∀ sc sy, r = .Ok (sc, sy) → TermsOK inst P lists.val sc.val sy.val := by
  unfold check.check_loop
  obtain ⟨r, hl', hr⟩ := index_result (fun p => check.check_loop.body inst P lists p.1 p.2) P.terms.val.length
    (fun st => (P.terms, P.defs, P.implicits, P.binders, P.names, P.families, st))
    (fun i (st : alloc.vec.Vec check.Scope × alloc.vec.Vec check.Syn) =>
      st.1.val.length = i ∧ st.2.val.length = i ∧
      ∀ j (h : j < i) (h' : j < P.terms.val.length), ScopeOK P (st.1.val.take j) P.terms.val[j] j st.1.val[j]! ∧
        TLocal inst P (st.2.val.take j) lists.val j st.2.val[j]! P.terms.val[j])
    (by
      intro i ⟨scopes, syns⟩ hi ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := term_step_ok inst hl P scopes syns i (alloc.vec.Vec.deref lists) hi h1 h2
      refine ⟨r, j, by simp [check.check_loop.body, hi', hr, hj], hjv, fun ⟨sc, sy⟩ h => ?_⟩
      obtain ⟨scope, syn, hsc, hsy, hso, htl⟩ := hri sc sy h
      refine ⟨by simp [hsc, h1], by simp [hsy, h2], fun k hk hk' => ?_⟩
      by_cases hlt : k < i.val
      · obtain ⟨a1, a2⟩ := h3 k hlt hk'
        simp only [hsc, hsy]
        rw [take_append_get scopes.val scope k (by omega), take_append_get syns.val syn k (by omega),
          get_append_lt scopes.val scope k (by omega), get_append_lt syns.val syn k (by omega)]
        exact ⟨a1, a2⟩
      · have hke : k = i.val := by omega
        subst hke
        simp only [hsc, hsy]
        rw [take_len_append _ _ _ h1, get_len_append _ _ _ h1, take_len_append _ _ _ h2,
          get_len_append _ _ _ h2]
        exact ⟨hso, by simpa using htl⟩)
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_loop.body, hi', hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i < alloc.vec.Vec.len P.terms) := by simp; omega
      simp [check.check_loop.body, this])
    (alloc.vec.Vec.new _, alloc.vec.Vec.new _) ⟨by simp, by simp, fun j h => by omega⟩
  refine ⟨r, hl', fun sc sy h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr (sc, sy) h
  exact ⟨h1, h2, fun j hj => h3 j hj hj⟩

end LemmaVerified
