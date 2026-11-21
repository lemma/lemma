import LemmaVerified.CheckerMembers

/-!
# Proof 2: the bounds of terms

Given ranks of the right shape, `check.need_term` computes for each term the bound it
needs (`LemmaCore.Bnd`): above the ranks of the members it reads, at least its
children's, and strictly above the lists of list operators (`NLocal`).
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S X : Type}

/-- The rank of parameter `i` of definition `d`. -/
def rp (R : check.Ranks) (d i : Usize) : Nat :=
  match R.params.val[d.val]? with
  | some v => match v.val[i.val]? with
    | some x => x.val
    | none => 0
  | none => 0

def rr (R : check.Ranks) (d i : Usize) : Nat :=
  match R.results.val[d.val]? with
  | some v => match v.val[i.val]? with
    | some x => x.val
    | none => 0
  | none => 0

def ri (R : check.Ranks) (g : Usize) : Nat :=
  match R.implicits.val[g.val]? with
  | some x => x.val
  | none => 0

def fieldRank (R : check.Ranks) (d : Usize) : check.Field → Nat
  | .Param i => rp R d i
  | .Result i => rr R d i

/-- The ranks have one entry per member. -/
structure Shape (P : program.Program S) (R : check.Ranks) : Prop where
  params : R.params.val.length = P.defs.val.length
  results : R.results.val.length = P.defs.val.length
  implicits : R.implicits.val.length = P.implicits.val.length
  param : ∀ d (h : d < R.params.val.length) (h' : d < P.defs.val.length),
    R.params.val[d].val.length = P.defs.val[d].params.val.length
  result : ∀ d (h : d < R.results.val.length) (h' : d < P.defs.val.length),
    R.results.val[d].val.length = P.defs.val[d].results.val.length

theorem rp_get (R : check.Ranks) (d i : Usize) (h1 : d.val < R.params.val.length)
    (h2 : i.val < R.params.val[d.val].val.length) : rp R d i = (R.params.val[d.val].val[i.val]).val := by
  simp [rp, h1, h2]

theorem rr_get (R : check.Ranks) (d i : Usize) (h1 : d.val < R.results.val.length)
    (h2 : i.val < R.results.val[d.val].val.length) : rr R d i = (R.results.val[d.val].val[i.val]).val := by
  simp [rr, h1, h2]

theorem ri_get (R : check.Ranks) (g : Usize) (h : g.val < R.implicits.val.length) :
    ri R g = (R.implicits.val[g.val]).val := by
  simp [ri, h]

/-- The validity of the indices `need_term` reads, which typing establishes. -/
def TermValid (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize)) (t : Nat) :
    program.Term S → Prop
  | .Param d i => ∃ pd, paramDecl P d i = some pd
  | .Rows d i => ∃ pd, paramDecl P d i = some pd
  | .Result d i => ∃ rd, resultDecl P d i = some rd
  | .Implicit g => g.val < P.implicits.val.length
  | .Bound b => ∃ l, lists[b.val]? = some (some l) ∧ l.val < t
  | .Project r f => ∃ ds, check.inst_defs syns[r.val]! = ok (some ds) ∧
      ∀ d ∈ ds.val, ∃ dd fld, P.defs.val[d.val]? = some dd ∧ check.field_of dd f = ok (some fld) ∧
        FieldIs dd f (some fld)
  | _ => True

/-- What `need_term` establishes for term `t` with bound `n`; `needs` holds the bounds of
the terms before it. -/
def NLocal (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (R : check.Ranks) (needs : List Usize) (n : Nat) : program.Term S → Prop
  | .Param d i => rp R d i < n
  | .Rows d i => rp R d i < n
  | .Result d i => rr R d i < n
  | .Implicit g => ri R g < n
  | .Bound b => ∀ l, lists[b.val]? = some (some l) → (needs[l.val]!).val < n
  | .Project r f => (needs[r.val]!).val ≤ n ∧ ∀ ds, check.inst_defs syns[r.val]! = ok (some ds) →
      ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld < n
  | .Select key cands => (needs[key.val]!).val ≤ n ∧ ∀ c ∈ cands.val, (needs[c.2.val]!).val ≤ n
  | .Op _ ts => ∀ c ∈ ts.val, (needs[c.val]!).val ≤ n
  | .And ts => ∀ c ∈ ts.val, (needs[c.val]!).val ≤ n
  | .Or ts => ∀ c ∈ ts.val, (needs[c.val]!).val ≤ n
  | .ListLit ts => ∀ c ∈ ts.val, (needs[c.val]!).val ≤ n
  | .Choose d bs => (needs[d.val]!).val ≤ n ∧
      ∀ b ∈ bs.val, (needs[b.1.val]!).val ≤ n ∧ (needs[b.2.val]!).val ≤ n
  | .IsVeto c => (needs[c.val]!).val ≤ n
  | .First c => (needs[c.val]!).val ≤ n
  | .Last c => (needs[c.val]!).val ≤ n
  | .Top l c => (needs[l.val]!).val ≤ n ∧ (needs[c.val]!).val ≤ n
  | .Append l c => (needs[l.val]!).val ≤ n ∧ (needs[c.val]!).val ≤ n
  | .Map l _ body => (needs[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Fold _ l _ body _ => (needs[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Filter l _ body => (needs[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Sort l _ body _ => (needs[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Find l _ body => (needs[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | _ => True

/-! ## The folds of bounds -/

theorem need_ids_spec (acc : Usize) (ids : Slice Usize) (needs : Slice Usize)
    (hs : ∀ c ∈ ids.val, c.val < needs.val.length) :
    ∃ r, check.need_ids acc ids needs = ok r ∧ acc.val ≤ r.val ∧ ∀ c ∈ ids.val, (needs.val[c.val]!).val ≤ r.val := by
  unfold check.need_ids check.need_ids_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.need_ids_loop.body needs p.1 p.2) ids id
    (fun i (a : Usize) => acc.val ≤ a.val ∧ ∀ c ∈ ids.val.take i, (needs.val[c.val]!).val ≤ a.val)
    (by
      intro i a hi ⟨h1, h2⟩
      have hc : ids.val[i].val < needs.val.length := hs _ (List.getElem_mem hi)
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq a needs.val[ids.val[i].val]
      refine ⟨r, by simp [check.need_ids_loop.body, next_lt ids i hi, slice_index needs _ hc, hr], by omega,
        fun c hcm => ?_⟩
      rcases (mem_take_succ ids.val i hi c).1 hcm with hcm | rfl
      · have := h2 c hcm; omega
      · rw [get!_eq _ _ hc]; exact hr2)
    (by intro i st hi; simp [check.need_ids_loop.body, next_ge ids i hi])
    0 acc ⟨le_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun c hc => hi.2 c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem need_candidates_spec (acc : Usize) (cs : Slice (Option S × Usize)) (needs : Slice Usize)
    (hs : ∀ c ∈ cs.val, c.2.val < needs.val.length) :
    ∃ r, check.need_candidates acc cs needs = ok r ∧ acc.val ≤ r.val ∧
      ∀ c ∈ cs.val, (needs.val[c.2.val]!).val ≤ r.val := by
  unfold check.need_candidates check.need_candidates_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.need_candidates_loop.body needs p.1 p.2) cs id
    (fun i (a : Usize) => acc.val ≤ a.val ∧ ∀ c ∈ cs.val.take i, (needs.val[c.2.val]!).val ≤ a.val)
    (by
      intro i a hi ⟨h1, h2⟩
      rcases hci : cs.val[i] with ⟨o, c⟩
      have hc : c.val < needs.val.length := by
        have := hs _ (List.getElem_mem hi); rw [hci] at this; exact this
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq a needs.val[c.val]
      refine ⟨r, by simp [check.need_candidates_loop.body, next_lt cs i hi, hci, slice_index needs _ hc, hr],
        by omega, fun x hx => ?_⟩
      rcases (mem_take_succ cs.val i hi x).1 hx with hx | rfl
      · have := h2 x hx; omega
      · rw [hci, get!_eq _ _ hc]; exact hr2)
    (by intro i st hi; simp [check.need_candidates_loop.body, next_ge cs i hi])
    0 acc ⟨le_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun c hc => hi.2 c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem need_branches_spec (acc : Usize) (bs : Slice (Usize × Usize)) (needs : Slice Usize)
    (hs : ∀ b ∈ bs.val, b.1.val < needs.val.length ∧ b.2.val < needs.val.length) :
    ∃ r, check.need_branches acc bs needs = ok r ∧ acc.val ≤ r.val ∧
      ∀ b ∈ bs.val, (needs.val[b.1.val]!).val ≤ r.val ∧ (needs.val[b.2.val]!).val ≤ r.val := by
  unfold check.need_branches check.need_branches_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.need_branches_loop.body needs p.1 p.2) bs id
    (fun i (a : Usize) => acc.val ≤ a.val ∧ ∀ b ∈ bs.val.take i,
      (needs.val[b.1.val]!).val ≤ a.val ∧ (needs.val[b.2.val]!).val ≤ a.val)
    (by
      intro i a hi ⟨h1, h2⟩
      rcases hbi : bs.val[i] with ⟨c, b⟩
      have hcb := hs _ (List.getElem_mem hi)
      rw [hbi] at hcb
      simp only at hcb
      obtain ⟨r1, hr1, hr11, hr12⟩ := larger_eq a needs.val[c.val]
      obtain ⟨r, hr, hr1', hr2'⟩ := larger_eq r1 needs.val[b.val]
      refine ⟨r, by simp [check.need_branches_loop.body, next_lt bs i hi, hbi, slice_index needs _ hcb.1,
        slice_index needs _ hcb.2, hr1, hr], by omega, fun x hx => ?_⟩
      rcases (mem_take_succ bs.val i hi x).1 hx with hx | rfl
      · have := h2 x hx; omega
      · rw [hbi, get!_eq _ _ hcb.1, get!_eq _ _ hcb.2]; exact ⟨by omega, hr2'⟩)
    (by intro i st hi; simp [check.need_branches_loop.body, next_ge bs i hi])
    0 acc ⟨le_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun c hc => hi.2 c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem field_need_step_ok (P : program.Program S) (acc : Usize) (d f t : Usize) (R : check.Ranks)
    (hR : Shape P R) (dd : program.Def) (fld : check.Field) (hdd : P.defs.val[d.val]? = some dd)
    (hf : check.field_of dd f = ok (some fld)) (hfi : FieldIs dd f (some fld)) :
    ∃ r, check.field_need_step P (.Ok acc) d f t R = ok r ∧ ∀ n, r = .Ok n →
      acc.val ≤ n.val ∧ fieldRank R d fld < n.val := by
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
  unfold check.field_need_step
  have hdp : d.val < R.params.val.length := by rw [hR.params]; exact hd
  have hdr : d.val < R.results.val.length := by rw [hR.results]; exact hd
  cases fld with
  | Param i =>
    have hi : i.val < R.params.val[d.val].val.length := by
      rw [hR.param _ hdp hd]; obtain ⟨h1, _⟩ := hfi; simpa using h1
    obtain ⟨s, hs, hsi⟩ := succ_spec (R.params.val[d.val].val[i.val]) t
    cases s with
    | Err e => exact ⟨_, by simp [vec_index_usize _ _ hd, hf, vec_index_usize _ _ hdp,
        vec_index_usize _ _ hi, hs]; rfl, fun n h => by cases h⟩
    | Ok m =>
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq acc m
      refine ⟨_, by simp [vec_index_usize _ _ hd, hf, vec_index_usize _ _ hdp, vec_index_usize _ _ hi, hs, hr]; rfl,
        fun n h => ?_⟩
      cases h
      have := hsi m rfl
      exact ⟨hr1, by simp only [fieldRank]; rw [rp_get R d i hdp hi]; omega⟩
  | Result i =>
    have hi : i.val < R.results.val[d.val].val.length := by
      rw [hR.result _ hdr hd]; obtain ⟨_, h1, _⟩ := hfi; simpa using h1
    obtain ⟨s, hs, hsi⟩ := succ_spec (R.results.val[d.val].val[i.val]) t
    cases s with
    | Err e => exact ⟨_, by simp [vec_index_usize _ _ hd, hf, vec_index_usize _ _ hdr,
        vec_index_usize _ _ hi, hs]; rfl, fun n h => by cases h⟩
    | Ok m =>
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq acc m
      refine ⟨_, by simp [vec_index_usize _ _ hd, hf, vec_index_usize _ _ hdr, vec_index_usize _ _ hi, hs, hr]; rfl,
        fun n h => ?_⟩
      cases h
      have := hsi m rfl
      exact ⟨hr1, by simp only [fieldRank]; rw [rr_get R d i hdr hi]; omega⟩

@[simp] theorem field_need_step_err (P : program.Program S) (e : check.Rejection) (d f t : Usize)
    (R : check.Ranks) : check.field_need_step P (.Err e) d f t R = ok (.Err e) := by
  simp [check.field_need_step]

theorem need_fields_spec (P : program.Program S) (acc : Usize) (ds : Slice Usize) (f t : Usize)
    (R : check.Ranks) (hR : Shape P R)
    (hv : ∀ d ∈ ds.val, ∃ dd fld, P.defs.val[d.val]? = some dd ∧ check.field_of dd f = ok (some fld) ∧
      FieldIs dd f (some fld)) :
    ∃ r, check.need_fields P acc ds f t R = ok r ∧ ∀ n, r = .Ok n → acc.val ≤ n.val ∧
      ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld < n.val := by
  unfold check.need_fields check.need_fields_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.need_fields_loop.body P f t R p.1 p.2) ds id
    (fun i (n : Usize) => acc.val ≤ n.val ∧ ∀ d ∈ ds.val.take i, ∀ dd fld, P.defs.val[d.val]? = some dd →
      check.field_of dd f = ok (some fld) → fieldRank R d fld < n.val)
    (by
      intro i n hi ⟨h1, h2⟩
      obtain ⟨dd, fld, hdd, hf, hfi⟩ := hv _ (List.getElem_mem hi)
      obtain ⟨r, hr, hri⟩ := field_need_step_ok P n ds.val[i] f t R hR dd fld hdd hf hfi
      refine ⟨r, by simp [check.need_fields_loop.body, next_lt ds i hi, hr], fun n' h => ?_⟩
      obtain ⟨h3, h4⟩ := hri n' h
      refine ⟨by omega, fun d hd dd' fld' hdd' hf' => ?_⟩
      rcases (mem_take_succ ds.val i hi d).1 hd with hd | rfl
      · have := h2 d hd dd' fld' hdd' hf'; omega
      · rw [hdd] at hdd'; cases hdd'
        have he := hf.symm.trans hf'
        simp only [ok.injEq, Option.some.injEq] at he
        subst he
        exact h4)
    (by intro i e hi; exact ⟨e, by simp [check.need_fields_loop.body, next_lt ds i hi]⟩)
    (by intro i st hi; simp [check.need_fields_loop.body, next_ge ds i hi])
    acc ⟨le_refl _, by simp⟩
  refine ⟨r, hl, fun n h => ?_⟩
  obtain ⟨h1, h2⟩ := hr n h
  exact ⟨h1, fun d hd => h2 d (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem need_member (x t : Usize) :
    ∃ r, check.succ x t = ok r ∧ ∀ n, r = .Ok n → x.val < n.val := by
  obtain ⟨r, hr, hri⟩ := succ_spec x t
  exact ⟨r, hr, fun n h => by have := hri n h; omega⟩

theorem need_list_op (l body t : Usize) (needs : Slice Usize) (hl : l.val < needs.val.length)
    (hb : body.val < needs.val.length) :
    ∃ r, (do
      let i ← Slice.index_usize needs l
      let r ← check.succ i t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← Slice.index_usize needs body
        let i2 ← check.larger val i1
        ok (core.result.Result.Ok i2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame check.Rejection) residual) = ok r ∧
      ∀ n, r = .Ok n → (needs.val[l.val]!).val < n.val ∧ (needs.val[body.val]!).val ≤ n.val := by
  obtain ⟨s, hs, hsi⟩ := need_member needs.val[l.val] t
  cases s with
  | Err e => exact ⟨_, by simp [slice_index needs l hl, hs]; rfl, fun n h => by cases h⟩
  | Ok m =>
    obtain ⟨r, hr, hr1, hr2⟩ := larger_eq m needs.val[body.val]
    refine ⟨_, by simp [slice_index needs l hl, hs, slice_index needs body hb, hr]; rfl, fun n h => ?_⟩
    cases h
    have := hsi m rfl
    rw [get!_eq _ _ hl, get!_eq _ _ hb]
    exact ⟨by omega, hr2⟩

theorem need_term_spec (P : program.Program S) (term : program.Term S) (t : Usize) (needs : Slice Usize)
    (syns : Slice check.Syn) (lists : Slice (Option Usize)) (R : check.Ranks) (hR : Shape P R)
    (hn : needs.val.length = t.val) (hsy : t.val ≤ syns.val.length)
    (hk : ∀ k ∈ kidsOf term, k.1.val < t.val) (hv : TermValid P syns.val lists.val t.val term) :
    ∃ r, check.need_term P term t needs syns lists R = ok r ∧ ∀ n, r = .Ok n →
      NLocal P syns.val lists.val R needs.val n.val term := by
  have hk' : ∀ k ∈ kidsOf term, k.1.val < needs.val.length := fun k h => hn ▸ hk k h
  have hparam : ∀ d i, (∃ pd, paramDecl P d i = some pd) →
      d.val < R.params.val.length ∧ i.val < R.params.val[d.val]!.val.length := by
    intro d i ⟨pd, h⟩
    simp only [paramDecl, Option.bind_eq_some_iff] at h
    obtain ⟨dd, hdd, hpd⟩ := h
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
    have hdp : d.val < R.params.val.length := by rw [hR.params]; exact hd
    refine ⟨hdp, ?_⟩
    rw [get!_eq _ _ hdp, hR.param _ hdp hd]
    exact (List.getElem?_eq_some_iff.1 hpd).1
  cases term with
  | Param d i =>
    obtain ⟨h1, h2⟩ := hparam d i hv
    rw [get!_eq _ _ h1] at h2
    obtain ⟨r, hr, hri⟩ := need_member R.params.val[d.val].val[i.val] t
    refine ⟨r, by simp [check.need_term, vec_index_usize _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rp R d i < n.val
    rw [rp_get R d i h1 h2]; exact hri n h
  | Rows d i =>
    obtain ⟨h1, h2⟩ := hparam d i hv
    rw [get!_eq _ _ h1] at h2
    obtain ⟨r, hr, hri⟩ := need_member R.params.val[d.val].val[i.val] t
    refine ⟨r, by simp [check.need_term, vec_index_usize _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rp R d i < n.val
    rw [rp_get R d i h1 h2]; exact hri n h
  | Result d i =>
    obtain ⟨rd, h⟩ := hv
    simp only [resultDecl, Option.bind_eq_some_iff] at h
    obtain ⟨dd, hdd, hrd⟩ := h
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
    have h1 : d.val < R.results.val.length := by rw [hR.results]; exact hd
    have h2 : i.val < R.results.val[d.val].val.length := by
      rw [hR.result _ h1 hd]; exact (List.getElem?_eq_some_iff.1 hrd).1
    obtain ⟨r, hr, hri⟩ := need_member R.results.val[d.val].val[i.val] t
    refine ⟨r, by simp [check.need_term, vec_index_usize _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rr R d i < n.val
    rw [rr_get R d i h1 h2]; exact hri n h
  | Implicit g =>
    have h1 : g.val < R.implicits.val.length := by rw [hR.implicits]; exact hv
    obtain ⟨r, hr, hri⟩ := need_member R.implicits.val[g.val] t
    refine ⟨r, by simp [check.need_term, vec_index_usize _ _ h1, hr], fun n h => ?_⟩
    show ri R g < n.val
    rw [ri_get R g h1]; exact hri n h
  | Bound b =>
    obtain ⟨l, hl, hlt⟩ := hv
    have hb : b.val < lists.val.length := (List.getElem?_eq_some_iff.1 hl).1
    have hle : lists.val[b.val] = some l := (List.getElem?_eq_some_iff.1 hl).2
    have hln : l.val < needs.val.length := by omega
    obtain ⟨r, hr, hri⟩ := need_member needs.val[l.val] t
    refine ⟨r, by simp [check.need_term, check.binder_list, slice_index lists b hb, hle,
      slice_index needs l hln, hr], fun n h l' hl' => ?_⟩
    rw [hl] at hl'; cases hl'
    rw [get!_eq _ _ hln]; exact hri n h
  | Project r f =>
    have hr : r.val < needs.val.length := hk' (r, none) (by simp [kidsOf])
    have hrs : r.val < syns.val.length := by omega
    obtain ⟨ds, hds, hdv⟩ := hv
    rw [get!_eq _ _ hrs] at hds
    obtain ⟨x, hx, hxi⟩ := need_fields_spec P needs.val[r.val] (alloc.vec.Vec.deref ds) f t R hR (by simpa using hdv)
    refine ⟨x, by simp [check.need_term, slice_index syns r hrs, hds, slice_index needs r hr, hx], fun n h => ?_⟩
    obtain ⟨h1, h2⟩ := hxi n h
    refine ⟨by rw [get!_eq _ _ hr]; exact h1, fun ds' hds' d hd dd fld hdd hf => ?_⟩
    rw [get!_eq _ _ hrs, hds] at hds'
    simp only [ok.injEq, Option.some.injEq] at hds'
    subst hds'
    exact h2 d (by simpa using hd) dd fld hdd hf
  | Select key cands =>
    have hkey : key.val < needs.val.length := hk' (key, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := need_candidates_spec needs.val[key.val] (alloc.vec.Vec.deref cands) needs
      (fun c hc => hk' (c.2, none) (by simp [kidsOf]; exact Or.inr ⟨c.1, by simpa using hc⟩))
    refine ⟨_, by simp [check.need_term, slice_index needs key hkey, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hkey]; exact hx1, fun c hc => hx2 c (by simpa using hc)⟩
  | Op o ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [check.need_term, hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | And ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [check.need_term, hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | Or ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [check.need_term, hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | ListLit ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [check.need_term, hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | Choose d bs =>
    have hd : d.val < needs.val.length := hk' (d, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := need_branches_spec needs.val[d.val] (alloc.vec.Vec.deref bs) needs
      (fun b hb => ⟨hk' (b.1, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩),
        hk' (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩)⟩)
    refine ⟨_, by simp [check.need_term, slice_index needs d hd, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hd]; exact hx1, fun b hb => hx2 b (by simpa using hb)⟩
  | IsVeto c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [check.need_term, slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | First c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [check.need_term, slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | Last c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [check.need_term, slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | Top l c =>
    have hl : l.val < needs.val.length := hk' (l, none) (by simp [kidsOf])
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := larger_eq needs.val[l.val] needs.val[c.val]
    refine ⟨_, by simp [check.need_term, slice_index needs l hl, slice_index needs c hc, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hl]; exact hx1, by rw [get!_eq _ _ hc]; exact hx2⟩
  | Append l c =>
    have hl : l.val < needs.val.length := hk' (l, none) (by simp [kidsOf])
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := larger_eq needs.val[l.val] needs.val[c.val]
    refine ⟨_, by simp [check.need_term, slice_index needs l hl, slice_index needs c hc, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hl]; exact hx1, by rw [get!_eq _ _ hc]; exact hx2⟩
  | Map l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs (hk' (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.need_term]; exact hx, hxi⟩
  | Fold k l b body z =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs (hk' (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.need_term]; exact hx, hxi⟩
  | Filter l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs (hk' (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.need_term]; exact hx, hxi⟩
  | «Sort» l b body desc =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs (hk' (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.need_term]; exact hx, hxi⟩
  | Find l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs (hk' (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.need_term]; exact hx, hxi⟩
  | Lit l => exact ⟨_, rfl, fun n h => trivial⟩
  | Veto m => exact ⟨_, rfl, fun n h => trivial⟩
  | Apply d nm args provides => exact ⟨_, rfl, fun n h => trivial⟩
  | EmptyList => exact ⟨_, rfl, fun n h => trivial⟩

theorem take_get! {T : Type} [Inhabited T] (l : List T) (t r : Nat) (h : r < t) : (l.take t)[r]! = l[r]! := by
  by_cases hr : r < l.length
  · have : r < (l.take t).length := by simp; omega
    rw [get!_eq _ _ this, get!_eq _ _ hr, List.getElem_take]
  · have : ¬ r < (l.take t).length := by simp; omega
    simp [hr]

/-- Typing establishes the indices `need_term` reads. -/
theorem valid_of_tlocal (inst : program.Scalar S) (P : program.Program S) (syns : List check.Syn)
    (lists : List (Option Usize)) (t : Nat) (syn : check.Syn) (term : program.Term S)
    (hk : ∀ k ∈ kidsOf term, k.1.val < t) (h : TLocal inst P (syns.take t) lists t syn term) :
    TermValid P syns lists t term := by
  cases term
  case Param d i => obtain ⟨pd, h1, -⟩ := h; exact ⟨pd, h1⟩
  case Rows d i => obtain ⟨pd, rd, h1, -⟩ := h; exact ⟨pd, h1⟩
  case Result d i => obtain ⟨rd, h1, -⟩ := h; exact ⟨rd, h1⟩
  case Implicit g => obtain ⟨ig, h1, -⟩ := h; exact (List.getElem?_eq_some_iff.1 h1).1
  case Bound b => obtain ⟨l, te, -, h1, h2, -⟩ := h; exact ⟨l, h1, h2⟩
  case Project r f =>
    obtain ⟨-, ds, fty, h1, -, h3, -⟩ := h
    have hr : r.val < t := hk (r, none) (by simp [kidsOf])
    refine ⟨ds, by rwa [take_get! _ _ _ hr] at h1, fun d hd => ?_⟩
    obtain ⟨dd, fld, fty', a1, a2, a3, -⟩ := h3 d hd
    exact ⟨dd, fld, a1, a2, a3⟩
  all_goals trivial

/-- What the bound pass establishes for every term. -/
def NeedsOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (R : check.Ranks) (needs : List Usize) : Prop :=
  needs.length = P.terms.val.length ∧ ∀ j (h : j < P.terms.val.length),
    NLocal P syns lists R (needs.take j) (needs[j]!).val P.terms.val[j]

theorem needs_of_spec (P : program.Program S) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (R : check.Ranks) (hR : Shape P R) (hsy : P.terms.val.length ≤ syns.val.length)
    (hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns.val lists.val j P.terms.val[j]) :
    ∃ r, check.needs_of P syns lists R = ok r ∧ ∀ needs, r = .Ok needs →
      NeedsOK P syns.val lists.val R needs.val := by
  unfold check.needs_of check.needs_of_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.needs_of_loop.body P syns lists R p.1 p.2)
    P.terms.val.length id
    (fun i (needs : alloc.vec.Vec Usize) => needs.val.length = i ∧ ∀ j (h : j < i) (h' : j < P.terms.val.length),
      NLocal P syns.val lists.val R (needs.val.take j) (needs.val[j]!).val P.terms.val[j])
    (by
      intro i needs hi ⟨h1, h2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      obtain ⟨x, hx, hxi⟩ := need_term_spec P P.terms.val[i.val] i (alloc.vec.Vec.deref needs) syns lists R hR
        (by simpa using h1) (by omega) (hk i.val hi) (hv i.val hi)
      cases x with
      | Err e =>
        refine ⟨.Err e, nx, ?_, hnxv, fun a h => by cases h⟩
        simp [check.needs_of_loop.body, hi, check.need_step, vec_index_usize _ _ hi, hx, hnx]
      | Ok n =>
        have hmax : needs.val.length < Usize.max := by have := P.terms.property; omega
        obtain ⟨v, hv', hvv⟩ := push_eq needs n hmax
        refine ⟨.Ok v, nx, ?_, hnxv, fun a h => ?_⟩
        · simp [check.needs_of_loop.body, hi, check.need_step, vec_index_usize _ _ hi, hx, hv', hnx]
        cases h
        refine ⟨by simp [hvv, h1], fun j hj hj' => ?_⟩
        rw [hvv]
        by_cases hji : j < i.val
        · rw [take_append_get _ _ _ (by omega), get_append_lt _ _ _ (by omega)]
          exact h2 j hji hj'
        · have hje : j = i.val := by omega
          subst hje
          rw [take_len_append _ _ _ h1, get_len_append _ _ _ h1]
          simpa using hxi n rfl)
    (by
      intro i e hi
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      exact ⟨e, nx, by simp [check.needs_of_loop.body, hi, check.need_step, hnx], hnxv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.terms.val.length) := by omega
      simp [check.needs_of_loop.body, this])
    (alloc.vec.Vec.new _) ⟨by simp, fun j h => by omega⟩
  exact ⟨r, hl, fun needs h => ⟨(hr needs h).1, fun j hj => (hr needs h).2 j hj hj⟩⟩

end LemmaVerified
