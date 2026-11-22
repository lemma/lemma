import LemmaVerified.CheckerMembers

/-!
# Proof 2: the bounds of terms

Given ranks of the right shape, `check.need_term` computes for each term the bound it
needs (`LemmaCore.Bnd`) in a context (the strict one, or that of a pass-through
global): above the ranks of the members it reads, at least its children's, and strictly
above the strict bounds of the lists of list operators (`NLocal`). A field of a request
row, and in the context of a pass-through global a field of its outer binding, may
have the reader's bound (`Relaxed`).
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

/-- The rank of the scale of unit `u` of family `f`. -/
def rs (R : check.Ranks) (f u : Usize) : Nat :=
  match R.scales.val[f.val]? with
  | some v => match v.val[u.val]? with
    | some x => x.val
    | none => 0
  | none => 0

theorem rs_get (R : check.Ranks) (f u : Usize) (h1 : f.val < R.scales.val.length)
    (h2 : u.val < R.scales.val[f.val].val.length) : rs R f u = (R.scales.val[f.val].val[u.val]).val := by
  simp [rs, h1, h2]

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
  scales : R.scales.val.length = P.families.val.length
  scale : ∀ f (h : f < R.scales.val.length) (h' : f < P.families.val.length),
    R.scales.val[f].val.length = P.families.val[f].units.val.length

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
  | .MeasLit _ f u _ _ => ∃ fam, UnitOf P f u fam
  | .Conv _ f u _ => ∃ fam, UnitOf P f u fam
  | _ => True

theorem paramDecl_get {P : program.Program S} {d i : Usize} {pd : program.ParamDecl}
    (h : paramDecl P d i = some pd) : ∃ dd, P.defs.val[d.val]? = some dd ∧ dd.params.val[i.val]? = some pd := by
  simp only [paramDecl, Option.bind_eq_some_iff] at h
  exact h

/-- `l` is `rows(x)` of a parameter `x` without default (`LemmaCore.rowList`). -/
def rowL (P : program.Program S) (l : Usize) : Bool :=
  match P.terms.val[l.val]? with
  | some (.Rows d i) => match paramDecl P d i with
    | some pd => match pd.kind with
      | .Rows _ => pd.default.isNone
      | _ => false
    | none => false
  | _ => false

/-- Binder `b` ranges over request rows: its list is a row list. -/
def rowB (P : program.Program S) (lists : List (Option Usize)) (b : Usize) : Bool :=
  match lists[b.val]? with
  | some (some l) => rowL P l
  | _ => false

/-- The record `r` of a projection whose field may have the reader's rank in context
`c`: a binder over request rows, or the pass-through global of `c`. -/
def Relaxed (P : program.Program S) (lists : List (Option Usize)) (passes : List (Option Usize))
    (c : Option Usize) (r : Usize) : Prop :=
  match P.terms.val[r.val]? with
  | some (.Bound b) => rowB P lists b = true
  | some (.Implicit g) => c = some g ∧ (passes[g.val]!).isSome = true
  | _ => False

/-- What `need_term` establishes in context `c` for term `t` with bound `n`; `needs`
holds the bounds of the terms before it in `c`, `lneeds` the strict bounds the lists
of list operators and element binders are read at. -/
def NLocal (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (passes : List (Option Usize)) (R : check.Ranks) (c : Option Usize) (needs lneeds : List Usize)
    (n : Nat) : program.Term S → Prop
  | .Param d i => rp R d i < n
  | .Rows d i => rp R d i < n
  | .Result d i => rr R d i < n
  | .Implicit g => ri R g < n
  | .Bound b => ∀ l, lists[b.val]? = some (some l) → (lneeds[l.val]!).val < n
  | .Project r f => (needs[r.val]!).val ≤ n ∧ ∀ ds, check.inst_defs syns[r.val]! = ok (some ds) →
      ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld ≤ n ∧ (¬ Relaxed P lists passes c r → fieldRank R d fld < n)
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
  | .Map l _ body => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Fold _ l _ body _ => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Filter l _ body => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Sort l _ body _ => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .Find l _ body => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n
  | .MeasLit _ f u _ w => (∀ fam a, P.families.val[f.val]? = some fam → fam.units.val[u.val]? = some (.Term a) →
      rs R f u < n) ∧ ∀ c, w = some c → (needs[c.val]!).val ≤ n
  | .Conv e f u _ => (needs[e.val]!).val ≤ n ∧ ∀ fam a, P.families.val[f.val]? = some fam →
      fam.units.val[u.val]? = some (.Term a) → rs R f u < n
  | .Mop _ ts _ w => (∀ c ∈ ts.val, (needs[c.val]!).val ≤ n) ∧ ∀ c, w = some c → (needs[c.val]!).val ≤ n
  | .Mfold _ l _ body _ z => (lneeds[l.val]!).val < n ∧ (needs[body.val]!).val ≤ n ∧
      ∀ c, z = some c → (needs[c.val]!).val ≤ n
  | _ => True

/-- What the bounds read of the facts: the binders' lists, one entry per implicit for
the pass-through globals, and the instance definitions of every term's type. -/
structure FactsN (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (F : check.Facts) : Prop where
  lists : F.lists.val = lists
  passes : F.passes.val.length = P.implicits.val.length
  insts : ∀ r, r < P.terms.val.length → ∃ h' : r < F.insts.val.length,
    check.inst_defs syns[r]! = ok F.insts.val[r]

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

theorem field_rank_ok (P : program.Program S) (d f : Usize) (R : check.Ranks) (hR : Shape P R)
    (dd : program.Def) (fld : check.Field) (hdd : P.defs.val[d.val]? = some dd)
    (hf : check.field_of dd f = ok (some fld)) (hfi : FieldIs dd f (some fld)) :
    ∃ x : Usize, check.field_rank P d f R = ok x ∧ x.val = fieldRank R d fld := by
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
  unfold check.field_rank
  have hdp : d.val < R.params.val.length := by rw [hR.params]; exact hd
  have hdr : d.val < R.results.val.length := by rw [hR.results]; exact hd
  cases fld with
  | Param i =>
    have hi : i.val < R.params.val[d.val].val.length := by
      rw [hR.param _ hdp hd]; obtain ⟨h1, _⟩ := hfi; simpa using h1
    exact ⟨R.params.val[d.val].val[i.val], by simp [vec_index _ _ hd, hf, vec_index _ _ hdp, vec_index_usize _ _ hi],
      by simp only [fieldRank]; rw [rp_get R d i hdp hi]⟩
  | Result i =>
    have hi : i.val < R.results.val[d.val].val.length := by
      rw [hR.result _ hdr hd]; obtain ⟨_, h1, _⟩ := hfi; simpa using h1
    exact ⟨R.results.val[d.val].val[i.val], by simp [vec_index _ _ hd, hf, vec_index _ _ hdr, vec_index_usize _ _ hi],
      by simp only [fieldRank]; rw [rr_get R d i hdr hi]⟩

theorem field_need_step_ok (P : program.Program S) (acc : Usize) (d f t : Usize) (R : check.Ranks)
    (hR : Shape P R) (dd : program.Def) (fld : check.Field) (hdd : P.defs.val[d.val]? = some dd)
    (hf : check.field_of dd f = ok (some fld)) (hfi : FieldIs dd f (some fld)) :
    ∃ r, check.field_need_step P (.Ok acc) d f t R = ok r ∧ ∀ n, r = .Ok n →
      acc.val ≤ n.val ∧ fieldRank R d fld < n.val := by
  obtain ⟨x, hx, hxv⟩ := field_rank_ok P d f R hR dd fld hdd hf hfi
  unfold check.field_need_step
  obtain ⟨s, hs, hsi⟩ := succ_spec x t
  cases s with
  | Err e => exact ⟨_, by simp [hx, hs]; rfl, fun n h => by cases h⟩
  | Ok m =>
    obtain ⟨r, hr, hr1, hr2⟩ := larger_eq acc m
    refine ⟨_, by simp [hx, hs, hr]; rfl, fun n h => ?_⟩
    cases h
    have := hsi m rfl
    exact ⟨hr1, by omega⟩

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

theorem need_list_op (l body t : Usize) (needs strict : Slice Usize) (hl : l.val < strict.val.length)
    (hb : body.val < needs.val.length) :
    ∃ r, (do
      let i ← Slice.index_usize strict l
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
      ∀ n, r = .Ok n → (strict.val[l.val]!).val < n.val ∧ (needs.val[body.val]!).val ≤ n.val := by
  obtain ⟨s, hs, hsi⟩ := need_member strict.val[l.val] t
  cases s with
  | Err e => exact ⟨_, by simp [slice_index strict l hl, hs]; rfl, fun n h => by cases h⟩
  | Ok m =>
    obtain ⟨r, hr, hr1, hr2⟩ := larger_eq m needs.val[body.val]
    refine ⟨_, by simp [slice_index strict l hl, hs, slice_index needs body hb, hr]; rfl, fun n h => ?_⟩
    cases h
    have := hsi m rfl
    rw [get!_eq _ _ hl, get!_eq _ _ hb]
    exact ⟨by omega, hr2⟩

theorem field_ranks_spec (P : program.Program S) (acc : Usize) (ds : Slice Usize) (f : Usize)
    (R : check.Ranks) (hR : Shape P R)
    (hv : ∀ d ∈ ds.val, ∃ dd fld, P.defs.val[d.val]? = some dd ∧ check.field_of dd f = ok (some fld) ∧
      FieldIs dd f (some fld)) :
    ∃ n, check.field_ranks P acc ds f R = ok n ∧ acc.val ≤ n.val ∧
      ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld ≤ n.val := by
  unfold check.field_ranks check.field_ranks_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.field_ranks_loop.body P f R p.1 p.2) ds id
    (fun i (n : Usize) => acc.val ≤ n.val ∧ ∀ d ∈ ds.val.take i, ∀ dd fld, P.defs.val[d.val]? = some dd →
      check.field_of dd f = ok (some fld) → fieldRank R d fld ≤ n.val)
    (by
      intro i n hi ⟨h1, h2⟩
      obtain ⟨dd, fld, hdd, hf, hfi⟩ := hv _ (List.getElem_mem hi)
      obtain ⟨x, hx, hxv⟩ := field_rank_ok P ds.val[i] f R hR dd fld hdd hf hfi
      obtain ⟨r, hr, hr1, hr2⟩ := larger_eq n x
      refine ⟨r, by simp [check.field_ranks_loop.body, next_lt ds i hi, hx, hr], by omega,
        fun d hd dd' fld' hdd' hf' => ?_⟩
      rcases (mem_take_succ ds.val i hi d).1 hd with hd | rfl
      · have := h2 d hd dd' fld' hdd' hf'; omega
      · rw [hdd] at hdd'; cases hdd'
        have he := hf.symm.trans hf'
        simp only [ok.injEq, Option.some.injEq] at he
        subst he
        omega)
    (by intro i st hi; simp [check.field_ranks_loop.body, next_ge ds i hi])
    0 acc ⟨le_refl _, by simp⟩ (Nat.zero_le _)
  exact ⟨st, hl, hi.1, fun d hd => hi.2 d (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem row_list_spec (P : program.Program S) (l : Usize) (hl : l.val < P.terms.val.length)
    (hv : ∀ d i, P.terms.val[l.val] = .Rows d i → ∃ pd, paramDecl P d i = some pd) :
    check.row_list P l = ok (rowL P l) := by
  unfold check.row_list rowL
  rw [vec_index _ _ hl]
  simp only [bind_ok, List.getElem?_eq_getElem hl]
  generalize htm : P.terms.val[l.val] = tm at hv
  cases tm
  case Rows d i =>
    obtain ⟨pd, hpd⟩ := hv d i rfl
    obtain ⟨dd, hdd, hpd'⟩ := paramDecl_get hpd
    simp only [hpd, vec_index_of hdd, vec_index_of hpd', bind_ok]
    cases pd.kind <;> simp
  all_goals rfl

theorem row_binder_spec (P : program.Program S) (lists : Slice (Option Usize)) (b l : Usize)
    (hb : lists.val[b.val]? = some (some l)) (hl : l.val < P.terms.val.length)
    (hv : ∀ d i, P.terms.val[l.val] = .Rows d i → ∃ pd, paramDecl P d i = some pd) :
    check.row_binder P lists b = ok (rowB P lists.val b) := by
  have hbl : b.val < lists.val.length := (List.getElem?_eq_some_iff.1 hb).1
  have hbe : lists.val[b.val] = some l := (List.getElem?_eq_some_iff.1 hb).2
  simp [check.row_binder, check.binder_list, slice_index lists b hbl, hbe, rowB, hb,
    row_list_spec P l hl hv]

/-- A projection whose field ranks are bounded strictly. -/
theorem project_strict (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (passes : List (Option Usize)) (R : check.Ranks) (c : Option Usize) (needs : List Usize)
    (r f : Usize) (ds : alloc.vec.Vec Usize) (hds : check.inst_defs syns[r.val]! = ok (some ds)) (m : Nat)
    (h1 : (needs[r.val]!).val ≤ m) (h2 : ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd →
      check.field_of dd f = ok (some fld) → fieldRank R d fld < m) :
    (needs[r.val]!).val ≤ m ∧ ∀ ds', check.inst_defs syns[r.val]! = ok (some ds') →
      ∀ d ∈ ds'.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld ≤ m ∧ (¬ Relaxed P lists passes c r → fieldRank R d fld < m) := by
  refine ⟨h1, fun ds' hds' d hd dd fld hdd hf => ?_⟩
  rw [hds] at hds'
  simp only [ok.injEq, Option.some.injEq] at hds'
  subst hds'
  have := h2 d hd dd fld hdd hf
  exact ⟨by omega, fun _ => this⟩

/-- A projection whose field ranks may be the reader's. -/
theorem project_relaxed (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (passes : List (Option Usize)) (R : check.Ranks) (c : Option Usize) (needs : List Usize)
    (r f : Usize) (ds : alloc.vec.Vec Usize) (hds : check.inst_defs syns[r.val]! = ok (some ds)) (m : Nat)
    (hrel : Relaxed P lists passes c r)
    (h1 : (needs[r.val]!).val ≤ m) (h2 : ∀ d ∈ ds.val, ∀ dd fld, P.defs.val[d.val]? = some dd →
      check.field_of dd f = ok (some fld) → fieldRank R d fld ≤ m) :
    (needs[r.val]!).val ≤ m ∧ ∀ ds', check.inst_defs syns[r.val]! = ok (some ds') →
      ∀ d ∈ ds'.val, ∀ dd fld, P.defs.val[d.val]? = some dd → check.field_of dd f = ok (some fld) →
        fieldRank R d fld ≤ m ∧ (¬ Relaxed P lists passes c r → fieldRank R d fld < m) := by
  refine ⟨h1, fun ds' hds' d hd dd fld hdd hf => ?_⟩
  rw [hds] at hds'
  simp only [ok.injEq, Option.some.injEq] at hds'
  subst hds'
  exact ⟨h2 d hd dd fld hdd hf, fun h => absurd hrel h⟩

theorem need_project_spec (P : program.Program S) (F : check.Facts) (c : Option Usize) (t : Usize)
    (needs : Slice Usize) (syns : List check.Syn) (lists : List (Option Usize)) (R : check.Ranks)
    (hR : Shape P R) (hF : FactsN P syns lists F) (r f : Usize) (ht : t.val < P.terms.val.length)
    (hterm : P.terms.val[t.val] = .Project r f) (hn : needs.val.length = t.val) (hr : r.val < t.val)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j]) :
    ∃ x, check.need_project P F c t needs R = ok x ∧ ∀ n, x = .Ok n →
      NLocal P syns lists F.passes.val R c needs.val needs.val n.val (.Project r f) := by
  have hrl : r.val < P.terms.val.length := by omega
  have hrn : r.val < needs.val.length := by omega
  have hvt := hv t.val ht
  rw [hterm] at hvt
  obtain ⟨ds, hds, hdv⟩ := hvt
  obtain ⟨hri, hins⟩ := hF.insts r.val hrl
  rw [hds] at hins
  simp only [ok.injEq] at hins
  have hdv' : ∀ d ∈ (alloc.vec.Vec.deref ds).val, ∃ dd fld, P.defs.val[d.val]? = some dd ∧
      check.field_of dd f = ok (some fld) ∧ FieldIs dd f (some fld) := by simpa using hdv
  -- the strict bound
  have strict : ∃ x, check.need_fields P needs.val[r.val] (alloc.vec.Vec.deref ds) f t R = ok x ∧
      ∀ n, x = .Ok n → NLocal P syns lists F.passes.val R c needs.val needs.val n.val (.Project r f) := by
    obtain ⟨x, hx, hxi⟩ := need_fields_spec P needs.val[r.val] (alloc.vec.Vec.deref ds) f t R hR hdv'
    refine ⟨x, hx, fun n h => ?_⟩
    obtain ⟨h1, h2⟩ := hxi n h
    exact project_strict P syns lists F.passes.val R c needs.val r f ds hds n.val
      (by rw [get!_eq _ _ hrn]; exact h1) (fun d hd => h2 d (by simpa using hd))
  -- the relaxed bound
  have relaxed : Relaxed P lists F.passes.val c r → ∃ x : core.result.Result Usize check.Rejection, (do
      let i ← Slice.index_usize needs r
      let i1 ← check.field_ranks P 0#usize (alloc.vec.Vec.deref ds) f R
      let i2 ← check.larger i i1
      ok (core.result.Result.Ok i2)) = ok x ∧
      ∀ n, x = .Ok n → NLocal P syns lists F.passes.val R c needs.val needs.val n.val (.Project r f) := by
    intro hrel
    obtain ⟨y, hy, -, hy2⟩ := field_ranks_spec P 0#usize (alloc.vec.Vec.deref ds) f R hR hdv'
    obtain ⟨z, hz, hz1, hz2⟩ := larger_eq needs.val[r.val] y
    refine ⟨_, by simp [slice_index needs r hrn, hy, hz]; rfl, fun n h => ?_⟩
    cases h
    exact project_relaxed P syns lists F.passes.val R c needs.val r f ds hds z.val hrel
      (by rw [get!_eq _ _ hrn]; exact hz1)
      (fun d hd dd fld hdd hf => by have := hy2 d (by simpa using hd) dd fld hdd hf; omega)
  unfold check.need_project
  simp only [vec_index _ _ ht, hterm, bind_ok, vec_index _ _ hri, ← hins, vec_index _ _ hrl]
  generalize hrt : P.terms.val[r.val] = rt
  have hrt' : P.terms.val[r.val]? = some rt := by rw [List.getElem?_eq_getElem hrl, hrt]
  obtain ⟨xs, hxs, hxsi⟩ := strict
  have strict' : ∃ x, (do
      let i ← Slice.index_usize needs r
      check.need_fields P i (alloc.vec.Vec.deref ds) f t R) = ok x ∧
      ∀ n, x = .Ok n → NLocal P syns lists F.passes.val R c needs.val needs.val n.val (.Project r f) :=
    ⟨xs, by simp [slice_index needs r hrn, hxs], hxsi⟩
  cases rt
  all_goals dsimp only
  case Bound b =>
    have hvr := hv r.val hrl
    rw [hrt] at hvr
    obtain ⟨l, hl, hlt⟩ := hvr
    have hll : l.val < P.terms.val.length := by omega
    have hvl : ∀ d i, P.terms.val[l.val] = .Rows d i → ∃ pd, paramDecl P d i = some pd := by
      intro d i he
      have := hv l.val hll
      rw [he] at this
      exact this
    have hb : (alloc.vec.Vec.deref F.lists).val[b.val]? = some (some l) := by simpa [hF.lists] using hl
    rw [row_binder_spec P (alloc.vec.Vec.deref F.lists) b l hb hll hvl]
    simp only [bind_ok, deref_val, hF.lists]
    by_cases hrow : rowB P lists b = true
    · simp only [hrow, ite_true]
      exact relaxed (by simp [Relaxed, hrt', hrow])
    · simp only [hrow]
      exact strict'
  case Implicit g =>
    have hvr := hv r.val hrl
    rw [hrt] at hvr
    have hgp : g.val < F.passes.val.length := by rw [hF.passes]; exact hvr
    simp only [vec_index _ _ hgp, bind_ok]
    by_cases hc : c = some g
    · subst hc
      simp only [check.same_ctx, decide_true, bind_ok, ite_true]
      by_cases hp : (F.passes.val[g.val]).isSome = true
      · simp only [core.option.Option.is_some, hp, ite_true]
        exact relaxed (by simp [Relaxed, hrt', get!_eq _ _ hgp, hp])
      · simp only [core.option.Option.is_some, hp]
        exact strict'
    · have hsc : check.same_ctx c (some g) = ok false := by
        cases c with
        | none => rfl
        | some x =>
          have hne : x ≠ g := fun he => hc (by rw [he])
          simp [check.same_ctx, hne]
      simp only [hsc, bind_ok]
      exact strict'
  all_goals exact strict'

theorem scale_need_spec (P : program.Program S) (f u t : Usize) (R : check.Ranks) (hR : Shape P R)
    (hv : ∃ fam, UnitOf P f u fam) :
    ∃ r, check.scale_need P f u t R = ok r ∧ ∀ n, r = .Ok n → ∀ fam a, P.families.val[f.val]? = some fam →
      fam.units.val[u.val]? = some (.Term a) → rs R f u < n.val := by
  obtain ⟨fam, hfam, hu⟩ := hv
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.1 hfam
  unfold check.scale_need
  cases hd : isTermL (P.families.val[f.val].units.val[u.val]'hu) with
  | false =>
    refine ⟨_, by simp [vec_index _ _ hf, dynamic_unit_eq _ u hu, hd]; rfl, fun n h fam' a hfam' ha => ?_⟩
    rw [hfam] at hfam'; cases hfam'
    rw [List.getElem?_eq_getElem hu] at ha
    rw [Option.some.inj ha] at hd
    simp [isTermL] at hd
  | true =>
    have h1 : f.val < R.scales.val.length := by rw [hR.scales]; exact hf
    have h2 : u.val < R.scales.val[f.val].val.length := by rw [hR.scale _ h1 hf]; exact hu
    obtain ⟨r, hr, hri⟩ := need_member R.scales.val[f.val].val[u.val] t
    refine ⟨r, by simp [vec_index _ _ hf, dynamic_unit_eq _ u hu, hd, vec_index _ _ h1, vec_index_usize _ _ h2, hr],
      fun n h fam' a _ _ => ?_⟩
    rw [rs_get R f u h1 h2]; exact hri n h

theorem opt_need_spec (c : Option Usize) (needs : Slice Usize) (hc : ∀ x, c = some x → x.val < needs.val.length) :
    ∃ r, check.opt_need c needs = ok r ∧ ∀ x, c = some x → (needs.val[x.val]!).val ≤ r.val := by
  cases c with
  | none => exact ⟨_, rfl, fun x h => by cases h⟩
  | some x =>
    have hx := hc x rfl
    exact ⟨_, by simp [check.opt_need, slice_index needs x hx]; rfl, fun y h => by cases h; rw [get!_eq _ _ hx]⟩

theorem need_term_spec (P : program.Program S) (F : check.Facts) (c : Option Usize) (t : Usize)
    (needs strict : Slice Usize) (syns : List check.Syn) (lists : List (Option Usize)) (R : check.Ranks)
    (hR : Shape P R) (hF : FactsN P syns lists F) (ht : t.val < P.terms.val.length)
    (hn : needs.val.length = t.val) (hst : t.val ≤ strict.val.length)
    (hk : ∀ k ∈ kidsOf P.terms.val[t.val], k.1.val < t.val)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j]) :
    ∃ r, check.need_term P F c t needs strict R = ok r ∧ ∀ n, r = .Ok n →
      NLocal P syns lists F.passes.val R c needs.val strict.val n.val P.terms.val[t.val] := by
  have hk' : ∀ k ∈ kidsOf P.terms.val[t.val], k.1.val < needs.val.length := fun k h => hn ▸ hk k h
  have hks : ∀ k ∈ kidsOf P.terms.val[t.val], k.1.val < strict.val.length := fun k h => by
    have := hk k h; omega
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
  have hvt := hv t.val ht
  unfold check.need_term
  simp only [vec_index _ _ ht, bind_ok]
  generalize hterm : P.terms.val[t.val] = term at hk hk' hks hvt
  cases term with
  | Param d i =>
    obtain ⟨h1, h2⟩ := hparam d i hvt
    rw [get!_eq _ _ h1] at h2
    obtain ⟨r, hr, hri⟩ := need_member R.params.val[d.val].val[i.val] t
    refine ⟨r, by simp [vec_index _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rp R d i < n.val
    rw [rp_get R d i h1 h2]; exact hri n h
  | Rows d i =>
    obtain ⟨h1, h2⟩ := hparam d i hvt
    rw [get!_eq _ _ h1] at h2
    obtain ⟨r, hr, hri⟩ := need_member R.params.val[d.val].val[i.val] t
    refine ⟨r, by simp [vec_index _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rp R d i < n.val
    rw [rp_get R d i h1 h2]; exact hri n h
  | Result d i =>
    obtain ⟨rd, h⟩ := hvt
    simp only [resultDecl, Option.bind_eq_some_iff] at h
    obtain ⟨dd, hdd, hrd⟩ := h
    obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
    have h1 : d.val < R.results.val.length := by rw [hR.results]; exact hd
    have h2 : i.val < R.results.val[d.val].val.length := by
      rw [hR.result _ h1 hd]; exact (List.getElem?_eq_some_iff.1 hrd).1
    obtain ⟨r, hr, hri⟩ := need_member R.results.val[d.val].val[i.val] t
    refine ⟨r, by simp [vec_index _ _ h1, vec_index_usize _ _ h2, hr], fun n h => ?_⟩
    show rr R d i < n.val
    rw [rr_get R d i h1 h2]; exact hri n h
  | Implicit g =>
    have h1 : g.val < R.implicits.val.length := by rw [hR.implicits]; exact hvt
    obtain ⟨r, hr, hri⟩ := need_member R.implicits.val[g.val] t
    refine ⟨r, by simp [vec_index _ _ h1, hr], fun n h => ?_⟩
    show ri R g < n.val
    rw [ri_get R g h1]; exact hri n h
  | Bound b =>
    obtain ⟨l, hl, hlt⟩ := hvt
    have hl' : (alloc.vec.Vec.deref F.lists).val[b.val]? = some (some l) := by simpa [hF.lists] using hl
    have hb : b.val < (alloc.vec.Vec.deref F.lists).val.length := (List.getElem?_eq_some_iff.1 hl').1
    have hle : (alloc.vec.Vec.deref F.lists).val[b.val] = some l := (List.getElem?_eq_some_iff.1 hl').2
    have hln : l.val < strict.val.length := by omega
    obtain ⟨r, hr, hri⟩ := need_member strict.val[l.val] t
    refine ⟨r, by simp only [check.binder_list, slice_index _ b hb, hle, bind_ok,
      slice_index strict l hln, hr], fun n h l' hl'' => ?_⟩
    rw [hl] at hl''; cases hl''
    rw [get!_eq _ _ hln]; exact hri n h
  | Project r f =>
    have hr : r.val < t.val := hk (r, none) (by simp [kidsOf])
    obtain ⟨x, hx, hxi⟩ := need_project_spec P F c t needs syns lists R hR hF r f ht hterm hn hr hv
    exact ⟨x, hx, fun n h => hxi n h⟩
  | Select key cands =>
    have hkey : key.val < needs.val.length := hk' (key, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := need_candidates_spec needs.val[key.val] (alloc.vec.Vec.deref cands) needs
      (fun c hc => hk' (c.2, none) (by simp [kidsOf]; exact Or.inr ⟨c.1, by simpa using hc⟩))
    refine ⟨_, by simp [slice_index needs key hkey, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hkey]; exact hx1, fun c hc => hx2 c (by simpa using hc)⟩
  | Op o ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | And ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | Or ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | ListLit ts =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨_, by simp [hx]; rfl, fun n h => by cases h; exact fun c hc => hx2 c (by simpa using hc)⟩
  | Choose d bs =>
    have hd : d.val < needs.val.length := hk' (d, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := need_branches_spec needs.val[d.val] (alloc.vec.Vec.deref bs) needs
      (fun b hb => ⟨hk' (b.1, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩),
        hk' (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩)⟩)
    refine ⟨_, by simp [slice_index needs d hd, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hd]; exact hx1, fun b hb => hx2 b (by simpa using hb)⟩
  | IsVeto c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | First c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | Last c =>
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    exact ⟨_, by simp [slice_index needs c hc]; rfl, fun n h => by
      cases h; show (needs.val[c.val]!).val ≤ _; rw [get!_eq _ _ hc]⟩
  | Top l c =>
    have hl : l.val < needs.val.length := hk' (l, none) (by simp [kidsOf])
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := larger_eq needs.val[l.val] needs.val[c.val]
    refine ⟨_, by simp [slice_index needs l hl, slice_index needs c hc, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hl]; exact hx1, by rw [get!_eq _ _ hc]; exact hx2⟩
  | Append l c =>
    have hl : l.val < needs.val.length := hk' (l, none) (by simp [kidsOf])
    have hc : c.val < needs.val.length := hk' (c, none) (by simp [kidsOf])
    obtain ⟨x, hx, hx1, hx2⟩ := larger_eq needs.val[l.val] needs.val[c.val]
    refine ⟨_, by simp [slice_index needs l hl, slice_index needs c hc, hx]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨by rw [get!_eq _ _ hl]; exact hx1, by rw [get!_eq _ _ hc]; exact hx2⟩
  | Map l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs strict (hks (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, hx, hxi⟩
  | Fold k l b body z =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs strict (hks (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, hx, hxi⟩
  | Filter l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs strict (hks (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, hx, hxi⟩
  | «Sort» l b body desc =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs strict (hks (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, hx, hxi⟩
  | Find l b body =>
    obtain ⟨x, hx, hxi⟩ := need_list_op l body t needs strict (hks (l, none) (by simp [kidsOf]))
      (hk' (body, some b) (by simp [kidsOf]))
    exact ⟨x, hx, hxi⟩
  | MeasLit x f u o w =>
    obtain ⟨r, hr, hri⟩ := scale_need_spec P f u t R hR hvt
    cases r with
    | Err e => exact ⟨_, by simp [hr]; rfl, fun n h => by cases h⟩
    | Ok m =>
      obtain ⟨y, hy, hyi⟩ := opt_need_spec w needs (fun c hc => hk' (c, none) (by simp [kidsOf, hc, optKid]))
      obtain ⟨z, hz, hz1, hz2⟩ := larger_eq m y
      refine ⟨_, by simp [hr, hy, hz]; rfl, fun n h => ?_⟩
      cases h
      exact ⟨fun fam a h1 h2 => by have := hri m rfl fam a h1 h2; omega, fun c hc => by have := hyi c hc; omega⟩
  | Conv e f u b =>
    have he : e.val < needs.val.length := hk' (e, none) (by simp [kidsOf])
    obtain ⟨r, hr, hri⟩ := scale_need_spec P f u t R hR hvt
    cases r with
    | Err er => exact ⟨_, by simp [slice_index needs e he, hr]; rfl, fun n h => by cases h⟩
    | Ok m =>
      obtain ⟨z, hz, hz1, hz2⟩ := larger_eq needs.val[e.val] m
      refine ⟨_, by simp [slice_index needs e he, hr, hz]; rfl, fun n h => ?_⟩
      cases h
      exact ⟨by rw [get!_eq _ _ he]; exact hz1, fun fam a h1 h2 => by have := hri m rfl fam a h1 h2; omega⟩
  | Mop o ts r w =>
    obtain ⟨x, hx, -, hx2⟩ := need_ids_spec 0#usize (alloc.vec.Vec.deref ts) needs
      (fun c hc => hk' (c, none) (by simp [kidsOf]; exact Or.inl (by simpa using hc)))
    obtain ⟨y, hy, hyi⟩ := opt_need_spec w needs (fun c hc => hk' (c, none) (by simp [kidsOf, hc, optKid]))
    obtain ⟨z, hz, hz1, hz2⟩ := larger_eq x y
    refine ⟨_, by simp [hx, hy, hz]; rfl, fun n h => ?_⟩
    cases h
    exact ⟨fun c hc => by have := hx2 c (by simpa using hc); omega, fun c hc => by have := hyi c hc; omega⟩
  | Mfold k l b body r z =>
    have hl : l.val < strict.val.length := hks (l, none) (by simp [kidsOf])
    have hb : body.val < needs.val.length := hk' (body, some b) (by simp [kidsOf])
    obtain ⟨s1, hs1, hs1i⟩ := need_member strict.val[l.val] t
    cases s1 with
    | Err e => exact ⟨_, by simp [slice_index strict l hl, hs1]; rfl, fun n h => by cases h⟩
    | Ok m =>
      obtain ⟨x1, hx1, hx1a, hx1b⟩ := larger_eq m needs.val[body.val]
      obtain ⟨y, hy, hyi⟩ := opt_need_spec z needs (fun c hc => hk' (c, none) (by simp [kidsOf, hc, optKid]))
      obtain ⟨x2, hx2, hx2a, hx2b⟩ := larger_eq x1 y
      refine ⟨_, by simp [slice_index strict l hl, hs1, slice_index needs body hb, hx1, hy, hx2]; rfl,
        fun n h => ?_⟩
      cases h
      have := hs1i m rfl
      refine ⟨by rw [get!_eq _ _ hl]; omega, by rw [get!_eq _ _ hb]; omega, fun c hc => ?_⟩
      have := hyi c hc; omega
  | Lit l => exact ⟨_, rfl, fun n h => trivial⟩
  | Veto m => exact ⟨_, rfl, fun n h => trivial⟩
  | Apply d nm args provides callees => exact ⟨_, rfl, fun n h => trivial⟩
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
  case MeasLit n f u o w => obtain ⟨fam, h1, -⟩ := h; exact ⟨fam, h1⟩
  case Conv e f u b => obtain ⟨fam, s, h1, -⟩ := h; exact ⟨fam, h1⟩
  all_goals trivial

/-- The bounds the lists of list operators and element binders are read at, for term `j`
in context `c`: in the strict context the strict bounds before `j`, else `strict`. -/
def lneedsOf : Option Usize → List Usize → List Usize → Nat → List Usize
  | none, needs, _, j => needs.take j
  | some _, _, strict, _ => strict

/-- What the bound pass establishes for every term, in context `c`. -/
def NeedsOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (passes : List (Option Usize)) (R : check.Ranks) (c : Option Usize) (needs strict : List Usize) : Prop :=
  needs.length = P.terms.val.length ∧ ∀ j (h : j < P.terms.val.length),
    NLocal P syns lists passes R c (needs.take j) (lneedsOf c needs strict j) (needs[j]!).val P.terms.val[j]

theorem needs_of_spec (P : program.Program S) (F : check.Facts) (c : Option Usize) (strict : Slice Usize)
    (syns : List check.Syn) (lists : List (Option Usize)) (R : check.Ranks) (hR : Shape P R)
    (hF : FactsN P syns lists F) (hst : c ≠ none → P.terms.val.length ≤ strict.val.length)
    (hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (hv : ∀ j (h : j < P.terms.val.length), TermValid P syns lists j P.terms.val[j]) :
    ∃ r, check.needs_of P F c strict R = ok r ∧ ∀ needs, r = .Ok needs →
      NeedsOK P syns lists F.passes.val R c needs.val strict.val := by
  unfold check.needs_of check.needs_of_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.needs_of_loop.body P F c strict R p.1 p.2)
    P.terms.val.length id
    (fun i (needs : alloc.vec.Vec Usize) => needs.val.length = i ∧ ∀ j (h : j < i) (h' : j < P.terms.val.length),
      NLocal P syns lists F.passes.val R c (needs.val.take j) (lneedsOf c needs.val strict.val j)
        (needs.val[j]!).val P.terms.val[j])
    (by
      intro i needs hi ⟨h1, h2⟩
      obtain ⟨nx, hnx, hnxv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      have hmax : needs.val.length < Usize.max := by have := P.terms.property; omega
      -- the bound of term `i`, and what it establishes
      have step : ∃ x, check.need_step (.Ok needs) P F c i strict R = ok x ∧ ∀ v, x = .Ok v →
          v.val.length = i.val + 1 ∧ ∀ j (h : j < i.val + 1) (h' : j < P.terms.val.length),
            NLocal P syns lists F.passes.val R c (v.val.take j) (lneedsOf c v.val strict.val j)
              (v.val[j]!).val P.terms.val[j] := by
        have fin : ∀ (n : Usize) (v : alloc.vec.Vec Usize), v.val = needs.val ++ [n] →
            NLocal P syns lists F.passes.val R c needs.val (lneedsOf c needs.val strict.val i.val) n.val
              P.terms.val[i.val] →
            v.val.length = i.val + 1 ∧ ∀ j (h : j < i.val + 1) (h' : j < P.terms.val.length),
              NLocal P syns lists F.passes.val R c (v.val.take j) (lneedsOf c v.val strict.val j)
                (v.val[j]!).val P.terms.val[j] := by
          intro n v hvv hloc
          refine ⟨by simp [hvv, h1], fun j hj hj' => ?_⟩
          rw [hvv]
          by_cases hji : j < i.val
          · have hle : (lneedsOf c (needs.val ++ [n]) strict.val j) = lneedsOf c needs.val strict.val j := by
              cases c with
              | none => simp only [lneedsOf]; exact take_append_get _ _ _ (by omega)
              | some _ => rfl
            rw [take_append_get _ _ _ (by omega), get_append_lt _ _ _ (by omega), hle]
            exact h2 j hji hj'
          · have hje : j = i.val := by omega
            subst hje
            have hle : (lneedsOf c (needs.val ++ [n]) strict.val i.val) = lneedsOf c needs.val strict.val i.val := by
              cases c with
              | none => simp only [lneedsOf]; rw [take_len_append _ _ _ h1, ← h1, List.take_length]
              | some _ => rfl
            rw [take_len_append _ _ _ h1, get_len_append _ _ _ h1, hle]
            exact hloc
        cases c with
        | none =>
          obtain ⟨x, hx, hxi⟩ := need_term_spec P F none i (alloc.vec.Vec.deref needs)
            (alloc.vec.Vec.deref needs) syns lists R hR hF hi (by simpa using h1) (by simp [h1])
            (hk i.val hi) hv
          cases x with
          | Err e => exact ⟨.Err e, by simp [check.need_step, hx], fun v h => by cases h⟩
          | Ok n =>
            obtain ⟨v, hv', hvv⟩ := push_eq needs n hmax
            refine ⟨.Ok v, by simp [check.need_step, hx, hv'], fun v' h => ?_⟩
            cases h
            refine fin n v hvv ?_
            have := hxi n rfl
            simp only [deref_val] at this
            simpa only [lneedsOf, ← h1, List.take_length] using this
        | some g =>
          obtain ⟨x, hx, hxi⟩ := need_term_spec P F (some g) i (alloc.vec.Vec.deref needs)
            strict syns lists R hR hF hi (by simpa using h1) (by have := hst (by simp); omega)
            (hk i.val hi) hv
          cases x with
          | Err e => exact ⟨.Err e, by simp [check.need_step, hx], fun v h => by cases h⟩
          | Ok n =>
            obtain ⟨v, hv', hvv⟩ := push_eq needs n hmax
            refine ⟨.Ok v, by simp [check.need_step, hx, hv'], fun v' h => ?_⟩
            cases h
            refine fin n v hvv ?_
            have := hxi n rfl
            simpa only [deref_val, lneedsOf] using this
      obtain ⟨x, hx, hxi⟩ := step
      exact ⟨x, nx, by simp [check.needs_of_loop.body, hi, hx, hnx], hnxv, hxi⟩)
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
