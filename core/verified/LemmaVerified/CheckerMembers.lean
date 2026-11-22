import LemmaVerified.CheckerPass

/-!
# Proof 2: the member pass

`check.check_members` accepts the parameters, results, providers and implicits of a
program only if their terms have no free binder, read only their own definition, and
fit their declared types (`MembersOK`).
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- A member's term `a`, of definition `d` (none for a global), of type `ty` if given. -/
def MemberOK (scopes : List check.Scope) (syns : List check.Syn) (a : Usize) (d : Option Usize)
    (ty : Option program.Ty) : Prop :=
  a.val < scopes.length ∧ scopes[a.val]!.free.val = [] ∧
    (∀ o, scopes[a.val]!.owner = some o → d = some o) ∧ ∀ t, ty = some t → Sem syns[a.val]! (absTy t)

def predTerms : program.Pred → List Usize
  | .Minimum a => [a]
  | .Maximum a => [a]
  | .Options ts => ts.val

/-- `LemmaCore.ParamOK`, on the Rust declaration. -/
def KindOK (P : program.Program S) (pd : program.ParamDecl) : Prop :=
  match pd.kind with
  | .Scalar => True
  | .List => 1 ≤ pd.ty.lists.val
  | .Rows rd => rd.val < P.defs.val.length ∧ pd.ty.lists.val = 1 ∧ ∃ ds, pd.ty.base = .Inst ds ∧ ds.val = [rd]

/-- `LemmaCore.ParamOK.measure`, on the Rust declaration: the family of a measure
parameter, or of a list of measures, exists, its origin is a member term of an instance of
the family's owner, and without an origin the family is static or the parameter's
definition owns it. Only a measure parameter or a list of measures has an origin. -/
def OriginOK (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn) (d : Usize)
    (pd : program.ParamDecl) : Prop :=
  match elemMeasP pd.ty with
  | some (f, _) => ∃ fam, P.families.val[f.val]? = some fam ∧
      (∀ a, pd.origin = some a → ∃ v : alloc.vec.Vec Usize, v.val = [fam.owner] ∧
        MemberOK scopes syns a (some d) (some ⟨0#usize, .Inst v⟩)) ∧
      (pd.origin = none → staticL fam = true ∨ fam.owner = d)
  | none => pd.origin = none

def ParamMembersOK (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn)
    (d : Usize) (pd : program.ParamDecl) : Prop :=
  pd.name.val < P.names.val.length ∧ KindOK P pd ∧
    (∀ a, pd.default = some a → MemberOK scopes syns a (some d) (some pd.ty)) ∧
    (∀ pr ∈ pd.preds.val, ∀ a ∈ predTerms pr, MemberOK scopes syns a (some d) none) ∧
    OriginOK P scopes syns d pd

/-- A unit's scale: a number, or a member term of the family's owner of type number. -/
def ScaleOK (inst : program.Scalar S) (scopes : List check.Scope) (syns : List check.Syn) (owner : Usize) :
    program.Scale S → Prop
  | .Lit s => inst.kind s = ok .Number
  | .Term a => MemberOK scopes syns a (some owner) (some numberTy)

/-- What the member pass establishes of the families (`LemmaCore.WTProgram.families`). -/
def FamiliesOK (inst : program.Scalar S) (P : program.Program S) (scopes : List check.Scope)
    (syns : List check.Syn) : Prop :=
  ∀ (f : Nat) fam, P.families.val[f]? = some fam → fam.owner.val < P.defs.val.length ∧
    ∀ (u : Nat) sc, fam.units.val[u]? = some sc → ScaleOK inst scopes syns fam.owner sc

/-- What the member pass establishes. -/
structure MembersOK (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn) : Prop where
  params : ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∀ pd ∈ dd.params.val,
    ParamMembersOK P scopes syns d pd
  results : ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∀ rd ∈ dd.results.val,
    rd.name.val < P.names.val.length ∧ MemberOK scopes syns rd.body (some d) (some rd.ty)
  providers : ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∀ pv ∈ dd.providers.val,
    ∃ ig, P.implicits.val[pv.1.val]? = some ig ∧ MemberOK scopes syns pv.2 (some d) (some ig.ty)
  implicits : ∀ ig ∈ P.implicits.val, match ig.root with
    | .Global a => MemberOK scopes syns a none (some ig.ty)
    | _ => absTy ig.ty = .scalar .Date
  implicitFams : ∀ ig ∈ P.implicits.val, ∀ f s, ig.ty.base = .Measure f s → f.val < P.families.val.length

theorem member_scope_spec (sc : check.Scope) (d : Option Usize) :
    ∃ r, check.member_scope sc d = ok r ∧
      (r = none → sc.free.val = [] ∧ ∀ o, sc.owner = some o → d = some o) := by
  unfold check.member_scope
  by_cases he : sc.free.val = []
  · rcases ho : sc.owner with _ | o
    · exact ⟨none, by simp [is_empty_eq, he], fun _ => ⟨he, fun o h => by cases h⟩⟩
    · cases d with
      | none => exact ⟨_, by simp [is_empty_eq, he]; rfl, fun h => by cases h⟩
      | some e =>
        by_cases hoe : o = e
        · subst hoe
          exact ⟨none, by simp [is_empty_eq, he], fun _ => ⟨he, fun o' h => by cases h; rfl⟩⟩
        · exact ⟨_, by simp [is_empty_eq, he, hoe]; rfl, fun h => by cases h⟩
  · exact ⟨_, by simp [is_empty_eq, he]; rfl, fun h => by cases h⟩

theorem member_term_spec (a : Usize) (d : Option Usize) (ty : Option program.Ty)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.member_term a d ty scopes syns = ok r ∧ (r = none → MemberOK scopes.val syns.val a d ty) := by
  unfold check.member_term
  by_cases ha : scopes.val.length ≤ a.val
  · exact ⟨_, by simp [ha]; rfl, fun h => by cases h⟩
  · have ha' : a.val < scopes.val.length := by omega
    have ha2 : a.val < syns.val.length := by omega
    obtain ⟨o, ho, hoi⟩ := member_scope_spec scopes.val[a.val] d
    cases o with
    | some x => exact ⟨_, by simp [ha, slice_index scopes a ha', ho]; rfl, fun h => by cases h⟩
    | none =>
      obtain ⟨h1, h2⟩ := hoi rfl
      cases ty with
      | none => exact ⟨none, by simp [ha, slice_index scopes a ha', ho], fun _ =>
          ⟨ha', by rw [get!_eq _ _ ha']; exact h1, by rw [get!_eq _ _ ha']; exact h2,
            fun t h => by cases h⟩⟩
      | some t =>
        obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[a.val] t
        cases b with
        | false => exact ⟨_, by simp [ha, slice_index scopes a ha', ho, slice_index syns a ha2, hb]; rfl,
            fun h => by cases h⟩
        | true => exact ⟨none, by simp [ha, slice_index scopes a ha', ho, slice_index syns a ha2, hb], fun _ =>
            ⟨ha', by rw [get!_eq _ _ ha']; exact h1, by rw [get!_eq _ _ ha']; exact h2,
              fun t' h => by cases h; rw [get!_eq _ _ ha2]; exact hbi rfl⟩⟩

theorem first_reason_none {f n : Option check.Reason} :
    ∃ r, check.first_reason f n = ok r ∧ (r = none → f = none ∧ n = none) := by
  unfold check.first_reason
  cases f with
  | none => exact ⟨n, rfl, fun h => ⟨rfl, h⟩⟩
  | some x => exact ⟨_, rfl, fun h => by cases h⟩

theorem member_terms_spec (ts : Slice Usize) (d : Usize) (scopes : Slice check.Scope) (syns : Slice check.Syn)
    (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.member_terms ts d scopes syns = ok r ∧
      (r = none → ∀ a ∈ ts.val, MemberOK scopes.val syns.val a (some d) none) := by
  unfold check.member_terms check.member_terms_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.member_terms_loop.body d scopes syns p.1 p.2) ts id
    (fun i found => found = none → ∀ a ∈ ts.val.take i, MemberOK scopes.val syns.val a (some d) none)
    (by
      intro i st hi hinv
      obtain ⟨m, hm, hmi⟩ := member_term_spec ts.val[i] (some d) none scopes syns hlen
      obtain ⟨r, hr, hri⟩ := @first_reason_none st m
      refine ⟨r, by simp [check.member_terms_loop.body, next_lt ts i hi, hm, hr], fun h a ha => ?_⟩
      obtain ⟨h1, h2⟩ := hri h
      rcases (mem_take_succ ts.val i hi a).1 ha with ha | rfl
      · exact hinv h1 a ha
      · exact hmi h2)
    (by intro i st hi; simp [check.member_terms_loop.body, next_ge ts i hi])
    0 none (fun _ a ha => by simp at ha) (Nat.zero_le _)
  exact ⟨st, hl, fun h a ha => hi h a (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem check_preds_spec (preds : Slice program.Pred) (d : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.check_preds preds d scopes syns = ok r ∧
      (r = none → ∀ pr ∈ preds.val, ∀ a ∈ predTerms pr, MemberOK scopes.val syns.val a (some d) none) := by
  unfold check.check_preds check.check_preds_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.check_preds_loop.body d scopes syns p.1 p.2) preds id
    (fun i found => found = none → ∀ pr ∈ preds.val.take i, ∀ a ∈ predTerms pr,
      MemberOK scopes.val syns.val a (some d) none)
    (by
      intro i st hi hinv
      have hp : ∃ m, check.pred_reason preds.val[i] d scopes syns = ok m ∧
          (m = none → ∀ a ∈ predTerms preds.val[i], MemberOK scopes.val syns.val a (some d) none) := by
        unfold check.pred_reason
        rcases preds.val[i] with a | a | ts
        · obtain ⟨m, hm, hmi⟩ := member_term_spec a (some d) none scopes syns hlen
          exact ⟨m, hm, fun h x hx => by simp [predTerms] at hx; subst hx; exact hmi h⟩
        · obtain ⟨m, hm, hmi⟩ := member_term_spec a (some d) none scopes syns hlen
          exact ⟨m, hm, fun h x hx => by simp [predTerms] at hx; subst hx; exact hmi h⟩
        · obtain ⟨m, hm, hmi⟩ := member_terms_spec (alloc.vec.Vec.deref ts) d scopes syns hlen
          exact ⟨m, hm, fun h x hx => hmi h x (by simpa [predTerms] using hx)⟩
      obtain ⟨m, hm, hmi⟩ := hp
      obtain ⟨r, hr, hri⟩ := @first_reason_none st m
      refine ⟨r, by simp [check.check_preds_loop.body, next_lt preds i hi, hm, hr], fun h pr hpr => ?_⟩
      obtain ⟨h1, h2⟩ := hri h
      rcases (mem_take_succ preds.val i hi pr).1 hpr with hpr | rfl
      · exact hinv h1 pr hpr
      · exact hmi h2)
    (by intro i st hi; simp [check.check_preds_loop.body, next_ge preds i hi])
    0 none (fun _ a ha => by simp at ha) (Nat.zero_le _)
  exact ⟨st, hl, fun h pr hpr => hi h pr (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem kind_ok_spec (P : program.Program S) (pd : program.ParamDecl) :
    ∃ b, check.kind_ok P pd = ok b ∧ (b = true → KindOK P pd) := by
  unfold check.kind_ok KindOK
  rcases hk : pd.kind with _ | _ | rd
  · exact ⟨true, rfl, fun _ => trivial⟩
  · refine ⟨decide (1#usize ≤ pd.ty.lists), by simp, fun h => ?_⟩
    simp only [decide_eq_true_eq] at h
    scalar_tac
  · by_cases hr : rd.val < P.defs.val.length
    · have hr' : rd < alloc.vec.Vec.len P.defs := hr
      by_cases h1 : pd.ty.lists = 1#usize
      · rcases hb : pd.ty.base with _ | _ | ds | ⟨f, sz⟩
        · exact ⟨false, by simp [hr', h1], fun h => by cases h⟩
        · exact ⟨false, by simp [hr', h1], fun h => by cases h⟩
        · by_cases hl : ds.val.length = 1
          · have hl' : alloc.vec.Vec.len ds = 1#usize := by scalar_tac
            have h0 : (0#usize).val < ds.val.length := by simp; omega
            refine ⟨decide (ds.val[0] = rd), by simp [hr', h1, hl', vec_index _ _ h0], fun h => ?_⟩
            simp only [decide_eq_true_eq] at h
            refine ⟨hr, by rw [h1]; rfl, ds, rfl, ?_⟩
            obtain ⟨x, hx⟩ : ∃ x, ds.val = [x] := List.length_eq_one_iff.1 hl
            simp only [hx, List.getElem_cons_zero] at h
            rw [hx, h]
          · have hl' : ¬ alloc.vec.Vec.len ds = 1#usize := fun h => hl (by scalar_tac)
            exact ⟨false, by simp [hr', h1, hl'], fun h => by cases h⟩
        · exact ⟨false, by simp [hr', h1], fun h => by cases h⟩
      · exact ⟨false, by simp [hr', h1], fun h => by cases h⟩
    · have hr' : ¬ rd < alloc.vec.Vec.len P.defs := hr
      exact ⟨false, by simp [hr'], fun h => by cases h⟩

theorem origin_reason_spec (P : program.Program S) (d : Usize) (pd : program.ParamDecl)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.origin_reason P d pd scopes syns = ok r ∧ (r = none → OriginOK P scopes.val syns.val d pd) := by
  unfold check.origin_reason OriginOK
  cases hm : elemMeasP pd.ty with
  | none =>
    cases ho : pd.origin with
    | none => exact ⟨none, by simp [elem_measure_of_eq, hm], fun _ => rfl⟩
    | some a => exact ⟨_, by simp [elem_measure_of_eq, hm]; rfl, fun h => by cases h⟩
  | some x =>
    obtain ⟨f, sz⟩ := x
    by_cases hf : P.families.val.length ≤ f.val
    · exact ⟨_, by simp [elem_measure_of_eq, hm, hf]; rfl, fun h => by cases h⟩
    · have hf' : f.val < P.families.val.length := by omega
      have hfam : P.families.val[f.val]? = some P.families.val[f.val] := List.getElem?_eq_getElem hf'
      cases ho : pd.origin with
      | none =>
        cases hs : staticL P.families.val[f.val] with
        | true =>
          refine ⟨none, by simp [elem_measure_of_eq, hm, hf, vec_index_usize _ _ hf', is_static_eq, hs], fun _ => ?_⟩
          exact ⟨_, hfam, (fun a h => by cases h), fun _ => Or.inl hs⟩
        | false =>
          by_cases hd : P.families.val[f.val].owner = d
          · have hd' : P.families.val[f.val].owner.val = d.val := by rw [hd]
            exact ⟨none, by simp [elem_measure_of_eq, hm, hf, vec_index_usize _ _ hf', is_static_eq, hs, hd'], fun _ =>
              ⟨_, hfam, (fun a h => by cases h), fun _ => Or.inr hd⟩⟩
          · have hd' : ¬ P.families.val[f.val].owner.val = d.val := fun e => hd ((usize_eq_iff _ _).2 e)
            exact ⟨_, by simp [elem_measure_of_eq, hm, hf, vec_index_usize _ _ hf', is_static_eq, hs, hd']; rfl,
              fun h => by cases h⟩
      | some a =>
        obtain ⟨v, hv, hvv⟩ := inst_ty_spec P.families.val[f.val].owner
        obtain ⟨m, hmm, hmi⟩ := member_term_spec a (some d) (some ⟨0#usize, .Inst v⟩) scopes syns hlen
        exact ⟨m, by simp [elem_measure_of_eq, hm, hf, vec_index_usize _ _ hf', hv, hmm], fun h =>
          ⟨_, hfam, (fun a' h' => by cases h'; exact ⟨v, hvv, hmi h⟩), fun h' => by cases h'⟩⟩

theorem check_param_ok (P : program.Program S) (d i : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].params.val.length) :
    ∃ r, check.check_param P d i scopes syns = ok r ∧
      (r = .Ok () → ParamMembersOK P scopes.val syns.val d P.defs.val[d.val].params.val[i.val]) := by
  unfold check.check_param
  generalize hpd : P.defs.val[d.val].params.val[i.val] = pd
  have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].params i = ok pd := by
    rw [vec_index_usize _ _ hi, hpd]
  by_cases hn : P.names.val.length ≤ pd.name.val
  · exact ⟨_, by simp [vec_index _ _ hd, hidx, hn]; rfl, fun h => by simp at h⟩
  · obtain ⟨b, hb, hbi⟩ := kind_ok_spec P pd
    cases b with
    | false => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb]; rfl, fun h => by simp at h⟩
    | true =>
      obtain ⟨q, hq, hqi⟩ := check_preds_spec (alloc.vec.Vec.deref pd.preds) d scopes syns hlen
      obtain ⟨og, hog, hogi⟩ := origin_reason_spec P d pd scopes syns hlen
      rcases hdf : pd.default with _ | a
      · cases og with
        | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hog]; rfl, fun h => by simp at h⟩
        | none =>
          cases q with
          | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hog, hq]; rfl, fun h => by simp at h⟩
          | none =>
            exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hog, hq]; rfl, fun _ =>
              ⟨by omega, hbi rfl, fun a h => (by rw [hdf] at h; cases h), by simpa using hqi rfl, hogi rfl⟩⟩
      · obtain ⟨m, hm, hmi⟩ := member_term_spec a (some d) (some pd.ty) scopes syns hlen
        cases m with
        | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hm]; rfl, fun h => by simp at h⟩
        | none =>
          cases og with
          | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hm, hog]; rfl, fun h => by simp at h⟩
          | none =>
            cases q with
            | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hm, hog, hq]; rfl,
                fun h => by simp at h⟩
            | none =>
              exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hdf, hm, hog, hq]; rfl, fun _ =>
                ⟨by omega, hbi rfl, fun a' h => (by rw [hdf] at h; cases h; exact hmi rfl), by simpa using hqi rfl,
                  hogi rfl⟩⟩

theorem check_result_ok (P : program.Program S) (d i : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].results.val.length) :
    ∃ r, check.check_result P d i scopes syns = ok r ∧ (r = .Ok () →
      P.defs.val[d.val].results.val[i.val].name.val < P.names.val.length ∧
      MemberOK scopes.val syns.val P.defs.val[d.val].results.val[i.val].body (some d)
        (some P.defs.val[d.val].results.val[i.val].ty)) := by
  unfold check.check_result
  generalize hrd : P.defs.val[d.val].results.val[i.val] = rd
  have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].results i = ok rd := by
    rw [vec_index_usize _ _ hi, hrd]
  by_cases hn : P.names.val.length ≤ rd.name.val
  · exact ⟨_, by simp [vec_index _ _ hd, hidx, hn]; rfl, fun h => by simp at h⟩
  · obtain ⟨b, hb⟩ := family_known_ok P rd.ty
    cases b with
    | false => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb]; rfl, fun h => by simp at h⟩
    | true =>
    obtain ⟨m, hm, hmi⟩ := member_term_spec rd.body (some d) (some rd.ty) scopes syns hlen
    cases m with
    | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hm]; rfl, fun h => by simp at h⟩
    | none => exact ⟨_, by simp [vec_index _ _ hd, hidx, hn, hb, hm]; rfl, fun _ => ⟨by omega, hmi rfl⟩⟩

theorem check_provider_ok (P : program.Program S) (d k : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) (hk : k.val < P.defs.val[d.val].providers.val.length) :
    ∃ r, check.check_provider P d k scopes syns = ok r ∧ (r = .Ok () →
      ∃ ig, P.implicits.val[(P.defs.val[d.val].providers.val[k.val]).1.val]? = some ig ∧
        MemberOK scopes.val syns.val (P.defs.val[d.val].providers.val[k.val]).2 (some d) (some ig.ty)) := by
  unfold check.check_provider
  generalize hpv : P.defs.val[d.val].providers.val[k.val] = pv
  rcases pv with ⟨g, a⟩
  have hidx : alloc.vec.Vec.index_usize P.defs.val[d.val].providers k = ok (g, a) := by
    rw [vec_index_usize _ _ hk, hpv]
  by_cases hg : P.implicits.val.length ≤ g.val
  · exact ⟨_, by simp [vec_index _ _ hd, hidx, hg]; rfl, fun h => by simp at h⟩
  · have hg' : g.val < P.implicits.val.length := by omega
    obtain ⟨m, hm, hmi⟩ := member_term_spec a (some d) (some P.implicits.val[g.val].ty) scopes syns hlen
    cases m with
    | some x => exact ⟨_, by simp [vec_index _ _ hd, hidx, hg, vec_index_usize _ _ hg', hm]; rfl,
        fun h => by simp at h⟩
    | none => exact ⟨_, by simp [vec_index _ _ hd, hidx, hg, vec_index_usize _ _ hg', hm]; rfl,
        fun _ => ⟨_, by simp [hg'], hmi rfl⟩⟩

theorem check_implicit_ok (P : program.Program S) (g : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hg : g.val < P.implicits.val.length) :
    ∃ r, check.check_implicit P g scopes syns = ok r ∧ (r = .Ok () →
      (match P.implicits.val[g.val].root with
      | .Global a => MemberOK scopes.val syns.val a none (some P.implicits.val[g.val].ty)
      | _ => absTy P.implicits.val[g.val].ty = .scalar .Date) ∧
      ∀ f s, P.implicits.val[g.val].ty.base = .Measure f s → f.val < P.families.val.length) := by
  unfold check.check_implicit check.implicit_reason
  generalize hig : P.implicits.val[g.val] = ig
  have hidx : alloc.vec.Vec.index_usize P.implicits g = ok ig := by
    rw [vec_index_usize _ _ hg, hig]
  rcases ig with ⟨root, ty⟩
  obtain ⟨k, hk, hki⟩ := family_known_ok P ty
  cases k with
  | false => exact ⟨_, by simp [hidx, hk]; rfl, fun h => by simp at h⟩
  | true =>
  have hf := hki rfl
  cases root with
  | Global a =>
    obtain ⟨m, hm, hmi⟩ := member_term_spec a none (some ty) scopes syns hlen
    cases m with
    | some x => exact ⟨_, by simp [hidx, hk, hm]; rfl, fun h => by simp at h⟩
    | none => exact ⟨_, by simp [hidx, hk, hm]; rfl, fun _ => ⟨hmi rfl, hf⟩⟩
  | Now =>
    obtain ⟨b, hb, hbi⟩ := ty_eq_spec ty ⟨0#usize, .Scalar .Date⟩
    cases b with
    | false => exact ⟨_, by simp [hidx, hk, check.scalar_ty, hb]; rfl, fun h => by simp at h⟩
    | true => exact ⟨_, by simp [hidx, hk, check.scalar_ty, hb]; rfl, fun _ => ⟨by
        simpa [absTy, wrap, absBase] using hbi rfl, hf⟩⟩
  | Effective =>
    obtain ⟨b, hb, hbi⟩ := ty_eq_spec ty ⟨0#usize, .Scalar .Date⟩
    cases b with
    | false => exact ⟨_, by simp [hidx, hk, check.scalar_ty, hb]; rfl, fun h => by simp at h⟩
    | true => exact ⟨_, by simp [hidx, hk, check.scalar_ty, hb]; rfl, fun _ => ⟨by
        simpa [absTy, wrap, absBase] using hbi rfl, hf⟩⟩

theorem check_params_spec (P : program.Program S) (d : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) :
    ∃ r, check.check_params P d scopes syns = ok r ∧ (r = .Ok () →
      ∀ k (hk : k < P.defs.val[d.val].params.val.length), ParamMembersOK P scopes.val syns.val d P.defs.val[d.val].params.val[k]) := by
  unfold check.check_params check.check_params_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.check_params_loop.body P d scopes syns p.1 p.2)
    P.defs.val[d.val].params.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val[d.val].params.val.length), ParamMembersOK P scopes.val syns.val d P.defs.val[d.val].params.val[k])
    (by
      intro i u hi h1
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].params := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].params.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_param_ok P d i scopes syns hlen hd hi
      refine ⟨r, j, by simp [check.check_params_loop.body, vec_index_usize _ _ hd, hi, hr, hj], hjv,
        fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].params := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].params.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_params_loop.body, vec_index_usize _ _ hd, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val[d.val].params.val.length) := by omega
      simp [check.check_params_loop.body, vec_index_usize _ _ hd, this])
    () (fun k hk => by omega)
  exact ⟨r, hl, fun h k hk => hr () h k hk hk⟩

theorem check_results_spec (P : program.Program S) (d : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) :
    ∃ r, check.check_results P d scopes syns = ok r ∧ (r = .Ok () →
      ∀ k (hk : k < P.defs.val[d.val].results.val.length), P.defs.val[d.val].results.val[k].name.val < P.names.val.length ∧
        MemberOK scopes.val syns.val P.defs.val[d.val].results.val[k].body (some d) (some P.defs.val[d.val].results.val[k].ty)) := by
  unfold check.check_results check.check_results_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.check_results_loop.body P d scopes syns p.1 p.2)
    P.defs.val[d.val].results.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val[d.val].results.val.length), P.defs.val[d.val].results.val[k].name.val < P.names.val.length ∧
        MemberOK scopes.val syns.val P.defs.val[d.val].results.val[k].body (some d) (some P.defs.val[d.val].results.val[k].ty))
    (by
      intro i u hi h1
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].results := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].results.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_result_ok P d i scopes syns hlen hd hi
      refine ⟨r, j, by simp [check.check_results_loop.body, vec_index_usize _ _ hd, hi, hr, hj], hjv,
        fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].results := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].results.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_results_loop.body, vec_index_usize _ _ hd, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val[d.val].results.val.length) := by omega
      simp [check.check_results_loop.body, vec_index_usize _ _ hd, this])
    () (fun k hk => by omega)
  exact ⟨r, hl, fun h k hk => hr () h k hk hk⟩

theorem check_providers_spec (P : program.Program S) (d : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) :
    ∃ r, check.check_providers P d scopes syns = ok r ∧ (r = .Ok () →
      ∀ k (hk : k < P.defs.val[d.val].providers.val.length), ∃ ig, P.implicits.val[(P.defs.val[d.val].providers.val[k]).1.val]? = some ig ∧
        MemberOK scopes.val syns.val (P.defs.val[d.val].providers.val[k]).2 (some d) (some ig.ty)) := by
  unfold check.check_providers check.check_providers_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.check_providers_loop.body P d scopes syns p.1 p.2)
    P.defs.val[d.val].providers.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val[d.val].providers.val.length), ∃ ig, P.implicits.val[(P.defs.val[d.val].providers.val[k]).1.val]? = some ig ∧
        MemberOK scopes.val syns.val (P.defs.val[d.val].providers.val[k]).2 (some d) (some ig.ty))
    (by
      intro i u hi h1
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].providers := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].providers.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_provider_ok P d i scopes syns hlen hd hi
      refine ⟨r, j, by simp [check.check_providers_loop.body, vec_index_usize _ _ hd, hi, hr, hj], hjv,
        fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].providers := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].providers.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_providers_loop.body, vec_index_usize _ _ hd, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val[d.val].providers.val.length) := by omega
      simp [check.check_providers_loop.body, vec_index_usize _ _ hd, this])
    () (fun k hk => by omega)
  exact ⟨r, hl, fun h k hk => hr () h k hk hk⟩

theorem check_def_spec (P : program.Program S) (d : Usize) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hd : d.val < P.defs.val.length) :
    ∃ r, check.check_def P d scopes syns = ok r ∧ (r = .Ok () →
      (∀ pd ∈ P.defs.val[d.val].params.val, ParamMembersOK P scopes.val syns.val d pd) ∧
      (∀ rd ∈ P.defs.val[d.val].results.val, rd.name.val < P.names.val.length ∧
        MemberOK scopes.val syns.val rd.body (some d) (some rd.ty)) ∧
      (∀ pv ∈ P.defs.val[d.val].providers.val, ∃ ig, P.implicits.val[pv.1.val]? = some ig ∧
        MemberOK scopes.val syns.val pv.2 (some d) (some ig.ty))) := by
  unfold check.check_def
  obtain ⟨r1, hr1, hi1⟩ := check_params_spec P d scopes syns hlen hd
  cases r1 with
  | Err e => exact ⟨_, by simp [hr1]; rfl, fun h => by cases h⟩
  | Ok u1 =>
    obtain ⟨r2, hr2, hi2⟩ := check_results_spec P d scopes syns hlen hd
    cases r2 with
    | Err e => exact ⟨_, by simp [hr1, hr2]; rfl, fun h => by cases h⟩
    | Ok u2 =>
      obtain ⟨r3, hr3, hi3⟩ := check_providers_spec P d scopes syns hlen hd
      refine ⟨r3, by simp [hr1, hr2, hr3], fun h => ⟨?_, ?_, ?_⟩⟩
      · intro pd hpd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpd
        exact hi1 rfl k hk
      · intro rd hrd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrd
        exact hi2 rfl k hk
      · intro pv hpv
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpv
        exact hi3 h k hk

theorem check_implicits_spec (P : program.Program S) (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.check_implicits P scopes syns = ok r ∧ (r = .Ok () →
      ∀ ig ∈ P.implicits.val, (match ig.root with
        | .Global a => MemberOK scopes.val syns.val a none (some ig.ty)
        | _ => absTy ig.ty = .scalar .Date) ∧
        ∀ f s, ig.ty.base = .Measure f s → f.val < P.families.val.length) := by
  unfold check.check_implicits check.check_implicits_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.check_implicits_loop.body P scopes syns p.1 p.2)
    P.implicits.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.implicits.val.length),
      (match P.implicits.val[k].root with
      | .Global a => MemberOK scopes.val syns.val a none (some P.implicits.val[k].ty)
      | _ => absTy P.implicits.val[k].ty = .scalar .Date) ∧
      ∀ f s, P.implicits.val[k].ty.base = .Measure f s → f.val < P.families.val.length)
    (by
      intro i u hi h1
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_implicit_ok P i scopes syns hlen hi
      refine ⟨r, j, by simp [check.check_implicits_loop.body, hi, hr, hj], hjv, fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.implicits.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_implicits_loop.body, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.implicits.val.length) := by omega
      simp [check.check_implicits_loop.body, this])
    () (fun k hk => by omega)
  refine ⟨r, hl, fun h ig hig => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hig
  exact hr () h k hk hk

theorem scale_reason_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (sc : program.Scale S) (owner : Usize)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.scale_reason inst sc owner scopes syns = ok r ∧ (r = none → ScaleOK inst scopes.val syns.val owner sc) := by
  unfold check.scale_reason
  cases sc with
  | Lit x =>
    obtain ⟨k, hk⟩ := hl.kind x
    obtain ⟨b, hb, hbi⟩ := same_eq k .Number
    cases b with
    | false => exact ⟨_, by simp [hk, hb]; rfl, fun h => by cases h⟩
    | true => exact ⟨none, by simp [hk, hb], fun _ => by show inst.kind x = _; rw [hk, hbi.1 rfl]⟩
  | Term a =>
    obtain ⟨m, hm, hmi⟩ := member_term_spec a (some owner) (some numberTy) scopes syns hlen
    exact ⟨m, by simp [hm], hmi⟩

theorem check_scale_ok (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (f u : Usize)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hf : f.val < P.families.val.length) (hu : u.val < P.families.val[f.val].units.val.length) :
    ∃ r, check.check_scale inst (.Ok ()) P f u scopes syns = ok r ∧
      (r = .Ok () → ScaleOK inst scopes.val syns.val P.families.val[f.val].owner P.families.val[f.val].units.val[u.val]) := by
  unfold check.check_scale
  obtain ⟨m, hm, hmi⟩ := scale_reason_spec inst hl P.families.val[f.val].units.val[u.val] P.families.val[f.val].owner
    scopes syns hlen
  cases m with
  | some x => exact ⟨_, by simp [vec_index _ _ hf, vec_index_usize _ _ hu, hm]; rfl, fun h => by cases h⟩
  | none => exact ⟨_, by simp [vec_index _ _ hf, vec_index_usize _ _ hu, hm]; rfl, fun _ => hmi rfl⟩

@[simp] theorem check_scale_err (inst : program.Scalar S) (e : check.Rejection) (P : program.Program S) (f u : Usize)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) :
    check.check_scale inst (.Err e) P f u scopes syns = ok (.Err e) := by
  simp [check.check_scale]

theorem check_family_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (f : Usize)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length)
    (hf : f.val < P.families.val.length) :
    ∃ r, check.check_family inst P f scopes syns = ok r ∧ (r = .Ok () →
      P.families.val[f.val].owner.val < P.defs.val.length ∧ ∀ u (hu : u < P.families.val[f.val].units.val.length),
        ScaleOK inst scopes.val syns.val P.families.val[f.val].owner P.families.val[f.val].units.val[u]) := by
  unfold check.check_family check.check_family_loop
  by_cases ho : P.defs.val.length ≤ P.families.val[f.val].owner.val
  · exact ⟨_, by simp [vec_index _ _ hf, ho]; rfl, fun h => by cases h⟩
  · have hP : (⟨P.terms, P.defs, P.implicits, P.binders, P.names, P.families⟩ : program.Program S) = P := rfl
    obtain ⟨r, hl', hr⟩ := index_result (fun p => check.check_family_loop.body inst P.terms P.defs P.implicits
        P.binders P.names P.families f scopes syns p.1 p.2)
      P.families.val[f.val].units.val.length id
      (fun i _ => ∀ k (hk' : k < i) (hk : k < P.families.val[f.val].units.val.length),
        ScaleOK inst scopes.val syns.val P.families.val[f.val].owner P.families.val[f.val].units.val[k])
      (by
        intro i u hi h1
        obtain ⟨j, hj, hjv⟩ := succ_ok i P.families.val[f.val].units.val.length hi (by scalar_tac)
        obtain ⟨r, hr, hri⟩ := check_scale_ok inst hl P f i scopes syns hlen hf hi
        refine ⟨r, j, by simp [check.check_family_loop.body, vec_index _ _ hf, hi, hP, hr, hj], hjv,
          fun u' h k hk' hk => ?_⟩
        by_cases hki : k < i.val
        · exact h1 k hki hk
        · have hke : k = i.val := by omega
          subst hke
          exact hri (by rw [h]))
      (by
        intro i e hi
        obtain ⟨j, hj, hjv⟩ := succ_ok i P.families.val[f.val].units.val.length hi (by scalar_tac)
        exact ⟨e, j, by simp [check.check_family_loop.body, vec_index _ _ hf, hi, hP, hj], hjv⟩)
      (by
        intro i st hi
        have : ¬ (i.val < P.families.val[f.val].units.val.length) := by omega
        simp [check.check_family_loop.body, vec_index _ _ hf, this])
      () (fun k hk => by omega)
    exact ⟨r, by simp [vec_index _ _ hf, ho]; exact hl', fun h => ⟨by omega, fun u hu => hr () h u hu hu⟩⟩

theorem check_families_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (scopes : Slice check.Scope) (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.check_families inst P scopes syns = ok r ∧ (r = .Ok () → FamiliesOK inst P scopes.val syns.val) := by
  unfold check.check_families check.check_families_loop
  obtain ⟨r, hl', hr⟩ := index_result (fun p => check.check_families_loop.body inst P scopes syns p.1 p.2)
    P.families.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.families.val.length),
      P.families.val[k].owner.val < P.defs.val.length ∧ ∀ u (hu : u < P.families.val[k].units.val.length),
        ScaleOK inst scopes.val syns.val P.families.val[k].owner P.families.val[k].units.val[u])
    (by
      intro i u hi h1
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.families.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_family_spec inst hl P i scopes syns hlen hi
      refine ⟨r, j, by simp [check.check_families_loop.body, hi, hr, hj], hjv, fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.families.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_families_loop.body, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.families.val.length) := by omega
      simp [check.check_families_loop.body, this])
    () (fun k hk => by omega)
  refine ⟨r, hl', fun h f fam hfam => ?_⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hfam
  obtain ⟨h1, h2⟩ := hr () h f hk hk
  refine ⟨h1, fun u sc hsc => ?_⟩
  obtain ⟨hu, rfl⟩ := List.getElem?_eq_some_iff.1 hsc
  exact h2 u hu

theorem check_members_spec (inst : program.Scalar S) (hlw : LawfulScalar inst) (P : program.Program S)
    (scopes : Slice check.Scope)
    (syns : Slice check.Syn) (hlen : syns.val.length = scopes.val.length) :
    ∃ r, check.check_members inst P scopes syns = ok r ∧
      (r = .Ok () → MembersOK P scopes.val syns.val ∧ FamiliesOK inst P scopes.val syns.val) := by
  unfold check.check_members check.check_members_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.check_members_loop.body P scopes syns p.1 p.2)
    P.defs.val.length (fun st => (P.terms, P.defs, P.implicits, P.binders, P.names, P.families, st))
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val.length),
      (∀ pd ∈ P.defs.val[k].params.val, ParamMembersOK P scopes.val syns.val ⟨k, by scalar_tac⟩ pd) ∧
      (∀ rd ∈ P.defs.val[k].results.val, rd.name.val < P.names.val.length ∧
        MemberOK scopes.val syns.val rd.body (some ⟨k, by scalar_tac⟩) (some rd.ty)) ∧
      (∀ pv ∈ P.defs.val[k].providers.val, ∃ ig, P.implicits.val[pv.1.val]? = some ig ∧
        MemberOK scopes.val syns.val pv.2 (some ⟨k, by scalar_tac⟩) (some ig.ty)))
    (by
      intro i u hi h1
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := check_def_spec P i scopes syns hlen hi
      refine ⟨r, j, by simp [check.check_members_loop.body, hi, hr, hj], hjv, fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.check_members_loop.body, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val.length) := by omega
      simp [check.check_members_loop.body, this])
    () (fun k hk => by omega)
  cases r with
  | Err e => exact ⟨_, by simp [hl]; rfl, fun h => by cases h⟩
  | Ok u =>
    obtain ⟨r2, hr2, hi2⟩ := check_implicits_spec P scopes syns hlen
    cases r2 with
    | Err e => exact ⟨_, by simp [hl, hr2]; rfl, fun h => by cases h⟩
    | Ok u2 =>
    obtain ⟨r3, hr3, hi3⟩ := check_families_spec inst hlw P scopes syns hlen
    refine ⟨r3, by simp [hl, hr2, hr3], fun h => ⟨?_, hi3 h⟩⟩
    have hall := hr u rfl
    have get : ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∃ hk : d.val < P.defs.val.length,
        P.defs.val[d.val] = dd := fun d dd h => by
      obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨hk, he⟩
    refine ⟨fun d dd hdd pd hpd => ?_, fun d dd hdd rd hrd => ?_, fun d dd hdd pv hpv => ?_,
      fun ig hig => (hi2 (by cases u2; rfl) ig hig).1, fun ig hig => (hi2 (by cases u2; rfl) ig hig).2⟩
    · obtain ⟨hk, rfl⟩ := get d dd hdd
      exact (hall d.val hk hk).1 pd hpd
    · obtain ⟨hk, rfl⟩ := get d dd hdd
      exact (hall d.val hk hk).2.1 rd hrd
    · obtain ⟨hk, rfl⟩ := get d dd hdd
      exact (hall d.val hk hk).2.2 pv hpv

end LemmaVerified
