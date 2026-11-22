import LemmaVerified.CheckerBase

/-!
# Proof 2: children and scopes

`kidsOf` lists the children of a term with the binder each is under; `check.children`
returns them. `check.scope_term` accepts a term only if its children come before it, and
its scope then covers its children's: the definition they read and the binders they read
freely, except the binder of a list operator in its body.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S X : Type}

abbrev Kid := Usize × Option Usize

/-- An optional child: an owner term or the zero of a fold. -/
def optKid : Option Usize → List Kid
  | some c => [(c, none)]
  | none => []

/-- The children of a term, each with the binder its list operator binds in it. -/
def kidsOf : program.Term S → List Kid
  | .Project r _ => [(r, none)]
  | .Apply _ _ args provides _ => args.val.map (fun p => (p.2, none)) ++ provides.val.map (fun p => (p.2, none))
  | .Select key cands => (key, none) :: cands.val.map (fun c => (c.2, none))
  | .Op _ ts => ts.val.map (fun c => (c, none))
  | .And ts => ts.val.map (fun c => (c, none))
  | .Or ts => ts.val.map (fun c => (c, none))
  | .ListLit ts => ts.val.map (fun c => (c, none))
  | .Choose d bs => (d, none) :: bs.val.flatMap (fun b => [(b.1, none), (b.2, none)])
  | .IsVeto c => [(c, none)]
  | .First c => [(c, none)]
  | .Last c => [(c, none)]
  | .Map l b body => [(l, none), (body, some b)]
  | .Fold _ l b body _ => [(l, none), (body, some b)]
  | .Filter l b body => [(l, none), (body, some b)]
  | .Sort l b body _ => [(l, none), (body, some b)]
  | .Find l b body => [(l, none), (body, some b)]
  | .Top l c => [(l, none), (c, none)]
  | .Append l r => [(l, none), (r, none)]
  | .MeasLit _ _ _ _ w => optKid w
  | .Conv e _ _ _ => [(e, none)]
  | .Mop _ ts _ w => ts.val.map (fun c => (c, none)) ++ optKid w
  | .Mfold _ l b body _ z => [(l, none), (body, some b)] ++ optKid z
  | _ => []

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem kid_step_ok (v : alloc.vec.Vec Kid) (c t : Usize) :
    ∃ r, check.kid_step (.Ok v) c t = ok r ∧ ∀ v', r = .Ok v' → v'.val = v.val ++ [(c, none)] := by
  obtain ⟨r, hr, hv⟩ := push_checked_spec v (c, none) t
  exact ⟨r, by simp [check.kid_step, hr], hv⟩

@[simp] theorem kid_step_err (e : check.Rejection) (c t : Usize) :
    check.kid_step (.Err e) c t = ok (.Err e) := by
  simp [check.kid_step]

theorem kids_loop
    (body : core.slice.iter.Iter X × core.result.Result (alloc.vec.Vec Kid) check.Rejection →
      Result (ControlFlow (core.slice.iter.Iter X × core.result.Result (alloc.vec.Vec Kid) check.Rejection)
        (core.result.Result (alloc.vec.Vec Kid) check.Rejection)))
    (s : Slice X) (g : X → List Kid) (out : alloc.vec.Vec Kid)
    (hstep : ∀ i v, (h : i < s.val.length) →
      ∃ r, body (⟨s, i⟩, .Ok v) = ok (cont (⟨s, i + 1⟩, r)) ∧ ∀ v', r = .Ok v' → v'.val = v.val ++ g s.val[i])
    (herr : ∀ i e, i < s.val.length → ∃ e', body (⟨s, i⟩, .Err e) = ok (cont (⟨s, i + 1⟩, .Err e')))
    (hdone : ∀ i st, s.val.length ≤ i → body (⟨s, i⟩, st) = ok (done st)) :
    ∃ r, loop body (⟨s, 0⟩, .Ok out) = ok r ∧ ∀ v, r = .Ok v → v.val = out.val ++ s.val.flatMap g := by
  obtain ⟨r, hl, hr⟩ := slice_result body s id
    (fun i v => v.val = out.val ++ (s.val.take i).flatMap g)
    (by
      intro i v hi hv
      obtain ⟨r, hr, hr'⟩ := hstep i v hi
      refine ⟨r, hr, fun v' h => ?_⟩
      rw [hr' v' h, hv, List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc])
    herr hdone out (by simp)
  exact ⟨r, hl, fun v h => by rw [hr v h, List.take_of_length_le (Nat.le_refl _)]⟩

theorem kids_ids_spec (out : alloc.vec.Vec Kid) (ids : Slice Usize) (t : Usize) :
    ∃ r, check.kids_ids out ids t = ok r ∧
      ∀ v, r = .Ok v → v.val = out.val ++ ids.val.map (fun c => (c, none)) := by
  unfold check.kids_ids check.kids_ids_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := kids_loop (fun p => check.kids_ids_loop.body t p.1 p.2) ids
    (fun c => [(c, none)]) out
    (by
      intro i v hi
      obtain ⟨r, hr, hv⟩ := kid_step_ok v ids.val[i] t
      exact ⟨r, by simp [check.kids_ids_loop.body, next_lt ids i hi, hr], hv⟩)
    (by intro i e hi; exact ⟨e, by simp [check.kids_ids_loop.body, next_lt ids i hi]⟩)
    (by intro i st hi; simp [check.kids_ids_loop.body, next_ge ids i hi])
  exact ⟨r, hl, fun v h => by rw [hr v h]; simp [flatMap_single]⟩

theorem kids_pairs_spec (out : alloc.vec.Vec Kid) (ps : Slice (Usize × Usize)) (t : Usize) :
    ∃ r, check.kids_pairs out ps t = ok r ∧
      ∀ v, r = .Ok v → v.val = out.val ++ ps.val.map (fun p => (p.2, none)) := by
  unfold check.kids_pairs check.kids_pairs_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := kids_loop (fun p => check.kids_pairs_loop.body t p.1 p.2) ps
    (fun p => [(p.2, none)]) out
    (by
      intro i v hi
      obtain ⟨r, hr, hv⟩ := kid_step_ok v ps.val[i].2 t
      refine ⟨r, ?_, hv⟩
      simp only [check.kids_pairs_loop.body, next_lt ps i hi, bind_ok]
      rcases hp : ps.val[i] with ⟨a, b⟩
      simp only [hp] at hr
      simp [hr])
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.kids_pairs_loop.body, next_lt ps i hi, bind_ok]
      rcases hp : ps.val[i] with ⟨a, b⟩
      simp)
    (by intro i st hi; simp [check.kids_pairs_loop.body, next_ge ps i hi])
  exact ⟨r, hl, fun v h => by rw [hr v h]; simp [flatMap_single]⟩

theorem kids_candidates_spec (out : alloc.vec.Vec Kid) (cs : Slice (Option S × Usize)) (t : Usize) :
    ∃ r, check.kids_candidates out cs t = ok r ∧
      ∀ v, r = .Ok v → v.val = out.val ++ cs.val.map (fun c => (c.2, none)) := by
  unfold check.kids_candidates check.kids_candidates_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := kids_loop (fun p => check.kids_candidates_loop.body t p.1 p.2) cs
    (fun c => [(c.2, none)]) out
    (by
      intro i v hi
      obtain ⟨r, hr, hv⟩ := kid_step_ok v cs.val[i].2 t
      refine ⟨r, ?_, hv⟩
      simp only [check.kids_candidates_loop.body, next_lt cs i hi, bind_ok]
      rcases hp : cs.val[i] with ⟨a, b⟩
      simp only [hp] at hr
      simp [hr])
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.kids_candidates_loop.body, next_lt cs i hi, bind_ok]
      rcases hp : cs.val[i] with ⟨a, b⟩
      simp)
    (by intro i st hi; simp [check.kids_candidates_loop.body, next_ge cs i hi])
  exact ⟨r, hl, fun v h => by rw [hr v h]; simp [flatMap_single]⟩

theorem kids_branches_spec (out : alloc.vec.Vec Kid) (bs : Slice (Usize × Usize)) (t : Usize) :
    ∃ r, check.kids_branches out bs t = ok r ∧
      ∀ v, r = .Ok v → v.val = out.val ++ bs.val.flatMap (fun b => [(b.1, none), (b.2, none)]) := by
  unfold check.kids_branches check.kids_branches_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := kids_loop (fun p => check.kids_branches_loop.body t p.1 p.2) bs
    (fun b => [(b.1, none), (b.2, none)]) out
    (by
      intro i v hi
      simp only [check.kids_branches_loop.body, next_lt bs i hi, bind_ok]
      rcases hp : bs.val[i] with ⟨a, b⟩
      obtain ⟨r1, hr1, hv1⟩ := kid_step_ok v a t
      cases r1 with
      | Ok v1 =>
        obtain ⟨r2, hr2, hv2⟩ := kid_step_ok v1 b t
        refine ⟨r2, by simp [hr1, hr2], fun v' h => ?_⟩
        rw [hv2 v' h, hv1 v1 rfl]
        simp
      | Err e => exact ⟨.Err e, by simp [hr1], fun v' h => by cases h⟩)
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.kids_branches_loop.body, next_lt bs i hi, bind_ok]
      rcases hp : bs.val[i] with ⟨a, b⟩
      simp)
    (by intro i st hi; simp [check.kids_branches_loop.body, next_ge bs i hi])
  exact ⟨r, hl, hr⟩

theorem kids_one_spec (c t : Usize) :
    ∃ r, check.kids_one c t = ok r ∧ ∀ v, r = .Ok v → v.val = [(c, none)] := by
  obtain ⟨r, hr, hv⟩ := push_checked_spec (alloc.vec.Vec.new Kid) (c, none) t
  exact ⟨r, by simp [check.kids_one, hr], fun v h => by rw [hv v h]; simp⟩

theorem kids_two_spec (a b t : Usize) (u : Option Usize) :
    ∃ r, (do
      let r ← check.push_checked (alloc.vec.Vec.new Kid) (a, none) t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => check.push_checked val (b, u) t
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec Kid) (core.convert.FromSame check.Rejection) residual) = ok r ∧
      ∀ v, r = .Ok v → v.val = [(a, none), (b, u)] := by
  obtain ⟨r1, hr1, hv1⟩ := push_checked_spec (alloc.vec.Vec.new Kid) (a, none) t
  cases r1 with
  | Ok v1 =>
    obtain ⟨r2, hr2, hv2⟩ := push_checked_spec v1 (b, u) t
    exact ⟨r2, by simp [hr1, hr2], fun v h => by rw [hv2 v h, hv1 v1 rfl]; simp⟩
  | Err e => exact ⟨.Err e, by simp [hr1], fun v h => by cases h⟩

theorem kids_opt_spec (out : alloc.vec.Vec Kid) (c : Option Usize) (t : Usize) :
    ∃ r, check.kids_opt out c t = ok r ∧ ∀ v, r = .Ok v → v.val = out.val ++ optKid c := by
  cases c with
  | none => exact ⟨_, rfl, fun v h => by cases h; simp [optKid]⟩
  | some c =>
    obtain ⟨r, hr, hv⟩ := push_checked_spec out (c, none) t
    exact ⟨r, by simp [check.kids_opt, hr], fun v h => by rw [hv v h]; rfl⟩

theorem children_spec (term : program.Term S) (t : Usize) :
    ∃ r, check.children term t = ok r ∧ ∀ v, r = .Ok v → v.val = kidsOf term := by
  cases term with
  | Project r f =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec r t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; rfl⟩
  | Apply d n args provides callees =>
    obtain ⟨x, hx, hv⟩ := kids_pairs_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref args) t
    cases x with
    | Ok v1 =>
      obtain ⟨y, hy, hw⟩ := kids_pairs_spec v1 (alloc.vec.Vec.deref provides) t
      refine ⟨y, by simp [check.children, hx, hy], fun v h => ?_⟩
      rw [hw v h, hv v1 rfl]
      simp [kidsOf]
    | Err e => exact ⟨.Err e, by simp [check.children, hx], fun v h => by cases h⟩
  | Select key cands =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec key t
    cases x with
    | Ok v1 =>
      obtain ⟨y, hy, hw⟩ := kids_candidates_spec v1 (alloc.vec.Vec.deref cands) t
      refine ⟨y, by simp [check.children, hx, hy], fun v h => ?_⟩
      rw [hw v h, hv v1 rfl]
      simp [kidsOf]
    | Err e => exact ⟨.Err e, by simp [check.children, hx], fun v h => by cases h⟩
  | Op o ts =>
    obtain ⟨x, hx, hv⟩ := kids_ids_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref ts) t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; simp [kidsOf]⟩
  | And ts =>
    obtain ⟨x, hx, hv⟩ := kids_ids_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref ts) t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; simp [kidsOf]⟩
  | Or ts =>
    obtain ⟨x, hx, hv⟩ := kids_ids_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref ts) t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; simp [kidsOf]⟩
  | ListLit ts =>
    obtain ⟨x, hx, hv⟩ := kids_ids_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref ts) t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; simp [kidsOf]⟩
  | Choose d bs =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec d t
    cases x with
    | Ok v1 =>
      obtain ⟨y, hy, hw⟩ := kids_branches_spec v1 (alloc.vec.Vec.deref bs) t
      refine ⟨y, by simp [check.children, hx, hy], fun v h => ?_⟩
      rw [hw v h, hv v1 rfl]
      simp [kidsOf]
    | Err e => exact ⟨.Err e, by simp [check.children, hx], fun v h => by cases h⟩
  | IsVeto c =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec c t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; rfl⟩
  | First c =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec c t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; rfl⟩
  | Last c =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec c t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; rfl⟩
  | Map l b body =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l body t (some b)
    exact ⟨x, by simp only [check.children, check.kids_list_op]; exact hx, hv⟩
  | Fold k l b body z =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l body t (some b)
    exact ⟨x, by simp only [check.children, check.kids_list_op]; exact hx, hv⟩
  | Filter l b body =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l body t (some b)
    exact ⟨x, by simp only [check.children, check.kids_list_op]; exact hx, hv⟩
  | «Sort» l b body desc =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l body t (some b)
    exact ⟨x, by simp only [check.children, check.kids_list_op]; exact hx, hv⟩
  | Find l b body =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l body t (some b)
    exact ⟨x, by simp only [check.children, check.kids_list_op]; exact hx, hv⟩
  | Top l c =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l c t none
    exact ⟨x, by simp only [check.children, check.kids_two]; exact hx, hv⟩
  | Append l r =>
    obtain ⟨x, hx, hv⟩ := kids_two_spec l r t none
    exact ⟨x, by simp only [check.children, check.kids_two]; exact hx, hv⟩
  | MeasLit n f u o w =>
    obtain ⟨x, hx, hv⟩ := kids_opt_spec (alloc.vec.Vec.new Kid) w t
    exact ⟨x, by simp only [check.children]; exact hx, fun v h => by rw [hv v h]; simp [kidsOf]⟩
  | Conv e f u b =>
    obtain ⟨x, hx, hv⟩ := kids_one_spec e t
    exact ⟨x, by simp [check.children, hx], fun v h => by rw [hv v h]; rfl⟩
  | Mop o ts r w =>
    obtain ⟨x, hx, hv⟩ := kids_ids_spec (alloc.vec.Vec.new Kid) (alloc.vec.Vec.deref ts) t
    cases x with
    | Ok v1 =>
      obtain ⟨y, hy, hw⟩ := kids_opt_spec v1 w t
      refine ⟨y, by simp [check.children, hx, hy], fun v h => ?_⟩
      rw [hw v h, hv v1 rfl]
      simp [kidsOf]
    | Err e => exact ⟨.Err e, by simp [check.children, hx], fun v h => by cases h⟩
  | Mfold k l b body r z =>
    have hx0 : ∃ x, check.kids_list_op l b body t = ok x ∧ ∀ v, x = .Ok v → v.val = [(l, none), (body, some b)] := by
      simp only [check.kids_list_op]; exact kids_two_spec l body t (some b)
    obtain ⟨x, hx, hv⟩ := hx0
    cases x with
    | Ok v1 =>
      obtain ⟨y, hy, hw⟩ := kids_opt_spec v1 z t
      refine ⟨y, by simp [check.children, hx, hy], fun v h => ?_⟩
      rw [hw v h, hv v1 rfl]
      simp [kidsOf]
    | Err e => exact ⟨.Err e, by simp [check.children, hx], fun v h => by cases h⟩
  | Lit l => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Veto m => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Param d i => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Result d i => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Bound b => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Implicit g => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | Rows d i => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩
  | EmptyList => exact ⟨_, by simp [check.children]; rfl, fun v h => by cases h; rfl⟩

instance : Inhabited check.Scope := ⟨⟨none, alloc.vec.Vec.new _⟩⟩

/-- The owner definition of family `f`. -/
def famOwner (P : program.Program S) (f : Usize) : Option Usize := (P.families.val[f.val]?).map (·.owner)

/-- The definition a value sized by the frame's instance reads: its family's owner. -/
def frameOwnerL (P : program.Program S) (f : Usize) : program.OwnKind → Option Usize
  | .Frame => famOwner P f
  | _ => none

def freshOwnerL (P : program.Program S) : program.MRes → Option Usize
  | .Fresh g _ o => frameOwnerL P g o
  | _ => none

/-- The definition a term reads directly: whose parameters or results it reads, or whose
own instance sizes it. -/
def baseOwner (P : program.Program S) : program.Term S → Option Usize
  | .Param d _ => some d
  | .Result d _ => some d
  | .Rows d _ => some d
  | .MeasLit _ f _ o _ => frameOwnerL P f o
  | .Mop _ _ r _ => freshOwnerL P r
  | _ => none

/-- What `scope_term` establishes for term `t` with scope `sc`: its children come before
it, and its scope covers theirs. -/
structure ScopeOK (P : program.Program S) (scopes : List check.Scope) (term : program.Term S) (t : Nat)
    (sc : check.Scope) : Prop where
  lt : ∀ k ∈ kidsOf term, k.1.val < t
  owner : ∀ k ∈ kidsOf term, ∀ d, (scopes[k.1.val]!).owner = some d → sc.owner = some d
  free : ∀ k ∈ kidsOf term, ∀ x ∈ (scopes[k.1.val]!).free.val, k.2 ≠ some x → x ∈ sc.free.val
  base_owner : ∀ d, baseOwner P term = some d → sc.owner = some d
  base_free : ∀ b, term = .Bound b → b ∈ sc.free.val

theorem join_owner_spec (a b : Option Usize) :
    ∃ r, check.join_owner a b = ok r ∧ ∀ o, r = some o →
      (∀ d, a = some d → o = some d) ∧ (∀ d, b = some d → o = some d) := by
  unfold check.join_owner
  cases a with
  | none =>
    refine ⟨some b, rfl, fun o h => ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fun d h => (by cases h), fun d h => h⟩
  | some d =>
    cases b with
    | none =>
      refine ⟨some (some d), rfl, fun o h => ?_⟩
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun d' h => h, fun d h => by cases h⟩
    | some e =>
      by_cases he : d = e
      · subst he
        refine ⟨some (some d), by simp, fun o h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨fun d' h => h, fun d' h => h⟩
      · exact ⟨none, by simp [he], fun o h => by cases h⟩

theorem add_free_spec (out : alloc.vec.Vec Usize) (more : Slice Usize) (under : Option Usize)
    (t : Usize) :
    ∃ r, check.add_free out more under t = ok r ∧ ∀ v, r = .Ok v →
      (∀ x ∈ out.val, x ∈ v.val) ∧ (∀ x ∈ more.val, under ≠ some x → x ∈ v.val) := by
  unfold check.add_free check.add_free_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.add_free_loop.body under t p.1 p.2) more id
    (fun i v => (∀ x ∈ out.val, x ∈ v.val) ∧ ∀ x ∈ more.val.take i, under ≠ some x → x ∈ v.val)
    (by
      intro i v hi ⟨h1, h2⟩
      have hund : ∃ b, check.is_under under more.val[i] = ok b ∧ (b = false → under ≠ some more.val[i]) := by
        cases under with
        | none => exact ⟨false, rfl, fun _ h => by cases h⟩
        | some b => exact ⟨decide (b = more.val[i]), rfl, fun h he => by cases he; simp at h⟩
      obtain ⟨b, hb, hb'⟩ := hund
      cases b with
      | true =>
        refine ⟨.Ok v, by simp [check.add_free_loop.body, next_lt more i hi, check.free_step, hb],
          fun v' h => ?_⟩
        cases h
        refine ⟨h1, fun x hx hu => ?_⟩
        rcases (mem_take_succ more.val i hi x).1 hx with h | rfl
        · exact h2 x h hu
        · cases under with
          | none => simp [check.is_under] at hb
          | some b' =>
            simp [check.is_under] at hb
            exact absurd (by rw [hb]) hu
      | false =>
        by_cases hc : more.val[i] ∈ v.val
        · refine ⟨.Ok v, by simp [check.add_free_loop.body, next_lt more i hi, check.free_step, hb,
            contains_eq, hc], fun v' h => ?_⟩
          cases h
          refine ⟨h1, fun x hx hu => ?_⟩
          rcases (mem_take_succ more.val i hi x).1 hx with h | rfl
          · exact h2 x h hu
          · exact hc
        · obtain ⟨r, hr, hv⟩ := push_checked_spec v more.val[i] t
          refine ⟨r, by simp [check.add_free_loop.body, next_lt more i hi, check.free_step, hb,
            contains_eq, hc, hr], fun v' h => ?_⟩
          rw [hv v' h]
          refine ⟨fun x hx => List.mem_append_left _ (h1 x hx), fun x hx hu => ?_⟩
          rcases (mem_take_succ more.val i hi x).1 hx with h | rfl
          · exact List.mem_append_left _ (h2 x h hu)
          · exact List.mem_append_right _ (List.mem_singleton_self _))
    (by
      intro i e hi
      exact ⟨e, by simp [check.add_free_loop.body, next_lt more i hi, check.free_step]⟩)
    (by intro i st hi; simp [check.add_free_loop.body, next_ge more i hi])
    out ⟨fun _ h => h, by simp⟩
  refine ⟨r, hl, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hr v hv
  exact ⟨h1, fun x hx hu => h2 x (by rwa [List.take_of_length_le (Nat.le_refl _)]) hu⟩

theorem family_owner_eq (P : program.Program S) (f : Usize) :
    check.family_owner P f = ok (famOwner P f) := by
  unfold check.family_owner famOwner
  by_cases h : f.val < P.families.val.length
  · have h' : f < alloc.vec.Vec.len P.families := h
    simp [h', vec_index _ _ h, h]
  · have h' : ¬ f < alloc.vec.Vec.len P.families := h
    simp [h', h]

theorem frame_owner_eq (P : program.Program S) (f : Usize) (o : program.OwnKind) :
    check.frame_owner P f o = ok (frameOwnerL P f o) := by
  cases o <;> simp [check.frame_owner, frameOwnerL, family_owner_eq]

theorem fresh_owner_eq (P : program.Program S) (r : program.MRes) :
    check.fresh_owner P r = ok (freshOwnerL P r) := by
  cases r <;> simp [check.fresh_owner, freshOwnerL, frame_owner_eq]

theorem base_scope_spec (P : program.Program S) (term : program.Term S) :
    ∃ sc, check.base_scope P term = ok sc ∧ sc.owner = baseOwner P term ∧
      ∀ b, term = .Bound b → b ∈ sc.free.val := by
  cases term
  case MeasLit n f u o w =>
    exact ⟨_, by simp [check.base_scope, frame_owner_eq]; rfl, rfl, fun b h => by cases h⟩
  case Mop o ts r w =>
    exact ⟨_, by simp [check.base_scope, fresh_owner_eq]; rfl, rfl, fun b h => by cases h⟩
  case Bound b =>
    have hv : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneUsize
        (Array.to_slice (Array.make 1#usize [b])) = ok v ∧ v.val = [b] := by
      refine ⟨_, by simp [alloc.slice.Slice.to_vec, Slice.clone, list_clone_eq clone_usize_lawful]; rfl, ?_⟩
      simp [alloc.vec.Vec.val]
    obtain ⟨v, hv, hvv⟩ := hv
    exact ⟨⟨none, v⟩, by simp [check.base_scope, lift, hv], rfl, fun b' h => by cases h; simp [hvv]⟩
  all_goals exact ⟨_, rfl, rfl, fun b h => by cases h⟩

theorem scope_kid_ok (sc : check.Scope) (kid : Kid) (t : Usize) (scopes : Slice check.Scope)
    (hs : scopes.val.length = t.val) :
    ∃ r, check.scope_kid (.Ok sc) kid t scopes = ok r ∧ ∀ sc', r = .Ok sc' →
      kid.1.val < t.val ∧
      (∀ d, sc.owner = some d → sc'.owner = some d) ∧
      (∀ d, (scopes.val[kid.1.val]!).owner = some d → sc'.owner = some d) ∧
      (∀ x ∈ sc.free.val, x ∈ sc'.free.val) ∧
      (∀ x ∈ (scopes.val[kid.1.val]!).free.val, kid.2 ≠ some x → x ∈ sc'.free.val) := by
  rcases kid with ⟨c, u⟩
  unfold check.scope_kid
  by_cases hc : t ≤ c
  · have hc' : t.val ≤ c.val := hc
    exact ⟨_, by simp [hc']; rfl, fun sc' h => by simp at h⟩
  · have hc' : ¬ t.val ≤ c.val := hc
    have hlt : c.val < scopes.val.length := by rw [hs]; scalar_tac
    have hget : scopes.val[c.val]! = scopes.val[c.val] := by simp [hlt]
    obtain ⟨o, ho, hio⟩ := join_owner_spec sc.owner scopes.val[c.val].owner
    cases o with
    | none => exact ⟨_, by simp [hc', slice_index scopes c hlt, ho]; rfl,
        fun sc' h => by simp at h⟩
    | some o =>
      obtain ⟨r, hr, hv⟩ := add_free_spec sc.free (alloc.vec.Vec.deref scopes.val[c.val].free) u t
      cases r with
      | Err e => exact ⟨_, by simp [hc', slice_index scopes c hlt, ho, hr]; rfl,
          fun sc' h => by cases h⟩
      | Ok v =>
        refine ⟨_, by simp [hc', slice_index scopes c hlt, ho, hr]; rfl, fun sc' h => ?_⟩
        cases h
        obtain ⟨h1, h2⟩ := hv v rfl
        obtain ⟨o1, o2⟩ := hio o rfl
        refine ⟨by scalar_tac, o1, fun d hd => o2 d (by rwa [hget] at hd), h1,
          fun x hx hu => h2 x (by rw [hget] at hx; simpa using hx) hu⟩

@[simp] theorem scope_kid_err (e : check.Rejection) (kid : Kid) (t : Usize) (scopes : Slice check.Scope) :
    check.scope_kid (.Err e) kid t scopes = ok (.Err e) := by
  simp [check.scope_kid]

theorem into_iter_vec (v : alloc.vec.Vec X) :
    alloc.vec.IntoIteratorVec.into_iter v = (ok v : Result (alloc.vec.into_iter.IntoIter X)) := rfl

theorem itList_vec (v : alloc.vec.Vec X) : itList v = v.val := rfl

theorem scope_term_spec (P : program.Program S) (term : program.Term S) (t : Usize) (scopes : Slice check.Scope)
    (hs : scopes.val.length = t.val) :
    ∃ r, check.scope_term P term t scopes = ok r ∧ ∀ sc, r = .Ok sc → ScopeOK P scopes.val term t.val sc := by
  unfold check.scope_term check.scope_term_loop
  obtain ⟨r, hr, hv⟩ := children_spec term t
  cases r with
  | Err e => exact ⟨_, by simp [hr]; rfl, fun sc h => by cases h⟩
  | Ok kids =>
    have hk := hv kids rfl
    obtain ⟨sc0, hb, hbo, hbf⟩ := base_scope_spec P term
    let Facts (pre : List Kid) (sc : check.Scope) : Prop :=
      (∀ k ∈ pre, k.1.val < t.val ∧
        (∀ d, (scopes.val[k.1.val]!).owner = some d → sc.owner = some d) ∧
        (∀ x ∈ (scopes.val[k.1.val]!).free.val, k.2 ≠ some x → x ∈ sc.free.val)) ∧
      (∀ d, baseOwner P term = some d → sc.owner = some d) ∧
      (∀ b, term = .Bound b → b ∈ sc.free.val)
    obtain ⟨st, hl, hinv⟩ := vec_inv (fun p => check.scope_term_loop.body t scopes p.1 p.2) id
      (fun l st => ∃ pre, pre ++ l = kids.val ∧ ∀ sc, st = .Ok sc → Facts pre sc)
      (by
        intro it x l st hit ⟨pre, hpre, hf⟩
        obtain ⟨it', hn, hit'⟩ := into_next_cons it x l hit
        cases st with
        | Err e =>
          refine ⟨it', .Err e, by simp [check.scope_term_loop.body, hn], hit', ⟨pre ++ [x], by simp [← hpre], fun sc h => by cases h⟩⟩
        | Ok sc =>
          obtain ⟨r, hr, hv⟩ := scope_kid_ok sc x t scopes hs
          refine ⟨it', r, by simp [check.scope_term_loop.body, hn, hr], hit', ⟨pre ++ [x], by simp [← hpre], fun sc' h => ?_⟩⟩
          obtain ⟨hlt, ho1, ho2, hf1, hf2⟩ := hv sc' h
          obtain ⟨hpk, hbo', hbf'⟩ := hf sc rfl
          refine ⟨fun k hk => ?_, fun d hd => ho1 d (hbo' d hd), fun b hb => hf1 b (hbf' b hb)⟩
          rcases List.mem_append.1 hk with hk | hk
          · obtain ⟨a1, a2, a3⟩ := hpk k hk
            exact ⟨a1, fun d hd => ho1 d (a2 d hd), fun x hx hu => hf1 x (a3 x hx hu)⟩
          · simp only [List.mem_singleton] at hk
            subst hk
            exact ⟨hlt, ho2, hf2⟩)
      (by
        intro it st hit
        simp [check.scope_term_loop.body, into_next_nil it hit])
      kids (.Ok sc0) ⟨[], by simp [itList_vec], fun sc h => by
        cases h
        exact ⟨fun k hk => (by cases hk), fun d hd => by rw [hbo]; exact hd, hbf⟩⟩
    refine ⟨st, by simp only [hr, hb, alloc.vec.IntoIteratorVec.into_iter, branch_ok, bind_ok]; exact (bind_ok _ _).trans hl, fun sc h => ?_⟩
    obtain ⟨pre, hpre, hf⟩ := hinv
    simp only [List.append_nil] at hpre
    obtain ⟨hpk, hbo', hbf'⟩ := hf sc h
    rw [hpre, hk] at hpk
    exact ⟨fun k hk => (hpk k hk).1, fun k hk => (hpk k hk).2.1, fun k hk => (hpk k hk).2.2, hbo', hbf'⟩

end LemmaVerified
