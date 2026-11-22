import LemmaVerified.CheckerFacts

/-!
# Proof 2: the origin pass

The checker's origin pass (`check.paths_of`, `check.origins_of`, `check.origin_defs`) gives
every term a path (`check.Path`: its base term and the fields projected from it) and an
origin (`check.Origin`), and checks the origins of arguments, defaults and kept operands
(`CORE.md` 6.3). The helpers are described by functions on the checker's types
(`rootL`, `sameB`, `joinL`, `fitsB`, `outsideL`, `leafL`, `declOrigL`, ...); `OLocal`
collects what the pass establishes of a term's origin, `OriginsOK` of every term.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

instance : Inhabited check.Path := ⟨⟨0#usize, .Other, alloc.vec.Vec.new _⟩⟩
instance : Inhabited check.Origin := ⟨.Any⟩

/-! ## Origins as functions -/

def rootL : program.Term S → check.Root
  | .Param d i => .ParamOf d i
  | .Result d i => .ResultOf d i
  | _ => .Other

theorem root_of_eq (tm : program.Term S) : check.root_of tm = ok (rootL tm) := by
  cases tm <;> rfl

@[simp] theorem clone_path (pa : check.Path) : check.Path.Insts.CoreCloneClone.clone pa = ok pa := by
  rcases pa with ⟨b, r, fs⟩
  simp [check.Path.Insts.CoreCloneClone.clone, check.Root.Insts.CoreCloneClone.clone, lift]

@[simp] theorem clone_sizer (s : check.Sizer) : check.Sizer.Insts.CoreCloneClone.clone s = ok s := by
  cases s <;> simp [check.Sizer.Insts.CoreCloneClone.clone]

@[simp] theorem clone_origin (o : check.Origin) : check.Origin.Insts.CoreCloneClone.clone o = ok o := by
  cases o <;> simp [check.Origin.Insts.CoreCloneClone.clone]

def samePathB (a b : check.Path) : Bool := a.base == b.base && decide (a.fields.val = b.fields.val)

def sameSizerB : check.Sizer → check.Sizer → Bool
  | .Frame, .Frame => true
  | .Path x, .Path y => samePathB x y
  | _, _ => false

/-- The same origin: the same term (`check.same_origin`). -/
def sameB : check.Origin → check.Origin → Bool
  | .Any, .Any => true
  | .Static, .Static => true
  | .Several, .Several => true
  | .Inst, .Inst => true
  | .One x, .One y => sameSizerB x y
  | _, _ => false

def isAnyB : check.Origin → Bool
  | .Any => true
  | _ => false

def isSeveralB : check.Origin → Bool
  | .Several => true
  | _ => false

def isInstB : check.Origin → Bool
  | .Inst => true
  | _ => false

theorem same_path_eq (a b : check.Path) : check.same_path a b = ok (samePathB a b) := by
  unfold check.same_path samePathB
  by_cases h : a.base = b.base
  · simp [h, same_ids_full]
  · simp [h]

theorem same_sizer_eq (a b : check.Sizer) : check.same_sizer a b = ok (sameSizerB a b) := by
  cases a <;> cases b <;> simp [check.same_sizer, sameSizerB, same_path_eq]

theorem same_origin_eq (a b : check.Origin) : check.same_origin a b = ok (sameB a b) := by
  cases a <;> cases b <;> simp [check.same_origin, sameB, same_sizer_eq]

theorem is_any_origin_eq (o : check.Origin) : check.is_any_origin o = ok (isAnyB o) := by
  cases o <;> rfl

theorem is_several_eq (o : check.Origin) : check.is_several o = ok (isSeveralB o) := by
  cases o <;> rfl

theorem is_inst_origin_eq (o : check.Origin) : check.is_inst_origin o = ok (isInstB o) := by
  cases o <;> rfl

/-- The join of two origins (`check.join_origin`). -/
def joinL (a b : check.Origin) : check.Origin :=
  if isAnyB a then b else if isAnyB b || sameB a b then a else .Several

theorem join_origin_eq (a b : check.Origin) : check.join_origin a b = ok (joinL a b) := by
  unfold check.join_origin joinL
  simp only [is_any_origin_eq, bind_ok, clone_origin, same_origin_eq]
  cases isAnyB a <;> cases isAnyB b <;> cases sameB a b <;> rfl

/-- `a` stands where `b` is required (`check.fits_origin`). -/
def fitsB (a b : check.Origin) : Bool := isAnyB a || isSeveralB b || sameB a b

theorem fits_origin_eq (a b : check.Origin) : check.fits_origin a b = ok (fitsB a b) := by
  unfold check.fits_origin fitsB
  simp only [is_any_origin_eq, bind_ok, is_several_eq, same_origin_eq]
  cases isAnyB a <;> cases isSeveralB b <;> cases sameB a b <;> rfl

def isMemberRoot : check.Root → Bool
  | .ParamOf _ _ => true
  | .ResultOf _ _ => true
  | .Other => false

theorem is_member_root_eq (r : check.Root) : check.is_member_root r = ok (isMemberRoot r) := by
  cases r <;> rfl

/-- An origin as read outside its term (`check.outside`). -/
def outsideL : check.Origin → check.Origin
  | .Any => .Several
  | .Several => .Several
  | .Static => .Static
  | .Inst => .Inst
  | .One .Frame => .One .Frame
  | .One (.Path pa) => if isMemberRoot pa.root then .One (.Path pa) else .Several

theorem outside_eq (o : check.Origin) : check.outside o = ok (outsideL o) := by
  cases o with
  | One s =>
    cases s with
    | Frame => rfl
    | Path pa =>
      simp only [check.outside, outsideL, is_member_root_eq, bind_ok, clone_path]
      cases isMemberRoot pa.root <;> rfl
  | _ => rfl

/-- The origin of a measure value (`check.leaf`). -/
def leafL : check.Origin → check.Origin
  | .Static => .Static
  | .One s => .One s
  | _ => .Several

theorem leaf_eq (o : check.Origin) : check.leaf o = ok (leafL o) := by
  cases o <;> simp [check.leaf, leafL]

/-! ## Paths -/

theorem extend_ids_spec (xs : alloc.vec.Vec Usize) (more : Slice Usize) (t : Usize) :
    ∃ r, check.extend_ids xs more t = ok r ∧ ∀ v, r = .Ok v → v.val = xs.val ++ more.val := by
  unfold check.extend_ids check.extend_ids_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.extend_ids_loop.body t p.1 p.2) more id
    (fun i v => v.val = xs.val ++ more.val.take i)
    (by
      intro i v hi hv
      obtain ⟨r, hr, hri⟩ := push_checked_spec v more.val[i] t
      refine ⟨r, by simp [check.extend_ids_loop.body, next_lt more i hi, check.extend_step, hr], fun v' h => ?_⟩
      rw [hri v' h, hv, List.take_succ_eq_append_getElem hi, List.append_assoc])
    (by intro i e hi; exact ⟨e, by simp [check.extend_ids_loop.body, next_lt more i hi, check.extend_step]⟩)
    (by intro i st hi; simp [check.extend_ids_loop.body, next_ge more i hi])
    xs (by simp)
  exact ⟨r, hl, fun v h => by rw [hr v h, List.take_of_length_le (Nat.le_refl _)]⟩

/-- The path of a term from its record's (`check.path_of`). -/
def PathStep (paths : List check.Path) (t : Nat) : program.Term S → check.Path → Prop
  | .Project r f, pa => pa.base = paths[r.val]!.base ∧ pa.root = paths[r.val]!.root ∧
      pa.fields.val = paths[r.val]!.fields.val ++ [f]
  | tm, pa => pa.base.val = t ∧ pa.root = rootL tm ∧ pa.fields.val = []

theorem pathStep_other {paths : List check.Path} {t : Nat} {tm : program.Term S} {pa : check.Path}
    (h : ∀ r f, tm ≠ .Project r f) (hb : pa.base.val = t) (hr : pa.root = rootL tm) (hf : pa.fields.val = []) :
    PathStep paths t tm pa := by
  cases tm <;> first | exact absurd rfl (h _ _) | exact ⟨hb, hr, hf⟩

theorem path_of_spec (term : program.Term S) (t : Usize) (paths : Slice check.Path)
    (hk : ∀ r f, term = .Project r f → r.val < paths.val.length) :
    ∃ r, check.path_of term t paths = ok r ∧ ∀ pa, r = .Ok pa → PathStep paths.val t.val term pa := by
  cases term
  case Project r f =>
    have hr := hk r f rfl
    obtain ⟨x, hx, hxi⟩ := push_checked_spec paths.val[r.val].fields f t
    cases x with
    | Err e =>
      exact ⟨_, by simp [check.path_of, root_of_eq, slice_index paths r hr, hx]; rfl,
        fun pa h => by cases h⟩
    | Ok v =>
      refine ⟨_, by simp [check.path_of, root_of_eq, slice_index paths r hr, hx]; rfl,
        fun pa h => ?_⟩
      cases h
      simp only [PathStep, get!_eq _ _ hr]
      exact ⟨trivial, trivial, hxi v rfl⟩
  all_goals exact ⟨_, by simp only [check.path_of, root_of_eq, bind_ok]; rfl, fun pa h => by
    cases h; exact pathStep_other (by simp) rfl rfl rfl⟩

theorem path_step_spec (P : program.Program S) (paths : alloc.vec.Vec check.Path) (t : Usize)
    (ht : t.val < P.terms.val.length)
    (hk : ∀ r f, P.terms.val[t.val] = .Project r f → r.val < paths.val.length) :
    ∃ r, check.path_step (.Ok paths) P t = ok r ∧
      ∀ v, r = .Ok v → ∃ pa, v.val = paths.val ++ [pa] ∧ PathStep paths.val t.val P.terms.val[t.val] pa := by
  unfold check.path_step
  obtain ⟨x, hx, hxi⟩ := path_of_spec P.terms.val[t.val] t (alloc.vec.Vec.deref paths)
    (fun r f h => by simpa using hk r f h)
  cases x with
  | Err e => exact ⟨_, by simp [vec_index _ _ ht, hx]; rfl, fun v h => by cases h⟩
  | Ok pa =>
    obtain ⟨y, hy, hyi⟩ := push_checked_spec paths pa t
    exact ⟨y, by simp [vec_index _ _ ht, hx, hy], fun v h => ⟨pa, hyi v h, by simpa using hxi pa rfl⟩⟩

@[simp] theorem path_step_err (P : program.Program S) (e : check.Rejection) (t : Usize) :
    check.path_step (.Err e) P t = ok (.Err e) := by
  simp [check.path_step]

/-- What `check.paths_of` establishes: the path of every term from its record's. -/
def PathsL (P : program.Program S) (paths : List check.Path) : Prop :=
  paths.length = P.terms.val.length ∧
    ∀ j (h : j < P.terms.val.length), PathStep (paths.take j) j P.terms.val[j] paths[j]!

theorem paths_of_spec (P : program.Program S)
    (hkids : ∀ j (h : j < P.terms.val.length), ∀ r f, P.terms.val[j] = .Project r f → r.val < j) :
    ∃ r, check.paths_of P = ok r ∧ ∀ v, r = .Ok v → PathsL P v.val := by
  unfold check.paths_of check.paths_of_loop
  obtain ⟨r, hl', hr⟩ := index_result (fun p => check.paths_of_loop.body P p.1 p.2) P.terms.val.length id
    (fun i (st : alloc.vec.Vec check.Path) => st.val.length = i ∧
      ∀ j (h : j < i) (h' : j < P.terms.val.length), PathStep (st.val.take j) j P.terms.val[j] st.val[j]!)
    (by
      intro i paths hi ⟨h1, h2⟩
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      obtain ⟨y, hy, hyi⟩ := path_step_spec P paths i hi (fun r f h => by rw [h1]; exact hkids i.val hi r f h)
      refine ⟨y, j, by simp [check.paths_of_loop.body, hi', hy, hj], hjv, fun v h => ?_⟩
      obtain ⟨pa, hv, hpa⟩ := hyi v h
      refine ⟨by rw [hv]; simp [h1], fun k hk hk' => ?_⟩
      by_cases hlt : k < i.val
      · rw [hv, take_append_get paths.val pa k (by omega), get_append_lt paths.val pa k (by omega)]
        exact h2 k hlt hk'
      · have hke : k = i.val := by omega
        subst hke
        rw [hv, take_len_append _ _ _ h1, get_len_append _ _ _ h1]
        exact hpa)
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.paths_of_loop.body, hi', hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i < alloc.vec.Vec.len P.terms) := by simp; omega
      simp [check.paths_of_loop.body, this])
    (alloc.vec.Vec.new _) ⟨by simp, fun j h => by omega⟩
  exact ⟨r, hl', fun v h => by obtain ⟨h1, h2⟩ := hr v h; exact ⟨h1, fun j hj => h2 j hj hj⟩⟩

/-- A path's base is a term of the program whose member it reads is its root. -/
def PathOK (P : program.Program S) (pa : check.Path) : Prop :=
  ∃ h : pa.base.val < P.terms.val.length, rootL P.terms.val[pa.base.val] = pa.root

theorem pathsL_ok (P : program.Program S) (paths : List check.Path) (hp : PathsL P paths)
    (hkids : ∀ j (h : j < P.terms.val.length), ∀ r f, P.terms.val[j] = .Project r f → r.val < j) :
    ∀ j, j < P.terms.val.length → PathOK P paths[j]! := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hs := hp.2 j hj
  generalize hterm : P.terms.val[j] = tm at hs
  cases tm
  case Project r f =>
    have hr := hkids j hj r f hterm
    obtain ⟨h1, h2, -⟩ := hs
    rw [take_get! _ _ _ hr] at h1 h2
    obtain ⟨hb, hroot⟩ := ih r.val hr (by omega)
    exact ⟨by rw [h1]; exact hb, by simp only [h1, h2]; exact hroot⟩
  all_goals
    obtain ⟨h1, h2, -⟩ := hs
    exact ⟨by rw [h1]; exact hj, by simp only [h1, hterm, h2]⟩

/-- The paths an origin names are paths of the program. -/
def OriginPaths (P : program.Program S) : check.Origin → Prop
  | .One (.Path pa) => PathOK P pa
  | _ => True

/-- A root that reads a member reads one of the program. -/
def RootIn (P : program.Program S) : check.Root → Prop
  | .ParamOf d i => (paramDecl P d i).isSome
  | .ResultOf d i => (resultDecl P d i).isSome
  | .Other => True

theorem outside_paths {P : program.Program S} {o : check.Origin} (h : OriginPaths P o) :
    OriginPaths P (outsideL o) := by
  cases o with
  | One s =>
    cases s with
    | Frame => trivial
    | Path pa => simp only [outsideL]; split <;> first | exact h | trivial
  | _ => trivial

theorem leaf_paths {P : program.Program S} {o : check.Origin} (h : OriginPaths P o) :
    OriginPaths P (leafL o) := by
  cases o with
  | One s => exact h
  | _ => trivial

theorem join_paths {P : program.Program S} {a b : check.Origin} (ha : OriginPaths P a)
    (hb : OriginPaths P b) : OriginPaths P (joinL a b) := by
  unfold joinL
  split
  · exact hb
  · split
    · exact ha
    · trivial

/-! ## Joins and fits -/

theorem sameB_refl : ∀ o : check.Origin, sameB o o = true := by
  intro o
  cases o with
  | One s => cases s <;> simp [sameB, sameSizerB, samePathB]
  | _ => rfl

theorem sameB_symm : ∀ a b : check.Origin, sameB a b = true → sameB b a = true := by
  intro a b h
  cases a <;> cases b <;> simp_all [sameB]
  rename_i x y
  cases x <;> cases y <;> simp_all [sameSizerB, samePathB]

theorem sameB_trans : ∀ a b c : check.Origin, sameB a b = true → sameB b c = true → sameB a c = true := by
  intro a b c h1 h2
  cases a <;> cases b <;> cases c <;> simp_all [sameB]
  rename_i x y z
  cases x <;> cases y <;> cases z <;> simp_all [sameSizerB, samePathB]

theorem sameB_any {a : check.Origin} (h : sameB a .Any = true) : a = .Any := by
  cases a <;> simp_all [sameB]

theorem sameB_several {a : check.Origin} (h : sameB .Several a = true) : a = .Several := by
  cases a <;> simp_all [sameB]

theorem fitsB_refl (o : check.Origin) : fitsB o o = true := by
  simp [fitsB, sameB_refl]

theorem isAnyB_iff (o : check.Origin) : isAnyB o = true ↔ o = .Any := by
  cases o <;> simp [isAnyB]

theorem isSeveralB_iff (o : check.Origin) : isSeveralB o = true ↔ o = .Several := by
  cases o <;> simp [isSeveralB]

theorem fitsB_trans {a b c : check.Origin} (h1 : fitsB a b = true) (h2 : fitsB b c = true) :
    fitsB a c = true := by
  unfold fitsB at *
  simp only [Bool.or_eq_true] at h1 h2 ⊢
  rcases h1 with (h1 | h1) | h1
  · exact Or.inl (Or.inl h1)
  · rw [isSeveralB_iff] at h1
    subst h1
    rcases h2 with (h2 | h2) | h2
    · simp [isAnyB] at h2
    · exact Or.inl (Or.inr h2)
    · rw [sameB_several h2]; exact Or.inl (Or.inr rfl)
  · rcases h2 with (h2 | h2) | h2
    · rw [isAnyB_iff] at h2
      subst h2
      rw [sameB_any h1]; exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (sameB_trans _ _ _ h1 h2)

theorem fitsB_any {a : check.Origin} (h : fitsB a .Any = true) : a = .Any := by
  unfold fitsB at h
  cases a <;> simp_all [isAnyB, isSeveralB, sameB]

theorem join_fits_left (a b : check.Origin) : fitsB a (joinL a b) = true := by
  unfold joinL
  cases ha : isAnyB a
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact fitsB_refl a
    · simp [fitsB, isSeveralB]
  · simp [fitsB, ha]

theorem join_fits_right (a b : check.Origin) : fitsB b (joinL a b) = true := by
  unfold joinL
  cases ha : isAnyB a
  · simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · simp [fitsB, h]
      · simp [fitsB, sameB_symm _ _ h]
    · simp [fitsB, isSeveralB]
  · simp [fitsB_refl]

theorem join_not_any {a b : check.Origin} (h : isAnyB b = false) : isAnyB (joinL a b) = false := by
  unfold joinL
  split
  · exact h
  · split
    · rename_i ha _
      simpa using ha
    · rfl

theorem fits_outside (o : check.Origin) : fitsB o (outsideL o) = true := by
  cases o with
  | One s =>
    cases s with
    | Frame => exact fitsB_refl _
    | Path pa => simp only [outsideL]; split <;> simp [fitsB, isSeveralB, sameB_refl]
  | _ => simp [outsideL, fitsB, isAnyB, isSeveralB, sameB]

theorem fits_leaf (o : check.Origin) : fitsB o (leafL o) = true := by
  cases o <;> simp [leafL, fitsB, isAnyB, isSeveralB, sameB_refl]

theorem outside_not_any (o : check.Origin) : isAnyB (outsideL o) = false := by
  cases o with
  | One s => cases s with
    | Frame => rfl
    | Path pa => simp only [outsideL]; split <;> rfl
  | _ => rfl

theorem leaf_not_any (o : check.Origin) : isAnyB (leafL o) = false := by
  cases o <;> rfl

/-! ## Declared origins -/

/-- The declared origin of a parameter (`check.decl_origin`). -/
def declOrigL (P : program.Program S) (paths : List check.Path) (pd : program.ParamDecl) : check.Origin :=
  match pd.ty.base with
  | .Inst _ => .Inst
  | .Measure f _ =>
    if pd.ty.lists.val ≠ 0 then .Several else
    match P.families.val[f.val]? with
    | some fam => if staticL fam then .Several else
        match pd.origin with
        | some o => .One (.Path paths[o.val]!)
        | none => .One .Frame
    | none => .Several
  | _ => .Several

/-- What indexing a parameter's declared origin needs: its family, and its origin term's path. -/
def DeclIn (P : program.Program S) (n : Nat) (pd : program.ParamDecl) : Prop :=
  (∀ f s, pd.ty.base = .Measure f s → pd.ty.lists.val = 0 → f.val < P.families.val.length) ∧
    ∀ o, pd.origin = some o → o.val < n

theorem decl_origin_eq (P : program.Program S) (pd : program.ParamDecl) (paths : Slice check.Path)
    (h : DeclIn P paths.val.length pd) :
    check.decl_origin P pd paths = ok (declOrigL P paths.val pd) := by
  unfold check.decl_origin declOrigL
  rcases hb : pd.ty.base with _ | _ | ds | ⟨f, sz⟩
  · rfl
  · rfl
  · rfl
  · simp only []
    by_cases hl : pd.ty.lists.val = 0
    · have hf := h.1 f sz hb hl
      have hl' : pd.ty.lists = 0#usize := by scalar_tac
      simp only [hl', bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq,
        vec_index _ _ hf, bind_ok, is_static_eq, List.getElem?_eq_getElem hf]
      cases staticL P.families.val[f.val] with
      | true => rfl
      | false =>
        cases ho : pd.origin with
        | none => rfl
        | some o =>
          have := h.2 o ho
          simp [slice_index paths o this, get!_eq _ _ this]
    · have hl' : (pd.ty.lists != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h0; apply hl; rw [h0]; rfl
      simp [hl', hl]

theorem paramDecl_at {P : program.Program S} {d i : Usize} {pd : program.ParamDecl}
    (h : paramDecl P d i = some pd) :
    ∃ (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].params.val.length),
      P.defs.val[d.val].params.val[i.val] = pd := by
  unfold paramDecl at h
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at h; cases h
  | some dd =>
    rw [hd] at h
    obtain ⟨hd', rfl⟩ := List.getElem?_eq_some_iff.1 hd
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨hd', hi, he⟩

theorem resultDecl_at {P : program.Program S} {d i : Usize} {rd : program.ResultDecl}
    (h : resultDecl P d i = some rd) :
    ∃ (hd : d.val < P.defs.val.length) (hi : i.val < P.defs.val[d.val].results.val.length),
      P.defs.val[d.val].results.val[i.val] = rd := by
  unfold resultDecl at h
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at h; cases h
  | some dd =>
    rw [hd] at h
    obtain ⟨hd', rfl⟩ := List.getElem?_eq_some_iff.1 hd
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨hd', hi, he⟩

theorem param_origin_eq (P : program.Program S) (d i : Usize) (paths : Slice check.Path)
    {pd : program.ParamDecl} (hpd : paramDecl P d i = some pd) (h : DeclIn P paths.val.length pd) :
    check.param_origin P d i paths = ok (declOrigL P paths.val pd) := by
  obtain ⟨hd, hi, rfl⟩ := paramDecl_at hpd
  simp [check.param_origin, vec_index _ _ hd, vec_index_usize _ _ hi, decl_origin_eq P _ paths h]

/-- The origin of a result as `check.result_origin` reads it from the origins so far. -/
def resOrigL (origs : List check.Origin) (rd : program.ResultDecl) : check.Origin :=
  if rd.body.val < origs.length then outsideL origs[rd.body.val]! else .Several

theorem result_origin_eq (P : program.Program S) (d i : Usize) (origs : Slice check.Origin)
    {rd : program.ResultDecl} (hrd : resultDecl P d i = some rd) :
    check.result_origin P d i origs = ok (resOrigL origs.val rd) := by
  obtain ⟨hd, hi, rfl⟩ := resultDecl_at hrd
  unfold check.result_origin resOrigL
  simp only [vec_index _ _ hd, vec_index _ _ hi, bind_ok]
  by_cases hb : P.defs.val[d.val].results.val[i.val].body.val < origs.val.length
  · have hb' : P.defs.val[d.val].results.val[i.val].body < Slice.len origs := by scalar_tac
    simp [hb, hb', slice_index _ _ hb, outside_eq]
  · have hb' : ¬ P.defs.val[d.val].results.val[i.val].body < Slice.len origs := by scalar_tac
    simp [hb, hb']

/-- The origin of field `fld` of definition `dd`, in `dd`. -/
def fieldOrigL (P : program.Program S) (paths : List check.Path) (origs : List check.Origin)
    (dd : program.Def) : check.Field → check.Origin
  | .Param i => match dd.params.val[i.val]? with
    | some pd => declOrigL P paths pd
    | none => .Several
  | .Result i => match dd.results.val[i.val]? with
    | some rd => resOrigL origs rd
    | none => .Several

theorem field_origin_eq (P : program.Program S) (d f : Usize) (paths : Slice check.Path)
    (origs : Slice check.Origin) {dd : program.Def} {fld : check.Field}
    (hdd : P.defs.val[d.val]? = some dd) (hfo : check.field_of dd f = ok (some fld))
    (hfi : FieldIs dd f (some fld)) (hdecl : ∀ pd ∈ dd.params.val, DeclIn P paths.val.length pd) :
    check.field_origin P d f paths origs = ok (fieldOrigL P paths.val origs.val dd fld) := by
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
  unfold check.field_origin
  simp only [vec_index _ _ hd, bind_ok, hfo]
  cases fld with
  | Param i =>
    have hi : i.val < P.defs.val[d.val].params.val.length := by obtain ⟨h1, _⟩ := hfi; simpa using h1
    have hpd : paramDecl P d i = some P.defs.val[d.val].params.val[i.val] := by
      simp [paramDecl, List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hi]
    show check.param_origin P d i paths = _
    rw [param_origin_eq P d i paths hpd (hdecl _ (List.getElem_mem hi))]
    simp [fieldOrigL, List.getElem?_eq_getElem hi]
  | Result i =>
    have hi : i.val < P.defs.val[d.val].results.val.length := by obtain ⟨-, h1, _⟩ := hfi; simpa using h1
    have hrd : resultDecl P d i = some P.defs.val[d.val].results.val[i.val] := by
      simp [resultDecl, List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hi]
    show check.result_origin P d i origs = _
    rw [result_origin_eq P d i origs hrd]
    simp [fieldOrigL, List.getElem?_eq_getElem hi]

theorem declOrig_not_any (P : program.Program S) (paths : List check.Path) (pd : program.ParamDecl) :
    isAnyB (declOrigL P paths pd) = false := by
  unfold declOrigL
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
  · rfl

theorem resOrig_not_any (origs : List check.Origin) (rd : program.ResultDecl) :
    isAnyB (resOrigL origs rd) = false := by
  unfold resOrigL
  split
  · exact outside_not_any _
  · rfl

theorem fieldOrig_not_any (P : program.Program S) (paths : List check.Path) (origs : List check.Origin)
    (dd : program.Def) (fld : check.Field) : isAnyB (fieldOrigL P paths origs dd fld) = false := by
  cases fld with
  | Param i => simp only [fieldOrigL]; split; exact declOrig_not_any _ _ _; rfl
  | Result i => simp only [fieldOrigL]; split; exact resOrig_not_any _ _; rfl

/-! ## Lifting a field's origin -/

/-- `root` is a field of definition `d` that its nm `nm` finds (`LemmaCore.LiftP.field`). -/
def FieldRoot (P : program.Program S) (d : Usize) (root : check.Root) (nm : Usize) : Prop :=
  ∃ dd, P.defs.val[d.val]? = some dd ∧
    ((∃ i pd, root = .ParamOf d i ∧ dd.params.val[i.val]? = some pd ∧ pd.name = nm ∧
        FieldIs dd nm (some (.Param i))) ∨
      (∃ i rd, root = .ResultOf d i ∧ dd.results.val[i.val]? = some rd ∧ rd.name = nm ∧
        FieldIs dd nm (some (.Result i))))

theorem is_param_field_eq (o : Option check.Field) (i : Usize) :
    check.is_param_field o i = ok (match o with | some (.Param j) => decide (j = i) | _ => false) := by
  rcases o with _ | _ | _ <;> rfl

theorem is_result_field_eq (o : Option check.Field) (i : Usize) :
    check.is_result_field o i = ok (match o with | some (.Result j) => decide (j = i) | _ => false) := by
  rcases o with _ | _ | _ <;> rfl

theorem field_name_spec (P : program.Program S) (root : check.Root) (d : Usize)
    (hr : RootIn P root) :
    ∃ r, check.field_name P root d = ok r ∧ ∀ nm, r = some nm → FieldRoot P d root nm := by
  cases root with
  | Other => exact ⟨none, rfl, fun _ h => by cases h⟩
  | ParamOf e i =>
    by_cases he : e = d
    · subst he
      obtain ⟨pd, hpd⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨hd, hi, hpe⟩ := paramDecl_at hpd
      obtain ⟨o, ho, hoi⟩ := field_of_spec P.defs.val[e.val] P.defs.val[e.val].params.val[i.val].name
      rcases o with _ | ⟨j | j⟩
      · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_param_field_eq],
          fun _ h => by cases h⟩
      · by_cases hj : j = i
        · subst hj
          exact ⟨some P.defs.val[e.val].params.val[j.val].name,
            by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_param_field_eq],
            fun nm h => by
              cases h
              exact ⟨_, List.getElem?_eq_getElem hd, Or.inl ⟨j, _, rfl, List.getElem?_eq_getElem hi, rfl, hoi⟩⟩⟩
        · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_param_field_eq, hj],
            fun _ h => by cases h⟩
      · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_param_field_eq],
          fun _ h => by cases h⟩
    · exact ⟨none, by simp [check.field_name, he], fun _ h => by cases h⟩
  | ResultOf e i =>
    by_cases he : e = d
    · subst he
      obtain ⟨rd, hrd⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨hd, hi, hre⟩ := resultDecl_at hrd
      obtain ⟨o, ho, hoi⟩ := field_of_spec P.defs.val[e.val] P.defs.val[e.val].results.val[i.val].name
      rcases o with _ | ⟨j | j⟩
      · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_result_field_eq],
          fun _ h => by cases h⟩
      · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_result_field_eq],
          fun _ h => by cases h⟩
      · by_cases hj : j = i
        · subst hj
          exact ⟨some P.defs.val[e.val].results.val[j.val].name,
            by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_result_field_eq],
            fun nm h => by
              cases h
              exact ⟨_, List.getElem?_eq_getElem hd, Or.inr ⟨j, _, rfl, List.getElem?_eq_getElem hi, rfl, hoi⟩⟩⟩
        · exact ⟨none, by simp [check.field_name, vec_index _ _ hd, vec_index_usize _ _ hi, ho, is_result_field_eq, hj],
            fun _ h => by cases h⟩
    · exact ⟨none, by simp [check.field_name, he], fun _ h => by cases h⟩

theorem under_spec (record : check.Path) (nm : Usize) (fields : Slice Usize) :
    ∃ r, check.under record nm fields = ok r ∧ ∀ q, r = .Ok q →
      q.base = record.base ∧ q.root = record.root ∧ q.fields.val = record.fields.val ++ [nm] ++ fields.val := by
  obtain ⟨x, hx, hxi⟩ := push_checked_spec record.fields nm record.base
  cases x with
  | Err e => exact ⟨_, by simp [check.under, hx]; rfl, fun q h => by cases h⟩
  | Ok v =>
    obtain ⟨y, hy, hyi⟩ := extend_ids_spec v fields record.base
    cases y with
    | Err e => exact ⟨_, by simp [check.under, hx, hy]; rfl, fun q h => by cases h⟩
    | Ok w =>
      refine ⟨_, by simp [check.under, hx, hy]; rfl, fun q h => ?_⟩
      cases h
      exact ⟨rfl, rfl, by rw [hyi w rfl, hxi v rfl]⟩

/-- What `check.lift_origin` gives for a field of origin `fo` in definition `d`, read through a
record of path `record`. -/
def LiftRel (P : program.Program S) (record : check.Path) (d : Usize) : check.Origin → check.Origin → Prop
  | .Static, o => o = .Static
  | .Several, o => o = .Several
  | .Inst, o => o = .Inst
  | .One .Frame, o => o = .One (.Path record)
  | .One (.Path pa), o => o = .Several ∨ ∃ nm q, FieldRoot P d pa.root nm ∧ o = .One (.Path q) ∧
      q.base = record.base ∧ q.root = record.root ∧ q.fields.val = record.fields.val ++ [nm] ++ pa.fields.val
  | .Any, _ => False

theorem lift_origin_spec (P : program.Program S) (fo : check.Origin) (record : check.Path) (d : Usize)
    (hne : isAnyB fo = false) (hr : ∀ pa, fo = .One (.Path pa) → RootIn P pa.root) :
    ∃ r, check.lift_origin P fo record d = ok r ∧ ∀ o, r = .Ok o → LiftRel P record d fo o := by
  cases fo with
  | Any => simp [isAnyB] at hne
  | Static => exact ⟨_, rfl, fun o h => by cases h; simp only [LiftRel]⟩
  | Several => exact ⟨_, rfl, fun o h => by cases h; simp only [LiftRel]⟩
  | Inst => exact ⟨_, rfl, fun o h => by cases h; simp only [LiftRel]⟩
  | One s =>
    cases s with
    | Frame => exact ⟨_, by simp [check.lift_origin]; rfl, fun o h => by cases h; simp only [LiftRel]⟩
    | Path pa =>
      obtain ⟨x, hx, hxi⟩ := field_name_spec P pa.root d (hr pa rfl)
      cases x with
      | none => exact ⟨.Ok .Several, by simp [check.lift_origin, hx], fun o h => by cases h; exact Or.inl rfl⟩
      | some nm =>
        obtain ⟨y, hy, hyi⟩ := under_spec record nm (alloc.vec.Vec.deref pa.fields)
        cases y with
        | Err e => exact ⟨_, by simp [check.lift_origin, hx, hy]; rfl, fun o h => by cases h⟩
        | Ok q =>
          refine ⟨_, by simp [check.lift_origin, hx, hy]; rfl, fun o h => ?_⟩
          cases h
          obtain ⟨h1, h2, h3⟩ := hyi q rfl
          exact Or.inr ⟨nm, q, hxi nm rfl, rfl, h1, h2, by simpa using h3⟩

theorem liftRel_not_any {P : program.Program S} {record : check.Path} {d : Usize} {fo o : check.Origin}
    (h : LiftRel P record d fo o) : isAnyB o = false := by
  cases fo with
  | Any => cases h
  | One s =>
    cases s with
    | Frame => simp only [LiftRel] at h; subst h; rfl
    | Path pa =>
      rcases h with h | ⟨_, _, _, h, _⟩ <;> subst h <;> rfl
  | _ => simp only [LiftRel] at h; subst h; rfl

theorem liftRel_paths {P : program.Program S} {record : check.Path} {d : Usize} {fo o : check.Origin}
    (h : LiftRel P record d fo o) (hrec : PathOK P record) : OriginPaths P o := by
  cases fo with
  | Any => cases h
  | One s =>
    cases s with
    | Frame => simp only [LiftRel] at h; subst h; exact hrec
    | Path pa =>
      rcases h with h | ⟨_, q, _, h, h1, h2, _⟩
      · subst h; trivial
      · subst h
        obtain ⟨hb, hroot⟩ := hrec
        exact ⟨by rw [h1]; exact hb, by simp only [h1, h2]; exact hroot⟩
  | _ => simp only [LiftRel] at h; subst h; trivial

/-! ## Projections -/

/-- What a field of definition `d` needs for its origin to be lifted: the definition, the field,
the declared origins of its parameters, and the roots of its origin's path. -/
def FieldIn (P : program.Program S) (paths : List check.Path) (origs : List check.Origin) (d f : Usize)
    (dd : program.Def) (fld : check.Field) : Prop :=
  P.defs.val[d.val]? = some dd ∧ check.field_of dd f = ok (some fld) ∧ FieldIs dd f (some fld) ∧
    (∀ pd ∈ dd.params.val, DeclIn P paths.length pd) ∧
    ∀ pa, fieldOrigL P paths origs dd fld = .One (.Path pa) → RootIn P pa.root

theorem project_origin_step_spec (P : program.Program S) (acc : check.Origin) (d f : Usize)
    (record : check.Path) (paths : Slice check.Path) (origs : Slice check.Origin) {dd : program.Def}
    {fld : check.Field} (h : FieldIn P paths.val origs.val d f dd fld) :
    ∃ r, check.project_origin_step (.Ok acc) P d f record paths origs = ok r ∧ ∀ o, r = .Ok o →
      ∃ lo, LiftRel P record d (fieldOrigL P paths.val origs.val dd fld) lo ∧ o = joinL acc lo := by
  obtain ⟨hdd, hfo, hfi, hdecl, hroot⟩ := h
  obtain ⟨x, hx, hxi⟩ := lift_origin_spec P (fieldOrigL P paths.val origs.val dd fld) record d
    (fieldOrig_not_any _ _ _ _ _) hroot
  cases x with
  | Err e =>
    exact ⟨_, by simp [check.project_origin_step, field_origin_eq P d f paths origs hdd hfo hfi hdecl, hx]; rfl,
      fun o h => by cases h⟩
  | Ok lo =>
    exact ⟨.Ok (joinL acc lo), by simp [check.project_origin_step, field_origin_eq P d f paths origs hdd hfo hfi hdecl,
      hx, join_origin_eq], fun o h => by cases h; exact ⟨lo, hxi lo rfl, rfl⟩⟩

@[simp] theorem project_origin_step_err (P : program.Program S) (e : check.Rejection) (d f : Usize)
    (record : check.Path) (paths : Slice check.Path) (origs : Slice check.Origin) :
    check.project_origin_step (.Err e) P d f record paths origs = ok (.Err e) := by
  simp [check.project_origin_step]

/-- What `check.project_origin` establishes of a projection's origin `o`: `several` for a
record without an instance origin, else the join over the record's definitions of the lifted
origins of the field. -/
def ProjRel (P : program.Program S) (syns : List check.Syn) (paths : List check.Path)
    (origs : List check.Origin) (r f : Usize) (o : check.Origin) : Prop :=
  (isInstB origs[r.val]! = false ∧ o = .Several) ∨
    (isInstB origs[r.val]! = true ∧ ∃ ds, check.inst_defs syns[r.val]! = ok (some ds) ∧
      (ds.val ≠ [] → isAnyB o = false) ∧
      ∀ d ∈ ds.val, ∃ dd fld lo, FieldIn P paths origs d f dd fld ∧
        LiftRel P paths[r.val]! d (fieldOrigL P paths origs dd fld) lo ∧ fitsB lo o = true)

theorem project_origin_spec (P : program.Program S) (r f : Usize) (syns : Slice check.Syn)
    (paths : Slice check.Path) (origs : Slice check.Origin) (hro : r.val < origs.val.length)
    (hrs : r.val < syns.val.length) (hrp : r.val < paths.val.length)
    (hds : isInstB origs.val[r.val] = true → ∃ ds, check.inst_defs syns.val[r.val] = ok (some ds) ∧
      ∀ d ∈ ds.val, ∃ dd fld, FieldIn P paths.val origs.val d f dd fld)
    (hrec : PathOK P paths.val[r.val]) :
    ∃ x, check.project_origin P r f syns paths origs = ok x ∧ ∀ o, x = .Ok o →
      ProjRel P syns.val paths.val origs.val r f o ∧ OriginPaths P o := by
  unfold check.project_origin
  cases hi : isInstB origs.val[r.val] with
  | false =>
    exact ⟨.Ok .Several, by simp [slice_index _ _ hro, is_inst_origin_eq, hi], fun o h => by
      cases h; exact ⟨Or.inl ⟨by rw [get!_eq _ _ hro]; exact hi, rfl⟩, trivial⟩⟩
  | true =>
    obtain ⟨ds, hds1, hds2⟩ := hds hi
    obtain ⟨st, hl, hst⟩ := slice_result (fun p => check.project_origin_loop.body P r f paths origs p.1 p.2)
      (alloc.vec.Vec.deref ds) id
      (fun i acc => (0 < i → isAnyB acc = false) ∧ OriginPaths P acc ∧ ∀ d ∈ ds.val.take i, ∃ dd fld lo,
        FieldIn P paths.val origs.val d f dd fld ∧
        LiftRel P paths.val[r.val]! d (fieldOrigL P paths.val origs.val dd fld) lo ∧ fitsB lo acc = true)
      (by
        intro i acc hi' ⟨h1, hp1, h2⟩
        have hi2 : i < ds.val.length := by simpa using hi'
        obtain ⟨dd, fld, hfin⟩ := hds2 ds.val[i] (List.getElem_mem hi2)
        obtain ⟨x, hx, hxi⟩ := project_origin_step_spec P acc ds.val[i] f paths.val[r.val] paths origs hfin
        refine ⟨x, by simp [check.project_origin_loop.body, next_lt _ i hi', slice_index _ _ hrp, hx], fun o h => ?_⟩
        obtain ⟨lo, hlo, rfl⟩ := hxi o h
        refine ⟨fun _ => join_not_any (liftRel_not_any hlo), join_paths hp1 (liftRel_paths hlo hrec), fun d hd => ?_⟩
        rcases (mem_take_succ ds.val i hi2 d).1 hd with hd | rfl
        · obtain ⟨dd', fld', lo', h1', h2', h3'⟩ := h2 d hd
          exact ⟨dd', fld', lo', h1', h2', fitsB_trans h3' (join_fits_left _ _)⟩
        · exact ⟨dd, fld, lo, hfin, by rw [get!_eq _ _ hrp]; exact hlo, join_fits_right _ _⟩)
      (by
        intro i e hi'
        exact ⟨e, by simp [check.project_origin_loop.body, next_lt _ i hi', slice_index _ _ hrp]⟩)
      (by intro i st hi'; simp [check.project_origin_loop.body, next_ge _ i hi'])
      .Any ⟨fun h => by omega, trivial, fun d hd => by simp at hd⟩
    refine ⟨st, by simp [slice_index _ _ hro, is_inst_origin_eq, hi, slice_index _ _ hrs, hds1,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, check.project_origin_loop, hl],
      fun o h => ?_⟩
    obtain ⟨h1, hp1, h2⟩ := hst o h
    refine ⟨Or.inr ⟨by rw [get!_eq _ _ hro]; exact hi, ds, by rw [get!_eq _ _ hrs]; exact hds1,
      fun hne => h1 (by simp only [deref_val]; exact List.length_pos_of_ne_nil hne), fun d hd => ?_⟩, hp1⟩
    obtain ⟨dd, fld, lo, a, b, c⟩ := h2 d (by simpa using hd)
    exact ⟨dd, fld, lo, a, by rw [get!_eq _ _ hrp] at b ⊢; exact b, c⟩

/-! ## Arguments -/

/-- The first argument of parameter `k` (`check.arg_of`). -/
def argOfL (args : List (Usize × Usize)) (k : Usize) : Option Usize :=
  (args.find? (fun a => a.1 == k)).map (·.2)

def argStep (found : Option Usize) (a : Usize × Usize) (k : Usize) : Option Usize :=
  match found with
  | some x => some x
  | none => if a.1 = k then some a.2 else none

theorem argOfL_append (l : List (Usize × Usize)) (a : Usize × Usize) (k : Usize) :
    argOfL (l ++ [a]) k = argStep (argOfL l k) a k := by
  unfold argOfL argStep
  rw [List.find?_append]
  cases h : l.find? (fun a => a.1 == k) with
  | some x => rfl
  | none =>
    simp only [Option.none_or, Option.map_none, List.find?_cons, List.find?_nil]
    by_cases ha : a.1 = k
    · simp [ha]
    · have : (a.1 == k) = false := by simpa using ha
      simp [ha, this]

theorem arg_of_step_eq (found : Option Usize) (a : Usize × Usize) (k : Usize) :
    check.arg_of_step found a k = ok (argStep found a k) := by
  rcases a with ⟨x, y⟩
  cases found with
  | some v => rfl
  | none => by_cases h : x = k <;> simp [check.arg_of_step, argStep, h]

theorem arg_of_eq (args : Slice (Usize × Usize)) (k : Usize) :
    check.arg_of args k = ok (argOfL args.val k) := by
  unfold check.arg_of check.arg_of_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.arg_of_loop.body k p.1 p.2) args id
    (fun i found => found = argOfL (args.val.take i) k)
    (by
      intro i st hi hinv
      refine ⟨argStep st args.val[i] k, ?_, ?_⟩
      · simp [check.arg_of_loop.body, next_lt args i hi, arg_of_step_eq]
      · rw [List.take_succ_eq_append_getElem hi, argOfL_append, ← hinv])
    (by intro i st hi; simp [check.arg_of_loop.body, next_ge args i hi])
    0 none (by simp [argOfL]) (Nat.zero_le _)
  rw [hl, hi, List.take_of_length_le (Nat.le_refl _)]
  rfl

/-- A path from a parameter `k` of the callee `e`, read in the caller as the same path from
`k`'s argument (`check.bound_path`, `LemmaCore.BindP`). -/
def BoundRel (P : program.Program S) (e : Usize) (args : List (Usize × Usize)) (paths : List check.Path)
    (pa q : check.Path) : Prop :=
  ∃ k pd a, pa.root = .ParamOf e k ∧ paramDecl P e k = some pd ∧ pd.preds.val = [] ∧
    (∀ rd, pd.kind ≠ .Rows rd) ∧ argOfL args k = some a ∧ q.base = paths[a.val]!.base ∧
    q.root = paths[a.val]!.root ∧ q.fields.val = paths[a.val]!.fields.val ++ pa.fields.val

theorem is_rows_kind_eq (k : program.ParamKind) :
    check.is_rows_kind k = ok (match k with | .Rows _ => true | _ => false) := by
  cases k <;> rfl

theorem bound_path_spec (P : program.Program S) (e : Usize) (args : Slice (Usize × Usize))
    (pa : check.Path) (paths : Slice check.Path) (hr : RootIn P pa.root)
    (ha : ∀ a ∈ args.val, a.2.val < paths.val.length) :
    ∃ x, check.bound_path P e args pa paths = ok x ∧ ∀ q, x = .Ok (some q) →
      BoundRel P e args.val paths.val pa q := by
  unfold check.bound_path
  rcases hroot : pa.root with ⟨e2, k⟩ | ⟨e2, k⟩ | _
  · rw [hroot] at hr
    by_cases he : e2 = e
    · subst he
      obtain ⟨pd, hpd⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨hd, hk, hpe⟩ := paramDecl_at hpd
      have hd' := hd
      cases hpre : pd.preds.val with
      | cons x l =>
        refine ⟨.Ok none, ?_, fun q h => by cases h⟩
        simp [vec_index _ _ hd, vec_index_usize _ _ hk, hpe, is_empty_eq, hpre]
      | nil =>
        cases hkind : pd.kind with
        | Rows rd =>
          refine ⟨.Ok none, ?_, fun q h => by cases h⟩
          simp [vec_index _ _ hd, vec_index_usize _ _ hk, hpe, is_empty_eq, hpre, is_rows_kind_eq, hkind]
        | Scalar | List =>
          cases harg : argOfL args.val k with
          | none =>
            refine ⟨.Ok none, ?_, fun q h => by cases h⟩
            simp [vec_index _ _ hd, vec_index_usize _ _ hk, hpe, is_empty_eq, is_rows_kind_eq, arg_of_eq, harg]
          | some a =>
            have hap : a.val < paths.val.length := by
              unfold argOfL at harg
              obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 harg
              exact ha x (List.mem_of_find?_eq_some hx)
            obtain ⟨y, hy, hyi⟩ := extend_ids_spec paths.val[a.val].fields (alloc.vec.Vec.deref pa.fields) a
            cases y with
            | Err err =>
              refine ⟨.Err err, ?_, fun q h => by cases h⟩
              simp [vec_index _ _ hd, vec_index_usize _ _ hk, hpe, is_empty_eq, hpre, is_rows_kind_eq, hkind, arg_of_eq,
                harg, slice_index _ _ hap, hy]
            | Ok w =>
              refine ⟨.Ok (some { paths.val[a.val] with fields := w }), ?_, fun q h => ?_⟩
              · simp [vec_index _ _ hd, vec_index_usize _ _ hk, hpe, is_empty_eq, hpre, is_rows_kind_eq, hkind, arg_of_eq,
                  harg, slice_index _ _ hap, hy]
              · cases h
                refine ⟨k, pd, a, hroot, hpd, hpre, fun rd h => (by rw [hkind] at h; cases h), harg, ?_, ?_, ?_⟩
                · rw [get!_eq _ _ hap]
                · rw [get!_eq _ _ hap]
                · rw [get!_eq _ _ hap]; simpa using hyi w rfl
    · exact ⟨.Ok none, by simp [he], fun q h => by cases h⟩
  · exact ⟨.Ok none, rfl, fun q h => by cases h⟩
  · exact ⟨.Ok none, rfl, fun q h => by cases h⟩

/-- What `check.binds` establishes when an argument of origin `oa` binds a parameter of origin
`po` (`LemmaCore.BindL`). -/
def BindsRel (P : program.Program S) (e : Usize) (args : List (Usize × Usize)) (paths : List check.Path)
    (oa : check.Origin) : check.Origin → Prop
  | .Several => True
  | .Static => isAnyB oa = true ∨ oa = .Static
  | .Inst => isAnyB oa = true ∨ oa = .Inst
  | .One .Frame => False
  | .One (.Path pa) => ∃ q, BoundRel P e args paths pa q ∧
      (isAnyB oa = true ∨ sameB oa (.One (.Path q)) = true)
  | .Any => False

theorem binds_spec (P : program.Program S) (e : Usize) (args : Slice (Usize × Usize)) (oa po : check.Origin)
    (paths : Slice check.Path) (hne : isAnyB po = false)
    (hr : ∀ pa, po = .One (.Path pa) → RootIn P pa.root)
    (ha : ∀ a ∈ args.val, a.2.val < paths.val.length) :
    ∃ x, check.binds P e args oa po paths = ok x ∧ (x = .Ok true → BindsRel P e args.val paths.val oa po) := by
  cases po with
  | Any => simp [isAnyB] at hne
  | Several => exact ⟨_, rfl, fun _ => trivial⟩
  | Static =>
    refine ⟨.Ok (isAnyB oa || (match oa with | .Static => true | _ => false)), ?_, fun h => ?_⟩
    · cases oa <;> simp [check.binds, is_any_origin_eq, isAnyB]
    · simp only [core.result.Result.Ok.injEq, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by cases oa <;> simp_all)
  | Inst =>
    refine ⟨.Ok (isAnyB oa || isInstB oa), ?_, fun h => ?_⟩
    · cases oa <;> simp [check.binds, is_any_origin_eq, is_inst_origin_eq, isAnyB, isInstB]
    · simp only [core.result.Result.Ok.injEq, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by cases oa <;> simp_all [isInstB])
  | One s =>
    cases s with
    | Frame => exact ⟨_, rfl, fun h => by cases h⟩
    | Path pa =>
      obtain ⟨x, hx, hxi⟩ := bound_path_spec P e args pa paths (hr pa rfl) ha
      cases x with
      | Err err => exact ⟨.Err err, by simp [check.binds, hx], fun h => by cases h⟩
      | Ok o =>
        cases o with
        | none => exact ⟨.Ok false, by simp [check.binds, hx], fun h => by cases h⟩
        | some q =>
          refine ⟨.Ok (isAnyB oa || sameB oa (.One (.Path q))), ?_, fun h => ?_⟩
          · cases ho : isAnyB oa <;> simp [check.binds, hx, is_any_origin_eq, ho, same_origin_eq]
          · simp only [core.result.Result.Ok.injEq, Bool.or_eq_true] at h
            exact ⟨q, hxi q rfl, h⟩

/-- What a parameter's declared origin needs: its family and origin term are in range, and the
roots of its path are members of the program. -/
def DeclOK (P : program.Program S) (paths : List check.Path) (pd : program.ParamDecl) : Prop :=
  DeclIn P paths.length pd ∧ ∀ pa, declOrigL P paths pd = .One (.Path pa) → RootIn P pa.root

theorem bind_step_spec (P : program.Program S) (e : Usize) (args : Slice (Usize × Usize))
    (arg : Usize × Usize) (paths : Slice check.Path) (origs : Slice check.Origin) {pd : program.ParamDecl}
    (hpd : paramDecl P e arg.1 = some pd) (hd : DeclOK P paths.val pd) (hao : arg.2.val < origs.val.length)
    (ha : ∀ a ∈ args.val, a.2.val < paths.val.length) :
    ∃ x, check.bind_step (.Ok ()) P e args arg paths origs = ok x ∧
      (x = .Ok () → BindsRel P e args.val paths.val origs.val[arg.2.val]! (declOrigL P paths.val pd)) := by
  obtain ⟨y, hy, hyi⟩ := binds_spec P e args origs.val[arg.2.val] (declOrigL P paths.val pd) paths
    (declOrig_not_any _ _ _) hd.2 ha
  rcases arg with ⟨j, a⟩
  cases y with
  | Err err =>
    exact ⟨.Err err, by simp [check.bind_step, param_origin_eq P e j paths hpd hd.1, slice_index _ _ hao, hy],
      fun h => by cases h⟩
  | Ok b =>
    cases b with
    | true =>
      exact ⟨.Ok (), by simp [check.bind_step, param_origin_eq P e j paths hpd hd.1, slice_index _ _ hao, hy],
        fun _ => by rw [get!_eq _ _ hao]; exact hyi rfl⟩
    | false =>
      exact ⟨_, by simp [check.bind_step, param_origin_eq P e j paths hpd hd.1, slice_index _ _ hao, hy]; rfl,
        fun h => by cases h⟩

@[simp] theorem bind_step_err (P : program.Program S) (e : Usize) (args : Slice (Usize × Usize))
    (arg : Usize × Usize) (paths : Slice check.Path) (origs : Slice check.Origin) (err : check.Rejection) :
    check.bind_step (.Err err) P e args arg paths origs = ok (.Err err) := by
  simp [check.bind_step]

theorem bind_args_spec (P : program.Program S) (e : Usize) (args : Slice (Usize × Usize))
    (paths : Slice check.Path) (origs : Slice check.Origin)
    (hargs : ∀ a ∈ args.val, ∃ pd, paramDecl P e a.1 = some pd ∧ DeclOK P paths.val pd)
    (ha : ∀ a ∈ args.val, a.2.val < paths.val.length ∧ a.2.val < origs.val.length) :
    ∃ x, check.bind_args P e args paths origs = ok x ∧ (x = .Ok () → ∀ a ∈ args.val, ∃ pd,
      paramDecl P e a.1 = some pd ∧ BindsRel P e args.val paths.val origs.val[a.2.val]! (declOrigL P paths.val pd)) := by
  unfold check.bind_args check.bind_args_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.bind_args_loop.body P e args paths origs p.1 p.2) args id
    (fun i (_ : Unit) => ∀ a ∈ args.val.take i, ∃ pd, paramDecl P e a.1 = some pd ∧
      BindsRel P e args.val paths.val origs.val[a.2.val]! (declOrigL P paths.val pd))
    (by
      intro i u hi h1
      obtain ⟨pd, hpd, hdk⟩ := hargs args.val[i] (List.getElem_mem hi)
      obtain ⟨x, hx, hxi⟩ := bind_step_spec P e args args.val[i] paths origs hpd hdk
        (ha _ (List.getElem_mem hi)).2 (fun a h => (ha a h).1)
      refine ⟨x, by simp [check.bind_args_loop.body, next_lt args i hi, hx], fun u' h => ?_⟩
      cases u'
      intro a hmem
      rcases (mem_take_succ args.val i hi a).1 hmem with hmem | rfl
      · exact h1 a hmem
      · exact ⟨pd, hpd, hxi h⟩)
    (by intro i err hi; exact ⟨err, by simp [check.bind_args_loop.body, next_lt args i hi]⟩)
    (by intro i st hi; simp [check.bind_args_loop.body, next_ge args i hi])
    () (by simp)
  exact ⟨r, hl, fun h => by have := hr () h; rwa [List.take_of_length_le (Nat.le_refl _)] at this⟩

def calleeFitsB : check.Origin → Bool
  | .Several => true
  | .One .Frame => true
  | _ => false

theorem callee_fits_eq (o : check.Origin) : check.callee_fits o = ok (calleeFitsB o) := by
  cases o with
  | One s => cases s <;> rfl
  | _ => rfl

theorem bind_callees_spec (P : program.Program S) (e : Usize) (callees : Slice (program.CalleeLit S)) (t : Usize)
    (paths : Slice check.Path)
    (hc : ∀ c ∈ callees.val, ∃ pd, paramDecl P e c.param = some pd ∧ DeclIn P paths.val.length pd) :
    ∃ x, check.bind_callees P e callees t paths = ok x ∧ (x = .Ok () → ∀ c ∈ callees.val, ∃ pd,
      paramDecl P e c.param = some pd ∧ calleeFitsB (declOrigL P paths.val pd) = true) := by
  unfold check.bind_callees check.bind_callees_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.bind_callees_loop.body P e t paths p.1 p.2) callees id
    (fun i (_ : Unit) => ∀ c ∈ callees.val.take i, ∃ pd, paramDecl P e c.param = some pd ∧
      calleeFitsB (declOrigL P paths.val pd) = true)
    (by
      intro i u hi h1
      obtain ⟨pd, hpd, hdk⟩ := hc callees.val[i] (List.getElem_mem hi)
      cases hb : calleeFitsB (declOrigL P paths.val pd) with
      | false =>
        exact ⟨_, by simp [check.bind_callees_loop.body, next_lt callees i hi, check.callee_origin_step,
          param_origin_eq P e _ paths hpd hdk, callee_fits_eq, hb]; rfl, fun u' h => by cases h⟩
      | true =>
        refine ⟨.Ok (), by simp [check.bind_callees_loop.body, next_lt callees i hi, check.callee_origin_step,
          param_origin_eq P e _ paths hpd hdk, callee_fits_eq, hb], fun u' _ c hmem => ?_⟩
        rcases (mem_take_succ callees.val i hi c).1 hmem with hmem | rfl
        · exact h1 c hmem
        · exact ⟨pd, hpd, hb⟩)
    (by
      intro i err hi
      exact ⟨err, by simp [check.bind_callees_loop.body, next_lt callees i hi, check.callee_origin_step]⟩)
    (by intro i st hi; simp [check.bind_callees_loop.body, next_ge callees i hi])
    () (by simp)
  exact ⟨r, hl, fun h => by have := hr () h; rwa [List.take_of_length_le (Nat.le_refl _)] at this⟩

/-! ## Joins of children -/

theorem foldl_join_fits {α : Type} (g : α → check.Origin) :
    ∀ (l : List α) (acc : check.Origin),
      fitsB acc (l.foldl (fun a x => joinL a (g x)) acc) = true ∧
        ∀ x ∈ l, fitsB (g x) (l.foldl (fun a x => joinL a (g x)) acc) = true := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fitsB_refl _, fun x h => by cases h⟩
  | cons y l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (joinL acc (g y))
    refine ⟨fitsB_trans (join_fits_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fitsB_trans (join_fits_right _ _) h1
    · exact h2 x hx

theorem foldl_join_paths {P : program.Program S} {α : Type} (g : α → check.Origin) :
    ∀ (l : List α) (acc : check.Origin), OriginPaths P acc → (∀ x ∈ l, OriginPaths P (g x)) →
      OriginPaths P (l.foldl (fun a x => joinL a (g x)) acc) := by
  intro l
  induction l with
  | nil => intro acc h _; exact h
  | cons y l ih =>
    intro acc h hl
    exact ih _ (join_paths h (hl y List.mem_cons_self)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem join_ids_eq (ts : Slice Usize) (origs : Slice check.Origin) (h : ∀ c ∈ ts.val, c.val < origs.val.length) :
    check.join_ids ts origs = ok (ts.val.foldl (fun a c => joinL a origs.val[c.val]!) .Any) := by
  unfold check.join_ids check.join_ids_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_loop (fun p => check.join_ids_loop.body origs p.1 p.2) ts id
    (fun a c => joinL a origs.val[c.val]!) id (fun _ _ => True)
    (by
      intro i st hi _
      have hc := h ts.val[i] (List.getElem_mem hi)
      exact ⟨joinL st origs.val[ts.val[i].val]!, by simp [check.join_ids_loop.body, next_lt ts i hi,
        check.join_step_origin, slice_index _ _ hc, join_origin_eq, get!_eq _ _ hc], trivial, rfl⟩)
    (by intro i st hi; simp [check.join_ids_loop.body, next_ge ts i hi])
    0 .Any trivial
  rw [hl, hi]
  rfl

theorem join_candidates_eq (cands : Slice (Option S × Usize)) (origs : Slice check.Origin)
    (h : ∀ c ∈ cands.val, c.2.val < origs.val.length) :
    check.join_candidates cands origs = ok (cands.val.foldl (fun a c => joinL a origs.val[c.2.val]!) .Any) := by
  unfold check.join_candidates check.join_candidates_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_loop (fun p => check.join_candidates_loop.body origs p.1 p.2) cands id
    (fun a c => joinL a origs.val[c.2.val]!) id (fun _ _ => True)
    (by
      intro i st hi _
      have hc := h cands.val[i] (List.getElem_mem hi)
      rcases hx : cands.val[i] with ⟨o, c⟩
      rw [hx] at hc
      exact ⟨joinL st origs.val[c.val]!, by simp [check.join_candidates_loop.body, next_lt cands i hi, hx,
        check.join_step_origin, slice_index _ _ hc, join_origin_eq, get!_eq _ _ hc], trivial, by simp⟩)
    (by intro i st hi; simp [check.join_candidates_loop.body, next_ge cands i hi])
    0 .Any trivial
  rw [hl, hi]
  rfl

theorem join_branches_eq (acc : check.Origin) (bs : Slice (Usize × Usize)) (origs : Slice check.Origin)
    (h : ∀ b ∈ bs.val, b.2.val < origs.val.length) :
    check.join_branches acc bs origs = ok (bs.val.foldl (fun a b => joinL a origs.val[b.2.val]!) acc) := by
  unfold check.join_branches check.join_branches_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_loop (fun p => check.join_branches_loop.body origs p.1 p.2) bs id
    (fun a b => joinL a origs.val[b.2.val]!) id (fun _ _ => True)
    (by
      intro i st hi _
      have hc := h bs.val[i] (List.getElem_mem hi)
      rcases hx : bs.val[i] with ⟨o, c⟩
      rw [hx] at hc
      exact ⟨joinL st origs.val[c.val]!, by simp [check.join_branches_loop.body, next_lt bs i hi, hx,
        check.join_step_origin, slice_index _ _ hc, join_origin_eq, get!_eq _ _ hc], trivial, by simp⟩)
    (by intro i st hi; simp [check.join_branches_loop.body, next_ge bs i hi])
    0 acc trivial
  rw [hl, hi]
  rfl

def someL (o : check.Origin) : check.Origin := if isAnyB o then .Several else o

theorem some_origin_eq (o : check.Origin) : check.some_origin o = ok (someL o) := by
  unfold check.some_origin someL
  simp only [is_any_origin_eq, bind_ok]
  cases isAnyB o <;> rfl

/-! ## Measures -/

/-- The origin of a literal or of a fresh result sized by its owner (`check.owner_origin`). -/
def ownerOrigL (own : program.OwnKind) (owner : Option Usize) (paths : List check.Path) : check.Origin :=
  match own with
  | .Static => .Static
  | .Frame => .One .Frame
  | .Term => match owner with
    | some c => .One (.Path paths[c.val]!)
    | none => .Any

theorem owner_origin_eq (own : program.OwnKind) (owner : Option Usize) (paths : Slice check.Path)
    (h : own = .Term → ∃ c, owner = some c ∧ c.val < paths.val.length) :
    check.owner_origin own owner paths = ok (ownerOrigL own owner paths.val) := by
  cases own with
  | Static => rfl
  | Frame => rfl
  | Term =>
    obtain ⟨c, rfl, hc⟩ := h rfl
    simp [check.owner_origin, ownerOrigL, slice_index _ _ hc, get!_eq _ _ hc]

theorem literal_step_ok (P : program.Program S) (c : Usize) (hc : c.val < P.terms.val.length)
    (hu : ∀ n f u o w, P.terms.val[c.val] = .MeasLit n f u o w → ∃ fam, UnitOf P f u fam) :
    ∃ b, check.literal_step P c = ok b := by
  unfold check.literal_step check.literal_step_term
  cases ht : P.terms.val[c.val]
  case MeasLit n f u o w =>
    obtain ⟨fam, hf, hu'⟩ := hu n f u o w ht
    obtain ⟨hfl, rfl⟩ := List.getElem?_eq_some_iff.1 hf
    exact ⟨!isTermL P.families.val[f.val].units.val[u.val], by simp [vec_index _ _ hc, ht, vec_index_usize _ _ hfl, dynamic_unit_eq _ _ hu']⟩
  all_goals exact ⟨false, by simp [vec_index _ _ hc, ht]⟩

/-- What the measure checks of a term need of an operand `c`: it is a term, with a type, an
origin, and a unit of its family when it is a literal. -/
def OperandIn (P : program.Program S) (syns : List check.Syn) (origs : List check.Origin) (c : Usize) : Prop :=
  c.val < P.terms.val.length ∧ c.val < syns.length ∧ c.val < origs.length ∧
    ∀ n f u o w, P.terms.val[c.val]? = some (.MeasLit n f u o w) → ∃ fam, UnitOf P f u fam

/-- The family of a term that has exactly a measure type (`check.syn_family`). -/
def synFamL (s : check.Syn) : Option Usize :=
  if s.lists.val = 0 then
    match s.flex with
    | .Exact (.Measure f _) => some f
    | _ => none
  else none

theorem syn_family_eq (s : check.Syn) : check.syn_family s = ok (synFamL s) := by
  rcases s with ⟨n, fl⟩
  unfold check.syn_family synFamL
  by_cases h : n = 0#usize
  · subst h
    rcases fl with _ | (_ | _ | _ | ⟨f, sz⟩) | _ <;> rfl
  · have h' : n.val ≠ 0 := by intro h0; apply h; scalar_tac
    simp [h, h']

def isRoundingB : program.Op → Bool
  | .Round | .Floor | .Ceil => true
  | _ => false

theorem is_rounding_eq (o : program.Op) : check.is_rounding o = ok (isRoundingB o) := by
  cases o <;> rfl

theorem keep_step_ok (P : program.Program S) (o : program.Op) (ko : check.Origin) (c : Usize)
    (syns : Slice check.Syn) (origs : Slice check.Origin) (h : OperandIn P syns.val origs.val c) :
    ∃ x, check.keep_step (.Ok ()) P o ko c syns origs = ok x := by
  obtain ⟨hct, hcs, hco, hu⟩ := h
  obtain ⟨b, hb⟩ := literal_step_ok P c hct (fun n f u ow w ht => hu n f u ow w (by
    rw [List.getElem?_eq_getElem hct, ht]))
  cases hm : synFamL syns.val[c.val] with
  | none => exact ⟨_, by simp [check.keep_step, slice_index _ _ hcs, syn_family_eq, hm]; rfl⟩
  | some f =>
    obtain ⟨r, hr, -⟩ := family_of_spec P f c
    unfold check.keep_step
    simp only [slice_index _ _ hcs, syn_family_eq, hm, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hr]
    cases r with
    | Err e => exact ⟨.Err e, by simp⟩
    | Ok fam =>
      simp only [bind_ok, is_static_eq, is_rounding_eq, hb, slice_index _ _ hco, is_any_origin_eq,
        same_origin_eq, reject_eq]
      split_ifs <;> exact ⟨_, rfl⟩

@[simp] theorem keep_step_err (P : program.Program S) (o : program.Op) (ko : check.Origin) (c : Usize)
    (syns : Slice check.Syn) (origs : Slice check.Origin) (e : check.Rejection) :
    check.keep_step (.Err e) P o ko c syns origs = ok (.Err e) := by
  simp [check.keep_step]

theorem keep_origin_spec (P : program.Program S) (o : program.Op) (ts : Slice Usize) (k : Usize)
    (syns : Slice check.Syn) (origs : Slice check.Origin) (hk : k.val < ts.val.length)
    (hts : ∀ c ∈ ts.val, OperandIn P syns.val origs.val c) :
    ∃ x, check.keep_origin P o ts k syns origs = ok x ∧ ∀ o', x = .Ok o' → o' = leafL origs.val[ts.val[k.val].val]! := by
  have hck := (hts _ (List.getElem_mem hk)).2.2.1
  obtain ⟨r, hl, -⟩ := slice_result (fun p => check.keep_origin_loop.body P o syns origs origs.val[ts.val[k.val].val] p.1 p.2)
    ts id (fun _ (_ : Unit) => True)
    (by
      intro i u hi _
      obtain ⟨x, hx⟩ := keep_step_ok P o origs.val[ts.val[k.val].val] ts.val[i] syns origs
        (hts _ (List.getElem_mem hi))
      exact ⟨x, by simp [check.keep_origin_loop.body, next_lt ts i hi, hx], fun _ _ => trivial⟩)
    (by intro i e hi; exact ⟨e, by simp [check.keep_origin_loop.body, next_lt ts i hi]⟩)
    (by intro i st hi; simp [check.keep_origin_loop.body, next_ge ts i hi])
    () trivial
  cases r with
  | Err e =>
    exact ⟨.Err e, by simp [check.keep_origin, slice_index _ _ hk, slice_index _ _ hck, leaf_eq,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, check.keep_origin_loop, hl],
      fun o' h => by cases h⟩
  | Ok u =>
    exact ⟨.Ok (leafL origs.val[ts.val[k.val].val]), by simp [check.keep_origin, slice_index _ _ hk,
      slice_index _ _ hck, leaf_eq, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      check.keep_origin_loop, hl], fun o' h => by cases h; rw [get!_eq _ _ hck]⟩

/-- The origin of a fresh result of a measure operation (`check.fresh_origin`). -/
def freshOrigL (res : program.MRes) (owner : Option Usize) (paths : List check.Path) : check.Origin :=
  match res with
  | .Fresh _ _ own => ownerOrigL own owner paths
  | _ => .Any

theorem fresh_origin_eq (res : program.MRes) (owner : Option Usize) (paths : Slice check.Path)
    (h : ∀ g u, res = .Fresh g u .Term → ∃ c, owner = some c ∧ c.val < paths.val.length) :
    check.fresh_origin res owner paths = ok (freshOrigL res owner paths.val) := by
  cases res with
  | Fresh g u own => exact owner_origin_eq own owner paths (fun h' => by subst h'; exact h g u rfl)
  | _ => rfl

theorem conv_origin_spec (P : program.Program S) (e f u : Usize) (toNum : Bool) (t : Usize)
    (origs : Slice check.Origin) {fam : program.Family S} (hf : UnitOf P f u fam)
    (he : e.val < origs.val.length) :
    ∃ x, check.conv_origin P e f u toNum t origs = ok x ∧ ∀ o, x = .Ok o →
      o = if toNum then .Any else leafL origs.val[e.val]! := by
  obtain ⟨hf1, hu⟩ := hf
  obtain ⟨hfl, rfl⟩ := List.getElem?_eq_some_iff.1 hf1
  rw [get!_eq _ _ he]
  unfold check.conv_origin
  simp only [slice_index _ _ he, vec_index _ _ hfl, dynamic_unit_eq _ _ hu, bind_ok, is_several_eq,
    is_inst_origin_eq, leaf_eq]
  repeat' split
  all_goals first
    | exact ⟨_, rfl, fun o h => by cases h; simp_all⟩
    | exact ⟨_, rfl, fun o h => by cases h⟩

/-- What `check.mfold_origin` establishes of a fold over measures. -/
def MfoldRel (origs : List check.Origin) (body : Usize) (zero : Option Usize) (o : check.Origin) :
    program.MRes → Prop
  | .Keep _ => o = leafL (outsideL origs[body.val]!) ∧ ∀ z, zero = some z → fitsB origs[z.val]! o = true
  | .Loose _ => o = .Several
  | _ => False

theorem mfold_origin_spec (res : program.MRes) (body : Usize) (zero : Option Usize) (origs : Slice check.Origin)
    (hres : ∀ g u own, res ≠ .Fresh g u own) (hplain : res ≠ .Plain) (hb : body.val < origs.val.length)
    (hz : ∀ z, zero = some z → z.val < origs.val.length) :
    ∃ x, check.mfold_origin res body zero origs = ok x ∧ ∀ o, x = .Ok o → MfoldRel origs.val body zero o res := by
  cases res with
  | Plain => exact absurd rfl hplain
  | Fresh g u own => exact absurd rfl (hres g u own)
  | Loose u => exact ⟨_, rfl, fun o h => by cases h; rfl⟩
  | Keep k =>
    cases zero with
    | none =>
      exact ⟨.Ok (leafL (outsideL origs.val[body.val])), by simp [check.mfold_origin, slice_index _ _ hb, outside_eq,
        leaf_eq], fun o h => by cases h; exact ⟨by rw [get!_eq _ _ hb], fun z hz' => by cases hz'⟩⟩
    | some z =>
      have hzl := hz z rfl
      cases hfz : fitsB origs.val[z.val] (leafL (outsideL origs.val[body.val])) with
      | false =>
        exact ⟨_, by simp [check.mfold_origin, slice_index _ _ hb, slice_index _ _ hzl, outside_eq, leaf_eq,
          fits_origin_eq, hfz]; rfl, fun o h => by cases h⟩
      | true =>
        exact ⟨.Ok (leafL (outsideL origs.val[body.val])), by simp [check.mfold_origin, slice_index _ _ hb,
          slice_index _ _ hzl, outside_eq, leaf_eq, fits_origin_eq, hfz], fun o h => by
            cases h
            exact ⟨by rw [get!_eq _ _ hb], fun z' hz' => by cases hz'; rw [get!_eq _ _ hzl]; exact hfz⟩⟩

theorem bound_origin_eq (b : Usize) (lists : Slice (Option Usize)) (origs : Slice check.Origin) {l : Usize}
    (h : lists.val[b.val]? = some (some l)) (hl : l.val < origs.val.length) :
    check.bound_origin b lists origs = ok (outsideL origs.val[l.val]!) := by
  obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.1 h
  simp [check.bound_origin, slice_index _ _ hb, he, slice_index _ _ hl, outside_eq, get!_eq _ _ hl]

/-! ## The origin of a term -/

/-- What the origin pass reads: the term pass and the member pass accepted the program, and
the paths are computed. -/
structure OEnv (inst : program.Scalar S) (P : program.Program S) (lists : List (Option Usize))
    (scopes : List check.Scope) (syns : List check.Syn) (paths : List check.Path) : Prop where
  terms : TermsOK inst P lists scopes syns
  members : MembersOK P scopes syns
  paths : PathsL P paths

section Env

variable {inst : program.Scalar S} {P : program.Program S} {lists : List (Option Usize)}
  {scopes : List check.Scope} {syns : List check.Syn} {paths : List check.Path}

theorem OEnv.kids (h : OEnv inst P lists scopes syns paths) (j : Nat) (hj : j < P.terms.val.length) :
    ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j := (h.terms.2.2 j hj).1.lt

theorem OEnv.pathOK (h : OEnv inst P lists scopes syns paths) (j : Nat) (hj : j < P.terms.val.length) :
    PathOK P paths[j]! :=
  pathsL_ok P paths h.paths (fun j hj r f hr => h.kids j hj (r, none) (by rw [hr]; simp [kidsOf])) j hj

theorem OEnv.rootIn (h : OEnv inst P lists scopes syns paths) {pa : check.Path} (hp : PathOK P pa) :
    RootIn P pa.root := by
  obtain ⟨hb, hr⟩ := hp
  have htl := (h.terms.2.2 pa.base.val hb).2
  rw [← hr]
  generalize P.terms.val[pa.base.val] = tm at htl
  cases tm
  case Param d i => obtain ⟨pd, hpd, -⟩ := htl; simp [rootL, RootIn, hpd]
  case Result d i => obtain ⟨rd, hrd, -⟩ := htl; simp [rootL, RootIn, hrd]
  all_goals trivial

theorem OEnv.declOK (h : OEnv inst P lists scopes syns paths) {d : Usize} {dd : program.Def}
    (hdd : P.defs.val[d.val]? = some dd) {pd : program.ParamDecl} (hpd : pd ∈ dd.params.val) :
    DeclOK P paths pd := by
  have hor := (h.members.params d dd hdd pd hpd).2.2.2.2
  have hlen : paths.length = P.terms.val.length := h.paths.1
  have hsc : scopes.length = P.terms.val.length := h.terms.1
  have hin : DeclIn P paths.length pd := by
    refine ⟨fun f sz hb hl => ?_, fun o ho => ?_⟩
    · have hm : measOfP pd.ty = some (f, sz) := by simp [measOfP, hl, hb]
      unfold OriginOK at hor
      rw [hm] at hor
      obtain ⟨fam, hfam, -⟩ := hor
      exact (List.getElem?_eq_some_iff.1 hfam).1
    · unfold OriginOK at hor
      cases hm : measOfP pd.ty with
      | none => rw [hm] at hor; rw [hor] at ho; cases ho
      | some x =>
        rw [hm] at hor
        obtain ⟨fam, -, h1, -⟩ := hor
        obtain ⟨v, -, hv⟩ := h1 o ho
        have := hv.1
        omega
  refine ⟨hin, fun pa hpa => ?_⟩
  unfold declOrigL at hpa
  split at hpa
  · cases hpa
  · split at hpa
    · cases hpa
    · split at hpa
      · split at hpa
        · cases hpa
        · split at hpa
          · next o ho =>
            cases hpa
            exact h.rootIn (h.pathOK o.val (by have := hin.2 o ho; omega))
          · cases hpa
      · cases hpa
  · cases hpa

theorem OEnv.declPaths (h : OEnv inst P lists scopes syns paths) (pd : program.ParamDecl)
    (hin : DeclIn P paths.length pd) : OriginPaths P (declOrigL P paths pd) := by
  have hlen : paths.length = P.terms.val.length := h.paths.1
  unfold declOrigL
  split
  · trivial
  · split
    · trivial
    · split
      · split
        · trivial
        · split
          · next o ho => exact h.pathOK o.val (by have := hin.2 o ho; omega)
          · trivial
      · trivial
  · trivial

end Env

/-- What the origin pass establishes of term `t` with origin `o`, from the origins of the terms
before it. -/
def OLocal (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (paths : List check.Path) (origs : List check.Origin) (o : check.Origin) : program.Term S → Prop
  | .Lit _ | .Veto _ | .Op _ _ | .IsVeto _ | .EmptyList => o = .Any
  | .Param d i | .Rows d i => ∃ pd, paramDecl P d i = some pd ∧ o = declOrigL P paths pd
  | .Result d i => ∃ rd, resultDecl P d i = some rd ∧ o = resOrigL origs rd
  | .Bound b => ∃ l, lists[b.val]? = some (some l) ∧ o = outsideL origs[l.val]!
  | .Implicit _ | .And _ | .Or _ | .Fold _ _ _ _ _ => o = .Several
  | .Project r f => ProjRel P syns paths origs r f o
  | .Apply e _ args _ callees => o = .Inst ∧
      (∀ a ∈ args.val, ∃ pd, paramDecl P e a.1 = some pd ∧
        BindsRel P e args.val paths origs[a.2.val]! (declOrigL P paths pd)) ∧
      ∀ c ∈ callees.val, ∃ pd, paramDecl P e c.param = some pd ∧ calleeFitsB (declOrigL P paths pd) = true
  | .Select _ cands => ∀ c ∈ cands.val, fitsB origs[c.2.val]! o = true
  | .Choose d bs => fitsB origs[d.val]! o = true ∧ ∀ b ∈ bs.val, fitsB origs[b.2.val]! o = true
  | .ListLit ts => isAnyB o = false ∧ ∀ c ∈ ts.val, fitsB origs[c.val]! o = true
  | .Map _ _ body => o = outsideL origs[body.val]!
  | .Filter l _ _ | .Sort l _ _ _ | .Top l _ | .Find l _ _ | .First l | .Last l => o = origs[l.val]!
  | .Append l r => fitsB origs[l.val]! o = true ∧ fitsB origs[r.val]! o = true
  | .MeasLit _ _ _ own w => o = ownerOrigL own w paths
  | .Conv e _ _ b => o = if b then .Any else leafL origs[e.val]!
  | .Mop _ ts res w => match res with
    | .Plain => o = .Any
    | .Keep k => ∃ tk, ts.val[k.val]? = some tk ∧ o = leafL origs[tk.val]!
    | .Loose _ => o = .Several
    | .Fresh _ _ own => o = ownerOrigL own w paths
  | .Mfold _ _ _ body res zero => MfoldRel origs body zero o res

theorem origin_term_spec (inst : program.Scalar S) (P : program.Program S) (scopes : List check.Scope)
    (syns : Slice check.Syn) (lists : Slice (Option Usize)) (paths : Slice check.Path)
    (hE : OEnv inst P lists.val scopes syns.val paths.val) (t : Usize) (ht : t.val < P.terms.val.length)
    (origs : Slice check.Origin) (hlen : origs.val.length = t.val) (hos : ∀ o ∈ origs.val, OriginPaths P o) :
    ∃ x, check.origin_term P P.terms.val[t.val] t syns lists paths origs = ok x ∧ ∀ o, x = .Ok o →
      OLocal P syns.val lists.val paths.val origs.val o P.terms.val[t.val] ∧ OriginPaths P o := by
  have hsl : syns.val.length = P.terms.val.length := hE.terms.2.1
  have hpl : paths.val.length = P.terms.val.length := hE.paths.1
  have hkids := hE.kids t.val ht
  have htl := (hE.terms.2.2 t.val ht).2
  have hop : ∀ c : Usize, c.val < origs.val.length → OriginPaths P origs.val[c.val]! := fun c hc => by
    rw [get!_eq _ _ hc]; exact hos _ (List.getElem_mem hc)
  generalize hterm : P.terms.val[t.val] = term at hkids htl ⊢
  have hk : ∀ c : Usize, (c, none) ∈ kidsOf term → c.val < origs.val.length ∧ c.val < syns.val.length ∧
      c.val < paths.val.length ∧ c.val < t.val := fun c hc => by
    have := hkids (c, none) hc; simp only at this; omega
  have hopnd : ∀ c : Usize, (c, none) ∈ kidsOf term → OperandIn P syns.val origs.val c := fun c hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hk c hc
    refine ⟨by omega, h2, h1, fun n f u ow w hm => ?_⟩
    have hct : c.val < P.terms.val.length := by omega
    have htc := (hE.terms.2.2 c.val hct).2
    rw [List.getElem?_eq_getElem hct] at hm
    rw [Option.some.inj hm] at htc
    obtain ⟨fam, hu, -⟩ := htc
    exact ⟨fam, hu⟩
  cases term
  case Lit l => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Veto m => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Op op ts => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case IsVeto c => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case EmptyList => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Implicit g => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case And ts => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Or ts => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Fold k l b body z => exact ⟨_, rfl, fun o h => by cases h; exact ⟨rfl, trivial⟩⟩
  case Param d i =>
    obtain ⟨pd, hpd, -⟩ := htl
    obtain ⟨hd, hi, hpe⟩ := paramDecl_at hpd
    have hdk := hE.declOK (pd := pd) (List.getElem?_eq_getElem hd) (by rw [← hpe]; exact List.getElem_mem hi)
    exact ⟨.Ok (declOrigL P paths.val pd), by simp only [check.origin_term, param_origin_eq P d i paths hpd hdk.1,
      bind_ok], fun o h => by cases h; exact ⟨⟨pd, hpd, rfl⟩, hE.declPaths pd hdk.1⟩⟩
  case Rows d i =>
    obtain ⟨pd, rd, hpd, -, -⟩ := htl
    obtain ⟨hd, hi, hpe⟩ := paramDecl_at hpd
    have hdk := hE.declOK (pd := pd) (List.getElem?_eq_getElem hd) (by rw [← hpe]; exact List.getElem_mem hi)
    exact ⟨.Ok (declOrigL P paths.val pd), by simp only [check.origin_term, param_origin_eq P d i paths hpd hdk.1,
      bind_ok], fun o h => by cases h; exact ⟨⟨pd, hpd, rfl⟩, hE.declPaths pd hdk.1⟩⟩
  case Result d i =>
    obtain ⟨rd, hrd, -⟩ := htl
    refine ⟨.Ok (resOrigL origs.val rd), by simp only [check.origin_term, result_origin_eq P d i origs hrd, bind_ok],
      fun o h => ?_⟩
    cases h
    refine ⟨⟨rd, hrd, rfl⟩, ?_⟩
    unfold resOrigL
    split
    · next hb => exact outside_paths (hop rd.body hb)
    · trivial
  case Bound b =>
    obtain ⟨l, te, -, hl, hlt, -⟩ := htl
    have hl' : lists.val[b.val]? = some (some l) := hl
    exact ⟨.Ok (outsideL origs.val[l.val]!), by simp only [check.origin_term,
      bound_origin_eq b lists origs hl' (by omega), bind_ok],
      fun o h => by cases h; exact ⟨⟨l, hl', rfl⟩, outside_paths (hop l (by omega))⟩⟩
  case Project r f =>
    obtain ⟨-, ds, fty, hds, -, hfields, -⟩ := htl
    obtain ⟨hro, hrs, hrp, hrt⟩ := hk r (by simp [kidsOf])
    rw [take_get! _ _ _ hrt] at hds
    obtain ⟨x, hx, hxi⟩ := project_origin_spec P r f syns paths origs hro hrs hrp
      (fun _ => ⟨ds, by rw [← get!_eq _ _ hrs]; exact hds, fun d hd => by
        obtain ⟨dd, fld, fty', hdd, hfo, hfi, -⟩ := hfields d hd
        refine ⟨dd, fld, hdd, hfo, hfi, fun pd hpd => (hE.declOK hdd hpd).1, fun pa hpa => ?_⟩
        cases fld with
        | Param i =>
          simp only [fieldOrigL] at hpa
          split at hpa
          · next pd hpd => exact (hE.declOK hdd (List.mem_of_getElem? hpd)).2 pa hpa
          · cases hpa
        | Result i =>
          simp only [fieldOrigL] at hpa
          split at hpa
          · next rd hrd =>
            unfold resOrigL at hpa
            split at hpa
            · next hb =>
              have := outside_paths (hop rd.body hb)
              rw [hpa] at this
              exact hE.rootIn this
            · cases hpa
          · cases hpa⟩)
      (by rw [← get!_eq _ _ hrp]; exact hE.pathOK r.val (by omega))
    exact ⟨x, by simp only [check.origin_term]; exact hx, hxi⟩
  case Apply e nm args provides callees =>
    obtain ⟨dd, hdd, hargs, -, -, hcal⟩ := htl
    obtain ⟨x, hx, hxi⟩ := bind_args_spec P e (alloc.vec.Vec.deref args) paths origs
      (fun a ha => by
        obtain ⟨pd, hpd, -⟩ := hargs a (by simpa using ha)
        exact ⟨pd, by simp [paramDecl, hdd]; exact hpd, hE.declOK hdd (List.mem_of_getElem? hpd)⟩)
      (fun a ha => by
        have := hk a.2 (by simp [kidsOf]; exact Or.inl ⟨a.1, by simpa using ha⟩)
        exact ⟨this.2.2.1, this.1⟩)
    cases x with
    | Err err =>
      exact ⟨.Err err, by simp [check.origin_term, hx], fun o h => by cases h⟩
    | Ok u =>
      obtain ⟨y, hy, hyi⟩ := bind_callees_spec P e (alloc.vec.Vec.deref callees) t paths
        (fun c hc => by
          obtain ⟨fam, pd, sz, -, -, -, hpd, -⟩ := hcal c (by simpa using hc)
          exact ⟨pd, by simp [paramDecl, hdd]; exact hpd, (hE.declOK hdd (List.mem_of_getElem? hpd)).1⟩)
      cases y with
      | Err err =>
        exact ⟨.Err err, by simp [check.origin_term, hx, hy], fun o h => by cases h⟩
      | Ok u' =>
        refine ⟨.Ok .Inst, by simp [check.origin_term, hx, hy], fun o h => ?_⟩
        cases h
        exact ⟨⟨rfl, by simpa using hxi rfl, by simpa using hyi rfl⟩, trivial⟩
  case Select key cands =>
    have hc : ∀ c ∈ (alloc.vec.Vec.deref cands).val, c.2.val < origs.val.length := fun c hc =>
      (hk c.2 (by simp [kidsOf]; exact Or.inr ⟨c.1, by simpa using hc⟩)).1
    refine ⟨_, by simp only [check.origin_term, join_candidates_eq _ origs hc, bind_ok]; rfl, fun o h => ?_⟩
    cases h
    refine ⟨fun c hcm => (foldl_join_fits (fun c => origs.val[c.2.val]!) _ _).2 c (by simpa using hcm), ?_⟩
    exact foldl_join_paths _ _ _ trivial (fun c hcm => hop c.2 (hc c hcm))
  case Choose d bs =>
    obtain ⟨hdo, -, -, -⟩ := hk d (by simp [kidsOf])
    have hc : ∀ b ∈ (alloc.vec.Vec.deref bs).val, b.2.val < origs.val.length := fun b hb =>
      (hk b.2 (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩)).1
    refine ⟨_, by simp only [check.origin_term, slice_index _ _ hdo, clone_origin, bind_ok,
      join_branches_eq _ _ origs hc]; rfl, fun o h => ?_⟩
    cases h
    have hf := foldl_join_fits (fun b => origs.val[b.2.val]!) (alloc.vec.Vec.deref bs).val origs.val[d.val]
    rw [← get!_eq _ _ hdo] at hf ⊢
    refine ⟨⟨hf.1, fun b hb => hf.2 b (by simpa using hb)⟩, ?_⟩
    exact foldl_join_paths _ _ _ (hop d hdo) (fun b hb => hop b.2 (hc b hb))
  case ListLit ts =>
    have hc : ∀ c ∈ (alloc.vec.Vec.deref ts).val, c.val < origs.val.length := fun c hc =>
      (hk c (by simp [kidsOf]; simpa using hc)).1
    refine ⟨_, by simp only [check.origin_term, join_ids_eq _ origs hc, some_origin_eq, bind_ok]; rfl,
      fun o h => ?_⟩
    cases h
    have hf := foldl_join_fits (fun c => origs.val[c.val]!) (alloc.vec.Vec.deref ts).val .Any
    have hp := foldl_join_paths (P := P) (fun c => origs.val[c.val]!) (alloc.vec.Vec.deref ts).val .Any trivial
      (fun c hcm => hop c (hc c hcm))
    unfold someL
    split
    · next ha =>
      exact ⟨⟨rfl, fun c _ => by simp [fitsB, isSeveralB]⟩, trivial⟩
    · next ha =>
      exact ⟨⟨by simpa using ha, fun c hcm => hf.2 c (by simpa using hcm)⟩, hp⟩
  case Map l b body =>
    have hbo : body.val < origs.val.length := by
      have := hkids (body, some b) (by simp [kidsOf]); simp only at this; omega
    exact ⟨.Ok (outsideL origs.val[body.val]!), by simp [check.origin_term, slice_index _ _ hbo, outside_eq,
      get!_eq _ _ hbo], fun o h => by cases h; exact ⟨rfl, outside_paths (hop body hbo)⟩⟩
  case Filter l b body =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case «Sort» l b body desc =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case Top l c =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case Find l b body =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case First l =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case Last l =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    exact ⟨.Ok origs.val[l.val]!, by simp [check.origin_term, slice_index _ _ hlo, get!_eq _ _ hlo],
      fun o h => by cases h; exact ⟨rfl, hop l hlo⟩⟩
  case Append l r =>
    obtain ⟨hlo, -, -, -⟩ := hk l (by simp [kidsOf])
    obtain ⟨hro, -, -, -⟩ := hk r (by simp [kidsOf])
    refine ⟨.Ok (joinL origs.val[l.val]! origs.val[r.val]!), by simp [check.origin_term, slice_index _ _ hlo,
      slice_index _ _ hro, join_origin_eq, get!_eq _ _ hlo, get!_eq _ _ hro], fun o h => ?_⟩
    cases h
    exact ⟨⟨join_fits_left _ _, join_fits_right _ _⟩, join_paths (hop l hlo) (hop r hro)⟩
  case MeasLit n f u own w =>
    obtain ⟨fam, -, -, hown, -⟩ := htl
    have hw : own = .Term → ∃ c, w = some c ∧ c.val < paths.val.length := fun h' => by
      subst h'
      obtain ⟨c, rfl, -⟩ := hown
      exact ⟨c, rfl, (hk c (by simp [kidsOf, optKid])).2.2.1⟩
    refine ⟨.Ok (ownerOrigL own w paths.val), by simp [check.origin_term, owner_origin_eq own w paths hw],
      fun o h => ?_⟩
    cases h
    refine ⟨rfl, ?_⟩
    cases own with
    | Static => trivial
    | Frame => trivial
    | Term =>
      obtain ⟨c, rfl, hc⟩ := hw rfl
      exact hE.pathOK c.val (by omega)
  case Conv e f u b =>
    obtain ⟨fam, sz, hfu, -, -, -⟩ := htl
    obtain ⟨heo, -, -, -⟩ := hk e (by simp [kidsOf])
    obtain ⟨x, hx, hxi⟩ := conv_origin_spec P e f u b t origs hfu heo
    refine ⟨x, by simp only [check.origin_term]; exact hx, fun o h => ⟨hxi o h, ?_⟩⟩
    rw [hxi o h]
    split
    · trivial
    · exact leaf_paths (hop e heo)
  case Mop op ts res w =>
    obtain ⟨args, bases, rt, hal, -, -, -, -, hml⟩ := htl
    have hw : ∀ g u, res = .Fresh g u .Term → ∃ c, w = some c ∧ c.val < paths.val.length := fun g u h' => by
      subst h'
      obtain ⟨-, fam, -, ⟨c, rfl, -⟩, -⟩ := hml
      exact ⟨c, rfl, (hk c (by simp [kidsOf, optKid])).2.2.1⟩
    have hfr := fresh_origin_eq res w paths hw
    cases res with
    | Plain =>
      exact ⟨.Ok .Any, by simp [check.origin_term, hfr, check.mop_origin], fun o h => by
        cases h; exact ⟨rfl, trivial⟩⟩
    | Loose u =>
      exact ⟨.Ok .Several, by simp [check.origin_term, hfr, check.mop_origin], fun o h => by
        cases h; exact ⟨rfl, trivial⟩⟩
    | Fresh g u own =>
      refine ⟨.Ok (ownerOrigL own w paths.val), by simp [check.origin_term, hfr, check.mop_origin, freshOrigL],
        fun o h => ?_⟩
      cases h
      refine ⟨rfl, ?_⟩
      cases own with
      | Static => trivial
      | Frame => trivial
      | Term =>
        obtain ⟨c, rfl, hc⟩ := hw g u rfl
        exact hE.pathOK c.val (by omega)
    | Keep k =>
      obtain ⟨-, -, F, sz, hkF, -⟩ := hml
      have hk' : k.val < ts.val.length := by
        have := (List.getElem?_eq_some_iff.1 hkF).1
        simp at this; omega
      obtain ⟨x, hx, hxi⟩ := keep_origin_spec P op (alloc.vec.Vec.deref ts) k syns origs (by simpa using hk')
        (fun c hc => hopnd c (by simp [kidsOf]; exact Or.inl (by simpa using hc)))
      refine ⟨x, by simp [check.origin_term, hfr, check.mop_origin, hx], fun o h => ?_⟩
      have ho := hxi o h
      simp only [deref_val] at ho
      have htk : ts.val[k.val] ∈ ts.val := List.getElem_mem hk'
      obtain ⟨htko, -, -, -⟩ := hk ts.val[k.val] (by simp [kidsOf, htk])
      exact ⟨⟨ts.val[k.val], List.getElem?_eq_getElem hk', ho⟩, by rw [ho]; exact leaf_paths (hop _ htko)⟩
  case Mfold kd l b body res zero =>
    obtain ⟨te, f, sz, -, -, hml⟩ := htl
    have hbo : body.val < origs.val.length := by
      have := hkids (body, some b) (by simp [kidsOf]); simp only at this; omega
    have hres : (∀ g u own, res ≠ .Fresh g u own) ∧ res ≠ .Plain := by
      cases kd <;> cases res <;> simp_all [MfoldLocal, SumLocal]
    obtain ⟨x, hx, hxi⟩ := mfold_origin_spec res body zero origs hres.1 hres.2 hbo
      (fun z hz => (hk z (by simp [kidsOf, optKid, hz])).1)
    refine ⟨x, by simp only [check.origin_term]; exact hx, fun o h => ⟨hxi o h, ?_⟩⟩
    have hm := hxi o h
    cases res with
    | Keep k => rw [hm.1]; exact leaf_paths (outside_paths (hop body hbo))
    | Loose u => simp only [MfoldRel] at hm; rw [hm]; trivial
    | Plain => exact absurd rfl hres.2
    | Fresh g u own => exact absurd rfl (hres.1 g u own)

/-! ## The pass -/

theorem has_literal_unit_ok (fam : program.Family S) : ∃ b, check.has_literal_unit fam = ok b := by
  unfold check.has_literal_unit check.has_literal_unit_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, -⟩ := slice_inv (fun p => check.has_literal_unit_loop.body p.1 p.2) (alloc.vec.Vec.deref fam.units) id
    (fun _ _ => True)
    (by
      intro i st hi _
      have hi2 : i < fam.units.val.length := by simpa using hi
      cases hsc : isTermL fam.units.val[i]
      · exact ⟨true, by simp [check.has_literal_unit_loop.body, next_lt _ i hi, is_term_scale_eq, hsc], trivial⟩
      · exact ⟨st, by simp [check.has_literal_unit_loop.body, next_lt _ i hi, is_term_scale_eq, hsc], trivial⟩)
    (by intro i st hi; simp [check.has_literal_unit_loop.body, next_ge _ i hi])
    0 false trivial (Nat.zero_le _)
  exact ⟨st, hl⟩

theorem several_ok_ok (P : program.Program S) (o : check.Origin) (sy : check.Syn) (t : Usize) :
    ∃ x, check.several_ok P o sy t = ok x := by
  unfold check.several_ok
  simp only [is_several_eq, syn_family_eq, bind_ok]
  split
  · split
    · exact ⟨_, rfl⟩
    · next f _ =>
      obtain ⟨r, hr, -⟩ := family_of_spec P f t
      cases r with
      | Err e => exact ⟨.Err e, by simp [hr]⟩
      | Ok fam =>
        obtain ⟨b, hb⟩ := has_literal_unit_ok fam
        simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hb, reject_eq]
        split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- What `check.origins_of` establishes: every term's origin from those before it. -/
def OriginsOK (P : program.Program S) (syns : List check.Syn) (lists : List (Option Usize))
    (paths : List check.Path) (origs : List check.Origin) : Prop :=
  origs.length = P.terms.val.length ∧ ∀ j (h : j < P.terms.val.length),
    OLocal P syns lists paths (origs.take j) origs[j]! P.terms.val[j] ∧ OriginPaths P origs[j]!

theorem origin_step_spec (inst : program.Scalar S) (P : program.Program S) (scopes : List check.Scope)
    (syns : Slice check.Syn) (lists : Slice (Option Usize)) (paths : Slice check.Path)
    (hE : OEnv inst P lists.val scopes syns.val paths.val) (t : Usize) (ht : t.val < P.terms.val.length)
    (origs : alloc.vec.Vec check.Origin) (hlen : origs.val.length = t.val)
    (hos : ∀ o ∈ origs.val, OriginPaths P o) :
    ∃ r, check.origin_step (.Ok origs) P t syns lists paths = ok r ∧ ∀ v, r = .Ok v →
      ∃ o, v.val = origs.val ++ [o] ∧ OLocal P syns.val lists.val paths.val origs.val o P.terms.val[t.val] ∧
        OriginPaths P o := by
  unfold check.origin_step
  have hsl : syns.val.length = P.terms.val.length := hE.terms.2.1
  obtain ⟨x, hx, hxi⟩ := origin_term_spec inst P scopes syns lists paths hE t ht (alloc.vec.Vec.deref origs)
    (by simpa using hlen) (by simpa using hos)
  cases x with
  | Err e => exact ⟨.Err e, by simp [vec_index _ _ ht, hx], fun v h => by cases h⟩
  | Ok o =>
    obtain ⟨y, hy⟩ := several_ok_ok P o syns.val[t.val] t
    cases y with
    | Err e =>
      exact ⟨.Err e, by simp [vec_index _ _ ht, hx, slice_index _ _ (show t.val < syns.val.length by omega), hy],
        fun v h => by cases h⟩
    | Ok u =>
      obtain ⟨z, hz, hzi⟩ := push_checked_spec origs o t
      refine ⟨z, by simp [vec_index _ _ ht, hx, slice_index _ _ (show t.val < syns.val.length by omega), hy, hz],
        fun v h => ⟨o, hzi v h, ?_⟩⟩
      have := hxi o rfl
      simpa using this

@[simp] theorem origin_step_err (P : program.Program S) (e : check.Rejection) (t : Usize) (syns : Slice check.Syn)
    (lists : Slice (Option Usize)) (paths : Slice check.Path) :
    check.origin_step (.Err e) P t syns lists paths = ok (.Err e) := by
  simp [check.origin_step]

theorem origins_of_spec (inst : program.Scalar S) (P : program.Program S) (scopes : List check.Scope)
    (syns : Slice check.Syn) (lists : Slice (Option Usize)) (paths : Slice check.Path)
    (hE : OEnv inst P lists.val scopes syns.val paths.val) :
    ∃ r, check.origins_of P syns lists paths = ok r ∧ ∀ v, r = .Ok v →
      OriginsOK P syns.val lists.val paths.val v.val := by
  unfold check.origins_of check.origins_of_loop
  obtain ⟨r, hl', hr⟩ := index_result (fun p => check.origins_of_loop.body P syns lists paths p.1 p.2)
    P.terms.val.length id
    (fun i (st : alloc.vec.Vec check.Origin) => st.val.length = i ∧
      ∀ j (h : j < i) (h' : j < P.terms.val.length),
        OLocal P syns.val lists.val paths.val (st.val.take j) st.val[j]! P.terms.val[j] ∧ OriginPaths P st.val[j]!)
    (by
      intro i origs hi ⟨h1, h2⟩
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      have hos : ∀ o ∈ origs.val, OriginPaths P o := fun o ho => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
        have := (h2 k (by omega) (by omega)).2
        rwa [get!_eq _ _ hk] at this
      obtain ⟨y, hy, hyi⟩ := origin_step_spec inst P scopes syns lists paths hE i hi origs h1 hos
      refine ⟨y, j, by simp [check.origins_of_loop.body, hi', hy, hj], hjv, fun v h => ?_⟩
      obtain ⟨o, hv, ho1, ho2⟩ := hyi v h
      refine ⟨by rw [hv]; simp [h1], fun k hk hk' => ?_⟩
      by_cases hlt : k < i.val
      · rw [hv, take_append_get origs.val o k (by omega), get_append_lt origs.val o k (by omega)]
        exact h2 k hlt hk'
      · have hke : k = i.val := by omega
        subst hke
        rw [hv, take_len_append _ _ _ h1, get_len_append _ _ _ h1]
        exact ⟨ho1, ho2⟩)
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.terms := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.terms.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.origins_of_loop.body, hi', hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i < alloc.vec.Vec.len P.terms) := by simp; omega
      simp [check.origins_of_loop.body, this])
    (alloc.vec.Vec.new _) ⟨by simp, fun j h => by omega⟩
  exact ⟨r, hl', fun v h => by obtain ⟨h1, h2⟩ := hr v h; exact ⟨h1, fun j hj => h2 j hj hj⟩⟩

/-- What `check.origin_defs` establishes of a parameter: its origin term is a path from a member,
and its default has its declared origin. -/
def ParamOrigOK (P : program.Program S) (paths : List check.Path) (origs : List check.Origin)
    (pd : program.ParamDecl) : Prop :=
  (∀ o, pd.origin = some o → isMemberRoot paths[o.val]!.root = true) ∧
    ∀ a, pd.default = some a → fitsB origs[a.val]! (declOrigL P paths pd) = true

theorem origin_param_spec (P : program.Program S) (d i : Usize) (paths : Slice check.Path)
    (origs : Slice check.Origin) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].params.val.length)
    (hdi : DeclIn P paths.val.length P.defs.val[d.val].params.val[i.val])
    (ha : ∀ a, P.defs.val[d.val].params.val[i.val].default = some a → a.val < origs.val.length) :
    ∃ r, check.origin_param P d i paths origs = ok r ∧
      (r = .Ok () → ParamOrigOK P paths.val origs.val P.defs.val[d.val].params.val[i.val]) := by
  unfold check.origin_param
  simp only [vec_index _ _ hd, vec_index _ _ hi, bind_ok]
  generalize hpd : P.defs.val[d.val].params.val[i.val] = pd at hdi ha ⊢
  cases hdf : pd.default with
  | none =>
    cases ho : pd.origin with
    | none => exact ⟨_, rfl, fun _ => ⟨fun o h => (by rw [ho] at h; cases h), fun a h => by rw [hdf] at h; cases h⟩⟩
    | some o =>
      have hol := hdi.2 o ho
      cases hm : isMemberRoot paths.val[o.val].root with
      | false => exact ⟨_, by simp [slice_index _ _ hol, is_member_root_eq, hm]; rfl, fun h => by cases h⟩
      | true =>
        exact ⟨.Ok (), by simp [slice_index _ _ hol, is_member_root_eq, hm], fun _ =>
          ⟨fun o' h => (by rw [ho] at h; cases h; rw [get!_eq _ _ hol]; exact hm), fun a h => by rw [hdf] at h; cases h⟩⟩
  | some a =>
    have hal := ha a hdf
    cases hf : fitsB origs.val[a.val] (declOrigL P paths.val pd) with
    | false =>
      cases ho : pd.origin with
      | none =>
        exact ⟨_, by simp [slice_index _ _ hal, decl_origin_eq P pd paths hdi, fits_origin_eq, hf]; rfl,
          fun h => by cases h⟩
      | some o =>
        have hol := hdi.2 o ho
        cases hm : isMemberRoot paths.val[o.val].root with
        | false => exact ⟨_, by simp [slice_index _ _ hol, is_member_root_eq, hm]; rfl, fun h => by cases h⟩
        | true =>
          exact ⟨_, by simp [slice_index _ _ hol, is_member_root_eq, hm, slice_index _ _ hal,
            decl_origin_eq P pd paths hdi, fits_origin_eq, hf]; rfl, fun h => by cases h⟩
    | true =>
      cases ho : pd.origin with
      | none =>
        exact ⟨.Ok (), by simp [slice_index _ _ hal, decl_origin_eq P pd paths hdi, fits_origin_eq, hf],
          fun _ => ⟨fun o h => (by rw [ho] at h; cases h), fun a' h => by rw [hdf] at h; cases h; rw [get!_eq _ _ hal]; exact hf⟩⟩
      | some o =>
        have hol := hdi.2 o ho
        cases hm : isMemberRoot paths.val[o.val].root with
        | false => exact ⟨_, by simp [slice_index _ _ hol, is_member_root_eq, hm]; rfl, fun h => by cases h⟩
        | true =>
          exact ⟨.Ok (), by simp [slice_index _ _ hol, is_member_root_eq, hm, slice_index _ _ hal,
            decl_origin_eq P pd paths hdi, fits_origin_eq, hf], fun _ =>
            ⟨fun o' h => (by rw [ho] at h; cases h; rw [get!_eq _ _ hol]; exact hm),
              fun a' h => by rw [hdf] at h; cases h; rw [get!_eq _ _ hal]; exact hf⟩⟩

theorem origin_params_spec (P : program.Program S) (d : Usize) (paths : Slice check.Path)
    (origs : Slice check.Origin) (hd : d.val < P.defs.val.length)
    (hdi : ∀ pd ∈ P.defs.val[d.val].params.val, DeclIn P paths.val.length pd ∧
      ∀ a, pd.default = some a → a.val < origs.val.length) :
    ∃ r, check.origin_params P d paths origs = ok r ∧ (r = .Ok () →
      ∀ pd ∈ P.defs.val[d.val].params.val, ParamOrigOK P paths.val origs.val pd) := by
  unfold check.origin_params check.origin_params_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.origin_params_loop.body P d paths origs p.1 p.2)
    P.defs.val[d.val].params.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val[d.val].params.val.length),
      ParamOrigOK P paths.val origs.val P.defs.val[d.val].params.val[k])
    (by
      intro i u hi h1
      have hi' : i < alloc.vec.Vec.len P.defs.val[d.val].params := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val[d.val].params.val.length hi (by scalar_tac)
      obtain ⟨hdi1, hdi2⟩ := hdi _ (List.getElem_mem hi)
      obtain ⟨r, hr, hri⟩ := origin_param_spec P d i paths origs hd hi hdi1 hdi2
      refine ⟨r, j, by simp [check.origin_params_loop.body, vec_index _ _ hd, hi, hr, hj], hjv,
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
      exact ⟨e, j, by simp [check.origin_params_loop.body, vec_index _ _ hd, hi, hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i.val < P.defs.val[d.val].params.val.length) := by omega
      simp [check.origin_params_loop.body, vec_index _ _ hd, this])
    () (fun k hk => by omega)
  refine ⟨r, hl, fun h pd hpd => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpd
  exact hr () h k hk hk

theorem origin_defs_spec (P : program.Program S) (paths : Slice check.Path) (origs : Slice check.Origin)
    (hdi : ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∀ pd ∈ dd.params.val, DeclIn P paths.val.length pd ∧
      ∀ a, pd.default = some a → a.val < origs.val.length) :
    ∃ r, check.origin_defs P paths origs = ok r ∧ (r = .Ok () →
      ∀ (d : Usize) dd, P.defs.val[d.val]? = some dd → ∀ pd ∈ dd.params.val, ParamOrigOK P paths.val origs.val pd) := by
  unfold check.origin_defs check.origin_defs_loop
  obtain ⟨r, hl, hr⟩ := index_result (fun p => check.origin_defs_loop.body P paths origs p.1 p.2)
    P.defs.val.length id
    (fun i _ => ∀ k (hk' : k < i) (hk : k < P.defs.val.length),
      ∀ pd ∈ P.defs.val[k].params.val, ParamOrigOK P paths.val origs.val pd)
    (by
      intro i u hi h1
      have hi' : i < alloc.vec.Vec.len P.defs := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hri⟩ := origin_params_spec P i paths origs hi
        (hdi i _ (List.getElem?_eq_getElem hi))
      refine ⟨r, j, by simp [check.origin_defs_loop.body, hi', hr, hj], hjv, fun u' h k hk' hk => ?_⟩
      by_cases hki : k < i.val
      · exact h1 k hki hk
      · have hke : k = i.val := by omega
        subst hke
        exact hri (by rw [h]))
    (by
      intro i e hi
      have hi' : i < alloc.vec.Vec.len P.defs := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i P.defs.val.length hi (by scalar_tac)
      exact ⟨e, j, by simp [check.origin_defs_loop.body, hi', hj], hjv⟩)
    (by
      intro i st hi
      have : ¬ (i < alloc.vec.Vec.len P.defs) := by simp; omega
      simp [check.origin_defs_loop.body, this])
    () (fun k hk => by omega)
  refine ⟨r, hl, fun h d dd hdd pd hpd => ?_⟩
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hdd
  exact hr () h d.val hk hk pd hpd

end LemmaVerified
