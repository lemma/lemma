import LemmaVerified.Checker
import LemmaCore.Origin

/-!
# Proof 2: an accepted program's origins are judged (`LemmaCore.OrigOK`)

The origin pass gives every term an origin (`check.Origin`). Its meaning in the model is an
origin type (`oshape`): the origin of a measure, under the list constructors of the term's
type, or the definitions of an instance type (`check.Origin.Inst`); a term of every origin
(`check.Origin.Any`) is judged at every origin type. `og_terms` shows that every term is judged
(`LemmaCore.Og`) at the meaning of its origin, under the assignment `oassignL` of the declared
origins of the parameters and the origins of the result bodies, and `check_origins` that an
accepted program satisfies `LemmaCore.OrigOK` under it, so origin soundness
(`LemmaCore.origin_soundness`) holds for every program the checker accepts.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-! ## The meaning of an origin -/

/-- The model's term of a path's base: the member it reads for a parameter or a result, the
implicit parameter or the element binder, each the same term wherever its node is
(`check.same_root`), else the base term. -/
def rootTerm (P : program.Program S) (pa : check.Path) : LemmaCore.Term S :=
  match pa.root with
  | .ParamOf d i => .param d.val i.val
  | .ResultOf d i => .result d.val i.val
  | .ImplicitOf g => .implicit g.val
  | .BoundOf b => .bound b.val
  | .Other => absTerm P pa.base

/-- A path as the model's term: its base, then its fields. -/
def absPath (P : program.Program S) (pa : check.Path) : LemmaCore.Term S :=
  pa.fields.val.foldl (fun tm f => .project tm (nameOf P f)) (rootTerm P pa)

def absSizer (P : program.Program S) : check.Sizer → LemmaCore.Pi S
  | .Frame => .self
  | .Path pa => .term (absPath P pa)

/-- The origin type of an instance type: its definitions, under its list constructors. -/
def instShape : LTy → LemmaCore.OTy S
  | .list t => .list (instShape t)
  | .inst es => .inst es
  | _ => .leaf .several

/-- The origin type of a measure type of origin `o`: `o`, under its list constructors. -/
def leafShape (o : LemmaCore.Orig S) : LTy → LemmaCore.OTy S
  | .list t => .list (leafShape o t)
  | _ => .leaf o

/-- The origin type a term of type `ty` and origin `o` has: no claim for `several` whose values
may keep owners. -/
def oshape (P : program.Program S) : check.Origin → LTy → LemmaCore.OTy S
  | .Any, _ => .top
  | .Several, _ => .top
  | .Inst, ty => instShape ty
  | .Static, ty => leafShape .dot ty
  | .One s, ty => leafShape (.one (absSizer P s)) ty
  | .Loose, ty => leafShape .several ty

/-- The origin types of a term of origin `o` and type `ty`: every one for a term of every origin. -/
def OSem (P : program.Program S) (o : check.Origin) (ty : LTy) (ot : LemmaCore.OTy S) : Prop :=
  o = .Any ∨ ot = oshape P o ty

/-- The declared origins of parameters and the origins of result bodies. -/
def oassignL (P : program.Program S) (paths : List check.Path) (origs : List check.Origin) :
    LemmaCore.OAssign S where
  par d i := match P.defs.val[d]? with
    | some dd => match dd.params.val[i]? with
      | some pd => oshape P (declOrigL P paths pd) (absTy pd.ty)
      | none => .top
    | none => .top
  res d i := match P.defs.val[d]? with
    | some dd => match dd.results.val[i]? with
      | some rd => oshape P (outsideL origs[rd.body.val]!) (absTy rd.ty)
      | none => .top
    | none => .top

/-- The origin assignment of an accepted program. -/
def oassign (P : program.Program S) (c : check.Checked) : LemmaCore.OAssign S :=
  oassignL P c.paths.val c.origins.val

theorem oassign_par (P : program.Program S) (paths : List check.Path) (origs : List check.Origin)
    {d i : Usize} {pd : program.ParamDecl} (h : paramDecl P d i = some pd) :
    (oassignL P paths origs).par d.val i.val = oshape P (declOrigL P paths pd) (absTy pd.ty) := by
  unfold paramDecl at h
  simp only [oassignL]
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at h; cases h
  | some dd => rw [hd] at h; simp only [Option.bind_some] at h; simp [h]

theorem oassign_res (P : program.Program S) (paths : List check.Path) (origs : List check.Origin)
    {d i : Usize} {rd : program.ResultDecl} (h : resultDecl P d i = some rd) :
    (oassignL P paths origs).res d.val i.val = oshape P (outsideL origs[rd.body.val]!) (absTy rd.ty) := by
  unfold resultDecl at h
  simp only [oassignL]
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at h; cases h
  | some dd => rw [hd] at h; simp only [Option.bind_some] at h; simp [h]

/-! ## Terms at any fuel -/

theorem absNode_congr (P : program.Program S) (f g : Usize → LemmaCore.Term S) (tm : program.Term S)
    (h : ∀ k ∈ kidsOf tm, f k.1 = g k.1) : absNode P f tm = absNode P g tm := by
  cases tm
  case Project r fl => simp [absNode, h (r, none) (by simp [kidsOf])]
  case Apply d nm args provides callees =>
    simp only [absNode, LemmaCore.Term.apply.injEq, true_and]
    refine ⟨?_, ?_⟩
    · congr 1
      exact List.map_congr_left (fun a ha => by
        rw [h (a.2, none) (by simp [kidsOf]; exact Or.inl ⟨a.1, ha⟩)])
    · exact List.map_congr_left (fun a ha => by
        rw [h (a.2, none) (by simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩)])
  case Select key cands =>
    simp only [absNode, LemmaCore.Term.select.injEq]
    refine ⟨h (key, none) (by simp [kidsOf]), List.map_congr_left (fun c hc => by
      rw [h (c.2, none) (by simp [kidsOf]; exact Or.inr ⟨c.1, hc⟩)])⟩
  case Op o ts =>
    simp only [absNode, LemmaCore.Term.op.injEq, true_and]
    exact List.map_congr_left (fun c hc => h (c, none) (by simp [kidsOf]; exact hc))
  case And ts =>
    simp only [absNode, LemmaCore.Term.and.injEq]
    exact List.map_congr_left (fun c hc => h (c, none) (by simp [kidsOf]; exact hc))
  case Or ts =>
    simp only [absNode, LemmaCore.Term.or.injEq]
    exact List.map_congr_left (fun c hc => h (c, none) (by simp [kidsOf]; exact hc))
  case Choose d bs =>
    simp only [absNode, LemmaCore.Term.choose.injEq]
    refine ⟨h (d, none) (by simp [kidsOf]), List.map_congr_left (fun b hb => ?_)⟩
    rw [h (b.1, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb, by simp⟩),
      h (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb, by simp⟩)]
  case IsVeto c => simp [absNode, h (c, none) (by simp [kidsOf])]
  case ListLit ts =>
    simp only [absNode, LemmaCore.Term.listLit.injEq]
    exact List.map_congr_left (fun c hc => h (c, none) (by simp [kidsOf]; exact hc))
  case Map l b body =>
    simp [absNode, h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf])]
  case Fold k l b body z =>
    simp [absNode, h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf])]
  case Filter l b body =>
    simp [absNode, h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf])]
  case First c => simp [absNode, h (c, none) (by simp [kidsOf])]
  case Last c => simp [absNode, h (c, none) (by simp [kidsOf])]
  case «Sort» l b body desc =>
    simp [absNode, h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf])]
  case Top l c => simp [absNode, h (l, none) (by simp [kidsOf]), h (c, none) (by simp [kidsOf])]
  case Find l b body =>
    simp [absNode, h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf])]
  case Append l r => simp [absNode, h (l, none) (by simp [kidsOf]), h (r, none) (by simp [kidsOf])]
  case MeasLit n F u o w =>
    cases w with
    | none => rfl
    | some c => simp [absNode, h (c, none) (by simp [kidsOf, optKid])]
  case Conv e F u b => simp [absNode, h (e, none) (by simp [kidsOf])]
  case Mop o ts r w =>
    simp only [absNode, LemmaCore.Term.mop.injEq, true_and]
    refine ⟨List.map_congr_left (fun c hc => h (c, none) (by simp [kidsOf]; exact Or.inl hc)), ?_⟩
    cases w with
    | none => rfl
    | some c => simp [h (c, none) (by simp [kidsOf, optKid])]
  case Mfold k l b body r z =>
    simp only [absNode, LemmaCore.Term.mfold.injEq, true_and]
    refine ⟨h (l, none) (by simp [kidsOf]), h (body, some b) (by simp [kidsOf]), ?_⟩
    cases z with
    | none => rfl
    | some c => simp [h (c, none) (by simp [kidsOf, optKid])]
  all_goals rfl

theorem absT_fuel (P : program.Program S)
    (hkids : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j) :
    ∀ (i : Usize), i.val < P.terms.val.length → ∀ m n, i.val < m → i.val < n → absT P m i = absT P n i := by
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
  intro hi m n hm hn
  subst ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [absT_succ P m' i hi, absT_succ P n' i hi]
  refine absNode_congr P _ _ _ (fun k hk => ?_)
  have hlt := hkids i.val hi k hk
  exact ih k.1.val hlt k.1 rfl (by omega) m' n' (by omega) (by omega)

theorem absT_term (P : program.Program S)
    (hkids : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j)
    (i : Usize) (hi : i.val < P.terms.val.length) (m : Nat) (hm : i.val < m) : absT P m i = absTerm P i :=
  absT_fuel P hkids i hi m _ hm hi

/-! ## Paths -/

theorem foldl_project_append (P : program.Program S) (l₁ l₂ : List Usize) (t : LemmaCore.Term S) :
    (l₁ ++ l₂).foldl (fun tm f => .project tm (nameOf P f)) t =
      l₂.foldl (fun tm f => .project tm (nameOf P f)) (l₁.foldl (fun tm f => .project tm (nameOf P f)) t) :=
  List.foldl_append

/-- A term of the program, unfolded once. -/
theorem absTerm_node (P : program.Program S) (j : Usize) (hj : j.val < P.terms.val.length) :
    absTerm P j = absNode P (absT P (P.terms.val.length - 1)) P.terms.val[j.val] := by
  unfold absTerm
  obtain ⟨n, hn⟩ : ∃ n, P.terms.val.length = n + 1 := ⟨P.terms.val.length - 1, by omega⟩
  rw [hn, absT_succ P n j hj]
  simp

theorem absPath_eq (P : program.Program S) (paths : List check.Path) (hp : PathsL P paths)
    (hkids : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j) :
    ∀ (j : Usize), j.val < P.terms.val.length → absPath P paths[j.val]! = absTerm P j := by
  intro j
  obtain ⟨t, ht⟩ : ∃ t, j.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing j with
  | _ t ih =>
  intro hj
  subst ht
  have hs := hp.2 j.val hj
  have hnode := absTerm_node P j hj
  generalize hterm : P.terms.val[j.val] = tm at hs hnode
  cases tm
  case Project r f =>
    have hr := hkids j.val hj (r, none) (by rw [hterm]; simp [kidsOf])
    simp only at hr
    obtain ⟨h1, h2, h3⟩ := hs
    rw [take_get! _ _ _ hr] at h1 h2 h3
    have hrt : rootTerm P paths[j.val]! = rootTerm P paths[r.val]! := by
      unfold rootTerm; rw [h1, h2]
    unfold absPath
    rw [h3, hrt, foldl_project_append, hnode]
    simp only [List.foldl_cons, List.foldl_nil, absNode]
    have := ih r.val hr r rfl (by omega)
    unfold absPath at this
    rw [this, absT_term P hkids r (by omega) _ (by omega)]
  all_goals
    obtain ⟨h1, h2, h3⟩ := hs
    have hb : paths[j.val]!.base = j := (usize_eq_iff _ _).2 h1
    unfold absPath rootTerm
    rw [h3, List.foldl_nil, h2]
    simp only [rootL]
    first
      | rw [hb]
      | rw [hnode]; rfl

/-- A path from a member of the program is a path of the model (`LemmaCore.Path`). -/
theorem path_foldl (P : program.Program S) (fs : List Usize) :
    ∀ t : LemmaCore.Term S, LemmaCore.Path t → LemmaCore.Path (fs.foldl (fun tm f => .project tm (nameOf P f)) t) := by
  induction fs with
  | nil => intro t h; exact h
  | cons f fs ih => intro t h; exact ih _ (.project _ h)

theorem absPath_local (P : program.Program S) {pa : check.Path}
    (hm : isMemberRoot pa.root = true) : LemmaCore.Path (absPath P pa) := by
  refine path_foldl P _ _ ?_
  unfold rootTerm
  revert hm
  cases pa.root with
  | ParamOf d i => intro _; exact .param _ _
  | ResultOf d i => intro _; exact .result _ _
  | ImplicitOf _ => intro hm; simp [isMemberRoot] at hm
  | BoundOf _ => intro hm; simp [isMemberRoot] at hm
  | Other => intro hm; simp [isMemberRoot] at hm

/-! ## Origin types -/

theorem isInstB_iff (o : check.Origin) : isInstB o = true ↔ o = .Inst := by
  cases o <;> simp [isInstB]

theorem oshape_list (P : program.Program S) {o : check.Origin} (h1 : isAnyB o = false)
    (h2 : isOwnedB o = false) (t : LTy) : oshape P o (.list t) = .list (oshape P o t) := by
  cases o <;> simp_all [isAnyB, isOwnedB, oshape, instShape, leafShape]

theorem elemOf_oshape (P : program.Program S) {o : check.Origin} (h1 : isAnyB o = false) (t : LTy) :
    LemmaCore.ElemOf (oshape P o (.list t)) (oshape P o t) := by
  cases hs : isOwnedB o
  · rw [oshape_list P h1 hs]; rfl
  · cases o <;> simp_all [isOwnedB, oshape, LemmaCore.ElemOf]

theorem leafShape_local {o : LemmaCore.Orig S} (h : o.Local) : ∀ ty : LTy, (leafShape o ty).Local
  | .list t => leafShape_local h t
  | .bool => h
  | .scalar _ => h
  | .inst _ => h
  | .measure _ _ => h
  | .mrange _ _ => h

theorem instShape_local : ∀ ty : LTy, (instShape ty : LemmaCore.OTy S).Local
  | .list t => instShape_local t
  | .bool => trivial
  | .scalar _ => trivial
  | .inst _ => trivial
  | .measure _ _ => trivial
  | .mrange _ _ => trivial

theorem oshape_outside_local (P : program.Program S) {o : check.Origin} (h : OriginPaths P o) (ty : LTy) :
    (oshape P (outsideL o) ty).Local := by
  cases o with
  | One s =>
    cases s with
    | Frame => exact leafShape_local (o := .one .self) trivial ty
    | Path pa =>
      simp only [outsideL]
      split
      · next hm => exact leafShape_local (o := .one (.term (absPath P pa))) (absPath_local P hm) ty
      · trivial
  | Inst => exact instShape_local ty
  | Static => exact leafShape_local (o := .dot) trivial ty
  | Any => exact leafShape_local (o := .several) trivial ty
  | Loose => exact leafShape_local (o := .several) trivial ty
  | _ => trivial

theorem oshape_same (P : program.Program S) {a b : check.Origin} (h : sameB a b = true) (ty : LTy) :
    oshape P a ty = oshape P b ty := by
  cases a <;> cases b <;> simp_all [sameB]
  rename_i x y
  cases x <;> cases y <;> simp_all [sameSizerB, samePathB, oshape, absSizer]
  rename_i x y
  have hr : rootTerm P x = rootTerm P y := by
    have h1 := h.1
    unfold sameRootB at h1
    unfold rootTerm
    revert h1
    cases x.root <;> cases y.root <;> simp <;> intros <;> simp_all
  unfold absPath
  rw [hr, h.2]

section Og

variable {P : program.Program S} {A : LemmaCore.OAssign S} {d : Nat} {Δ : List (Nat × LemmaCore.OTy S)}
  {tm : LemmaCore.Term S}

/-- `n` list constructors around the origin type of an element (`LemmaCore.listOT`). -/
def listN : Nat → LemmaCore.OTy S → LemmaCore.OTy S
  | 0, x => x
  | n + 1, x => LemmaCore.listOT (listN n x)

theorem implOT_wrap (Q : LemmaCore.Program S program.ScalarKind) (b : LTy) :
    ∀ n, LemmaCore.implOT Q (wrap n b) = listN n (LemmaCore.implOT Q b)
  | 0 => rfl
  | n + 1 => by simp only [wrap, LemmaCore.implOT, listN, implOT_wrap Q b n]

theorem listN_top : ∀ n, (listN n .top : LemmaCore.OTy S) = .top
  | 0 => rfl
  | n + 1 => by simp only [listN, listN_top n]; rfl

theorem listN_leaf (o : LemmaCore.Orig S) {b : LTy} (hb : ∀ t, b ≠ .list t) :
    ∀ n, listN n (.leaf o) = leafShape o (wrap n b)
  | 0 => by cases b with
    | list t => exact absurd rfl (hb t)
    | _ => rfl
  | n + 1 => by
    simp only [listN, wrap, leafShape, listN_leaf o hb n]
    cases n with
    | zero => cases b with
      | list t => exact absurd rfl (hb t)
      | _ => rfl
    | succ k => rfl

theorem listN_inst (es : List Nat) : ∀ n, (listN n (.inst es) : LemmaCore.OTy S) = instShape (wrap n (.inst es))
  | 0 => rfl
  | n + 1 => by
    simp only [listN, wrap, instShape, listN_inst es n]
    cases n with
    | zero => rfl
    | succ k => rfl

/-- The origin type of implicit `g` of type `ty` (`LemmaCore.impOT`), and what a binding of it
needs: the definitions of an instance type, no owner for a measure, or no claim. -/
theorem impOT_of (P : program.Program S) {g : Usize} {ig : program.Implicit}
    (hig : P.implicits.val[g.val]? = some ig) :
    LemmaCore.impOT (absProgram P) g.val = (oshape P (implOrigL P g) (absTy ig.ty) : LemmaCore.OTy S) := by
  have himp : LemmaCore.impOT (absProgram P) g.val =
      (LemmaCore.implOT (absProgram P) (absTy ig.ty) : LemmaCore.OTy S) := by
    simp [LemmaCore.impOT, absProgram, List.getElem?_map, hig]
  rw [himp]
  unfold implOrigL
  rw [hig]
  simp only
  unfold absTy
  rw [implOT_wrap]
  cases hb : ig.ty.base with
  | Inst ds => simp only [oshape, absBase, LemmaCore.implOT]; exact listN_inst _ _
  | Bool => simp only [oshape, absBase, LemmaCore.implOT]; exact listN_top _
  | Scalar k => simp only [oshape, absBase, LemmaCore.implOT]; exact listN_top _
  | Measure f sz =>
    simp only [absBase, LemmaCore.implOT]
    cases hf : P.families.val[f.val]? with
    | none =>
      simp only [absProgram, List.getElem?_map, hf, Option.map_none, oshape]
      exact listN_top _
    | some fam =>
      simp only [absProgram, List.getElem?_map, hf, Option.map_some, absFamily_static]
      cases staticL fam with
      | true => exact listN_leaf _ (fun t h => by cases h) _
      | false => exact listN_leaf _ (fun t h => by cases h) _

theorem implOrig_not_any (P : program.Program S) (g : Usize) : isAnyB (implOrigL P g) = false := by
  unfold implOrigL
  repeat' split
  all_goals rfl

theorem osem_same {a b : check.Origin} {ty : LTy} {ot : LemmaCore.OTy S} (h : sameB a b = true)
    (hb : OSem P b ty ot) : OSem P a ty ot := by
  rcases hb with hb | hb
  · subst hb; exact Or.inl (sameB_any h)
  · exact Or.inr (by rw [hb]; exact (oshape_same P h ty).symm)

theorem og_top_of {a : check.Origin} {ty : LTy}
    (h : ∀ ot, OSem P a ty ot → LemmaCore.Og (absProgram P) A d Δ tm ot) :
    LemmaCore.Og (absProgram P) A d Δ tm .top :=
  .weak (h _ (Or.inr rfl)) (.top _) (fun _ h => by cases h)

theorem leafShape_dotSeveral : ∀ ty : LTy,
    LemmaCore.OWeak (leafShape (.dot : LemmaCore.Orig S) ty) (leafShape .several ty)
  | .list t => .list (leafShape_dotSeveral t)
  | .bool => .dotSeveral
  | .scalar _ => .dotSeveral
  | .inst _ => .dotSeveral
  | .measure _ _ => .dotSeveral
  | .mrange _ _ => .dotSeveral

/-- A term of origin `a` that fits `b` is judged at the meaning of `b`, when it is not a kept term
weakened from `·` to loose `several` (`LemmaCore.Og.weak`). -/
theorem og_fits {a b : check.Origin} {ty : LTy} (hf : fitsB a b = true)
    (hk : b = .Loose → a = .Static → ¬ LemmaCore.IsKept tm)
    (h : ∀ ot, OSem P a ty ot → LemmaCore.Og (absProgram P) A d Δ tm ot) :
    ∀ ot, OSem P b ty ot → LemmaCore.Og (absProgram P) A d Δ tm ot := by
  intro ot hot
  unfold fitsB at hf
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ((ha | hb) | ⟨hl, hu⟩) | hs
  · rw [isAnyB_iff] at ha; exact h ot (Or.inl ha)
  · cases b <;> simp [isOwnedB] at hb
    rcases hot with hot | hot
    · cases hot
    · rw [hot]; exact og_top_of h
  · cases b <;> simp [isLooseB] at hl
    rcases hot with hot | hot
    · cases hot
    · rw [hot]
      cases a <;> simp [isUnownedB] at hu
      · exact .weak (h _ (Or.inr rfl)) (leafShape_dotSeveral ty) (fun hkt _ => hk rfl rfl hkt)
      · exact h _ (Or.inr rfl)
  · rcases hot with hot | hot
    · subst hot; exact h ot (Or.inl (sameB_any hs))
    · exact h ot (Or.inr (by rw [hot]; exact (oshape_same P hs ty).symm))

/-- A term of origin `a` that fits `b` is judged at an origin type that weakens to the meaning
of `b`: what a join and a binding of an implicit take (`LemmaCore.Og.select`, `OrigOK.globals`). -/
theorem og_fitsW {a b : check.Origin} {ty : LTy} (hf : fitsB a b = true)
    (h : ∀ ot, OSem P a ty ot → LemmaCore.Og (absProgram P) A d Δ tm ot) :
    ∀ ot, OSem P b ty ot → ∃ a', LemmaCore.Og (absProgram P) A d Δ tm a' ∧ LemmaCore.OWeak a' ot := by
  intro ot hot
  by_cases hsl : b = .Loose ∧ a = .Static
  · obtain ⟨rfl, rfl⟩ := hsl
    rcases hot with hot | hot
    · cases hot
    · rw [hot]
      exact ⟨_, h _ (Or.inr rfl), leafShape_dotSeveral ty⟩
  · exact ⟨ot, og_fits hf (fun hb ha => absurd ⟨hb, ha⟩ hsl) h ot hot, .refl _⟩

/-- Operands judged at origin types that weaken to `ot` give one origin type per operand. -/
theorem join_witness {ts : List (LemmaCore.Term S)} {ot : LemmaCore.OTy S}
    (h : ∀ t ∈ ts, ∃ a, LemmaCore.Og (absProgram P) A d Δ t a ∧ LemmaCore.OWeak a ot) :
    ∃ oc : LemmaCore.Term S → LemmaCore.OTy S, (∀ t ∈ ts, LemmaCore.Og (absProgram P) A d Δ t (oc t)) ∧
      ∀ t ∈ ts, LemmaCore.OWeak (oc t) ot := by
  classical
  refine ⟨fun t => if hx : ∃ a, LemmaCore.Og (absProgram P) A d Δ t a ∧ LemmaCore.OWeak a ot
    then Classical.choose hx else .top, fun t ht => ?_, fun t ht => ?_⟩
  · have hx := h t ht
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact (Classical.choose_spec hx).1
  · have hx := h t ht
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact (Classical.choose_spec hx).2

theorem outside_static_loose (o : check.Origin) (hb : outsideL o = .Loose) (ha : o = .Static) : False := by
  subst ha; simp [outsideL] at hb

theorem leaf_static_loose (o : check.Origin) (hb : leafL o = .Loose) (ha : o = .Static) : False := by
  subst ha; simp [leafL] at hb

theorem leaf_outside_static_loose (o : check.Origin) (hb : leafL (outsideL o) = .Loose) (ha : o = .Static) :
    False := by
  subst ha; simp [leafL, outsideL] at hb

end Og

/-! ## Lifting and binding -/

section Lift

variable {P : program.Program S}

theorem lift_leafShape {r : LemmaCore.Term S} {d : Nat} {a b : LemmaCore.Orig S}
    (h : LemmaCore.Lift (absProgram P) r d (.leaf a) (.leaf b)) :
    ∀ ty : LTy, LemmaCore.Lift (absProgram P) r d (leafShape a ty) (leafShape b ty)
  | .list t => .list (lift_leafShape h t)
  | .bool => h
  | .scalar _ => h
  | .inst _ => h
  | .measure _ _ => h
  | .mrange _ _ => h

theorem lift_instShape (r : LemmaCore.Term S) (d : Nat) :
    ∀ ty : LTy, LemmaCore.Lift (absProgram P) r d (instShape ty) (instShape ty)
  | .list t => .list (lift_instShape r d t)
  | .inst es => .inst es
  | .bool => .several
  | .scalar _ => .several
  | .measure _ _ => .several
  | .mrange _ _ => .several

theorem liftP_foldl {r : LemmaCore.Term S} {d : Nat} (fs : List Usize) :
    ∀ a b, LemmaCore.LiftP (absProgram P) r d a b →
      LemmaCore.LiftP (absProgram P) r d (fs.foldl (fun tm f => .project tm (nameOf P f)) a)
        (fs.foldl (fun tm f => .project tm (nameOf P f)) b) := by
  induction fs with
  | nil => intro a b h; exact h
  | cons f fs ih => intro a b h; exact ih _ _ (.proj _ h)

/-- The term of a path's base that reads a member. -/
theorem absTerm_root {pa : check.Path} (hp : PathOK P pa) :
    (∀ d i, pa.root = .ParamOf d i → absTerm P pa.base = .param d.val i.val) ∧
      ∀ d i, pa.root = .ResultOf d i → absTerm P pa.base = .result d.val i.val := by
  obtain ⟨hb, hr⟩ := hp
  rw [absTerm_node P pa.base hb]
  generalize hterm : P.terms.val[pa.base.val] = tm at hr
  cases tm
  case Param d' i' =>
    exact ⟨fun d i h => (by rw [← hr] at h; cases h; rfl), fun d i h => (by rw [← hr] at h; cases h)⟩
  case Result d' i' =>
    exact ⟨fun d i h => (by rw [← hr] at h; cases h), fun d i h => (by rw [← hr] at h; cases h; rfl)⟩
  all_goals
    exact ⟨fun d i h => (by rw [← hr] at h; simp [rootL] at h), fun d i h => (by rw [← hr] at h; simp [rootL] at h)⟩

theorem lift_oshape (hn : P.names.val.Nodup) {record : check.Path} {d : Usize} {fo lo : check.Origin}
    (hrel : LiftRel P record d fo lo) (hfo : ∀ pa, fo = .One (.Path pa) → PathOK P pa)
    (hnames : ∀ dd, P.defs.val[d.val]? = some dd → NamesIn P dd) (ty : LTy) :
    LemmaCore.Lift (absProgram P) (absPath P record) d.val (oshape P fo ty) (oshape P lo ty) := by
  cases fo with
  | Any => cases hrel
  | Static => simp only [LiftRel] at hrel; subst hrel; exact lift_leafShape .dot ty
  | Several => simp only [LiftRel] at hrel; subst hrel; exact .top _
  | Loose => simp only [LiftRel] at hrel; subst hrel; exact lift_leafShape .several ty
  | Inst => simp only [LiftRel] at hrel; subst hrel; exact lift_instShape _ _ ty
  | One s =>
    cases s with
    | Frame => simp only [LiftRel] at hrel; subst hrel; exact lift_leafShape .self ty
    | Path pa =>
      rcases hrel with h | ⟨nm, q, ⟨dd, hdd, hroot⟩, rfl, hqb, hqr, hqf⟩
      · subst h; exact .top _
      · have hpa := hfo pa rfl
        have hnm := hnames dd hdd
        refine lift_leafShape (.term ?_) ty
        have hq : absPath P q = pa.fields.val.foldl (fun tm f => .project tm (nameOf P f))
            (.project (absPath P record) (nameOf P nm)) := by
          have hrq : rootTerm P q = rootTerm P record := by unfold rootTerm; rw [hqr, hqb]
          unfold absPath
          rw [hqf, hrq, List.append_assoc, foldl_project_append]
          rfl
        rw [hq]
        unfold absPath
        refine liftP_foldl _ _ _ ?_
        rcases hroot with ⟨i, pd, hr, hpd, hpn, hfi⟩ | ⟨i, rd, hr, hrd, hrn, hfi⟩
        · have hrt : rootTerm P pa = .param d.val i.val := by unfold rootTerm; rw [hr]
          rw [hrt]
          have hnl : nm.val < P.names.val.length := by rw [← hpn]; exact hnm.1 pd (List.mem_of_getElem? hpd)
          exact .field (abs_def_get P hdd) (fieldTerm_abs P hn dd hnm nm hnl _ hfi d.val)
        · have hrt : rootTerm P pa = .result d.val i.val := by unfold rootTerm; rw [hr]
          rw [hrt]
          have hnl : nm.val < P.names.val.length := by rw [← hrn]; exact hnm.2 rd (List.mem_of_getElem? hrd)
          exact .field (abs_def_get P hdd) (fieldTerm_abs P hn dd hnm nm hnl _ hfi d.val)

/-- A field's lifted origin, read at the projection's origin `o`, which it fits. -/
theorem lift_fits (hn : P.names.val.Nodup) {record : check.Path} {d : Usize} {fo lo o : check.Origin}
    (hrel : LiftRel P record d fo lo) (hfo : ∀ pa, fo = .One (.Path pa) → PathOK P pa)
    (hnames : ∀ dd, P.defs.val[d.val]? = some dd → NamesIn P dd) (hf : fitsB lo o = true) (ty : LTy) :
    LemmaCore.Lift (absProgram P) (absPath P record) d.val (oshape P fo ty) (oshape P o ty) := by
  unfold fitsB at hf
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ((ha | hs) | ⟨hl, hu⟩) | hs
  · rw [isAnyB_iff] at ha; subst ha; exact absurd (liftRel_not_any hrel) (by simp [isAnyB])
  · cases o <;> simp [isOwnedB] at hs
    exact .top _
  · cases o <;> simp [isLooseB] at hl
    cases lo <;> simp [isUnownedB] at hu
    · cases fo with
      | Static => simp only [LiftRel] at hrel; cases hrel; exact lift_leafShape .dotSeveral ty
      | Several => simp [LiftRel] at hrel
      | Loose => simp [LiftRel] at hrel
      | Inst => simp [LiftRel] at hrel
      | Any => cases hrel
      | One s =>
        cases s with
        | Frame => simp [LiftRel] at hrel
        | Path pa =>
          rcases hrel with h | ⟨_, _, _, h, _⟩
          · cases h
          · cases h
    · exact lift_oshape hn hrel hfo hnames ty
  · rw [← oshape_same P hs ty]; exact lift_oshape hn hrel hfo hnames ty

theorem bindL_leafShape {args : List (Nat × LemmaCore.Term S)} {e : Nat} {a b : LemmaCore.Orig S}
    (h : LemmaCore.BindL (absProgram P) args e (.leaf a) (.leaf b)) :
    ∀ ty : LTy, LemmaCore.BindL (absProgram P) args e (leafShape a ty) (leafShape b ty)
  | .list t => .list (bindL_leafShape h t)
  | .bool => h
  | .scalar _ => h
  | .inst _ => h
  | .measure _ _ => h
  | .mrange _ _ => h

theorem bindL_instShape (args : List (Nat × LemmaCore.Term S)) (e : Nat) :
    ∀ ty : LTy, LemmaCore.BindL (absProgram P) args e (instShape ty) (instShape ty)
  | .list t => .list (bindL_instShape args e t)
  | .inst es => .inst es
  | .bool => .several
  | .scalar _ => .several
  | .measure _ _ => .several
  | .mrange _ _ => .several

theorem bindP_foldl {args : List (Nat × LemmaCore.Term S)} {e : Nat} (fs : List Usize) :
    ∀ a b, LemmaCore.BindP (absProgram P) args e a b →
      LemmaCore.BindP (absProgram P) args e (fs.foldl (fun tm f => .project tm (nameOf P f)) a)
        (fs.foldl (fun tm f => .project tm (nameOf P f)) b) := by
  induction fs with
  | nil => intro a b h; exact h
  | cons f fs ih => intro a b h; exact ih _ _ (.proj _ h)

theorem lookup_args (g : Usize → LemmaCore.Term S) (args : List (Usize × Usize))
    (cs : List (Nat × LemmaCore.Term S)) {k a : Usize} (h : argOfL args k = some a) :
    LemmaCore.lookup (args.map (fun x => (x.1.val, g x.2)) ++ cs) k.val = some (g a) := by
  unfold argOfL at h
  unfold LemmaCore.lookup
  rw [List.find?_append]
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have : (args.map (fun x => (x.1.val, g x.2))).find? (·.1 == k.val) = some (x.1.val, g x.2) := by
    rw [List.find?_map]
    have he : (fun y : Usize × Usize => ((y.1.val, g y.2).1 == k.val)) = (fun y => y.1 == k) := by
      funext y
      by_cases hy : y.1 = k
      · simp [hy]
      · have hv : y.1.val ≠ k.val := fun h' => hy ((usize_eq_iff _ _).2 h')
        simp [hy, hv]
    simp only [Function.comp_def]
    rw [he, hx]
    rfl
  rw [this]
  rfl

theorem argOfL_mem {args : List (Usize × Usize)} {k a : Usize} (h : argOfL args k = some a) :
    ∃ x ∈ args, x.2 = a := by
  unfold argOfL at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨x, List.mem_of_find?_eq_some hx, rfl⟩

/-- A result whose body is a veto is a field whose value has every origin
(`LemmaCore.FlatField`). -/
theorem flatField_of {d j : Usize} {rd : program.ResultDecl} (hrd : resultDecl P d j = some rd)
    {m : Option String} (hv : P.terms.val[rd.body.val]? = some (.Veto m)) :
    LemmaCore.FlatField (absProgram P) d.val (.result d.val j.val : LemmaCore.Term S) := by
  unfold resultDecl at hrd
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at hrd; cases hrd
  | some dd =>
    rw [hd] at hrd
    simp only [Option.bind_some] at hrd
    refine ⟨j.val, _, _, rfl, abs_def_get P hd, abs_result_get P hrd, ?_⟩
    show LemmaCore.Flat (absTerm P rd.body)
    have hb : rd.body.val < P.terms.val.length := (List.getElem?_eq_some_iff.1 hv).1
    rw [absTerm_node P rd.body hb]
    rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hv
    rw [hv]
    exact .veto _

/-- A read of a result whose body is a veto is judged at every origin type
(`LemmaCore.Og.resultFlat`). -/
theorem og_resultFlat {A : LemmaCore.OAssign S} {Δ : List (Nat × LemmaCore.OTy S)} {d j : Usize}
    {rd : program.ResultDecl} (hrd : resultDecl P d j = some rd) {m : Option String}
    (hv : P.terms.val[rd.body.val]? = some (.Veto m)) (ot : LemmaCore.OTy S) :
    LemmaCore.Og (absProgram P) A d.val Δ (.result d.val j.val) ot := by
  unfold resultDecl at hrd
  cases hd : P.defs.val[d.val]? with
  | none => rw [hd] at hrd; cases hrd
  | some dd =>
    rw [hd] at hrd
    simp only [Option.bind_some] at hrd
    refine .resultFlat (abs_def_get P hd) (abs_result_get P hrd) ?_
    show LemmaCore.Flat (absTerm P rd.body)
    have hb : rd.body.val < P.terms.val.length := (List.getElem?_eq_some_iff.1 hv).1
    rw [absTerm_node P rd.body hb]
    rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hv
    rw [hv]
    exact .veto _

/-- A measure literal is not a kept term, at every fuel. -/
theorem absT_measLit_not_kept {c : Usize} {zt : program.Term S} (h : P.terms.val[c.val]? = some zt)
    (hm : isMeasLitP zt = true) : ∀ n, ¬ LemmaCore.IsKept (absT P n c)
  | 0 => by simp [absT, LemmaCore.IsKept]
  | n + 1 => by
    cases zt <;> simp [isMeasLitP] at hm
    simp [absT, h, absNode, LemmaCore.IsKept]

/-- A veto argument is flat at every fuel. -/
theorem absT_veto_flat {a : Usize} {m : Option String} (h : P.terms.val[a.val]? = some (.Veto m)) :
    ∀ n, LemmaCore.Flat (absT P n a)
  | 0 => .veto _
  | n + 1 => by simp only [absT, h, absNode]; exact .veto _

/-- An argument that binds its parameter (`BindsRel`) is judged at an origin type that binds the
parameter's (`LemmaCore.BindL`). -/
theorem bind_exists {A : LemmaCore.OAssign S} {d : Nat} {Δ : List (Nat × LemmaCore.OTy S)}
    {e : Usize} {args : List (Usize × Usize)} {callees : List (program.CalleeLit S)} {paths : List check.Path}
    {g : Usize → LemmaCore.Term S} {oa po : check.Origin} {ty : LTy} {c : LemmaCore.Term S}
    (hb : BindsRel P e args paths oa po)
    (hog : ∀ ot, OSem P oa ty ot → LemmaCore.Og (absProgram P) A d Δ c ot)
    (hpa : ∀ pa, po = .One (.Path pa) → PathOK P pa)
    (hargs : ∀ x ∈ args, absPath P paths[x.2.val]! = g x.2)
    (hnc : ∀ x, ¬ LemmaCore.IsCallee (g x)) :
    ∃ ot, LemmaCore.Og (absProgram P) A d Δ c ot ∧
      LemmaCore.BindL (absProgram P) (args.map (fun x => (x.1.val, g x.2)) ++ callees.map absCallee) e.val ot
        (oshape P po ty) := by
  cases po with
  | Any => cases hb
  | Loose => cases hb
  | Several => exact ⟨.top, og_top_of hog, .top _⟩
  | Static =>
    refine ⟨oshape P .Static ty, hog _ ?_, bindL_leafShape .dot ty⟩
    rcases hb with h | h
    · exact Or.inl ((isAnyB_iff _).1 h)
    · subst h; exact Or.inr rfl
  | Inst =>
    refine ⟨oshape P .Inst ty, hog _ ?_, bindL_instShape _ _ ty⟩
    rcases hb with h | h
    · exact Or.inl ((isAnyB_iff _).1 h)
    · subst h; exact Or.inr rfl
  | One s =>
    cases s with
    | Frame => cases hb
    | Path pa =>
      obtain ⟨q, ⟨k, pd, a, hr, hpd, hpre, hkind, harg, hqb, hqr, hqf⟩, hoa⟩ := hb
      refine ⟨oshape P (.One (.Path q)) ty, hog _ ?_, bindL_leafShape (.term ?_) ty⟩
      · rcases hoa with h | h
        · exact Or.inl ((isAnyB_iff _).1 h)
        · exact Or.inr (oshape_same P h ty).symm
      · have hq : absPath P q = pa.fields.val.foldl (fun tm f => .project tm (nameOf P f)) (g a) := by
          obtain ⟨x, hx, rfl⟩ := argOfL_mem harg
          rw [← hargs x hx]
          have hrq : rootTerm P q = rootTerm P paths[x.2.val]! := by unfold rootTerm; rw [hqr, hqb]
          unfold absPath
          rw [hqf, hrq, foldl_project_append]
        rw [hq]
        unfold absPath
        have hrt : rootTerm P pa = .param e.val k.val := by unfold rootTerm; rw [hr]
        rw [hrt]
        refine bindP_foldl _ _ _ ?_
        obtain ⟨dd', hdd', hpd'⟩ : ∃ dd', P.defs.val[e.val]? = some dd' ∧ dd'.params.val[k.val]? = some pd := by
          unfold paramDecl at hpd
          cases h : P.defs.val[e.val]? with
          | none => rw [h] at hpd; cases hpd
          | some dd' => rw [h] at hpd; exact ⟨dd', rfl, hpd⟩
        exact .param (lookup_args g args _ harg) (hnc a) (abs_def_get P hdd') (abs_param_get P hpd')
          (by simp [absParam, hpre]) (fun rd h => by
            simp only [absParam] at h
            cases hk : pd.kind <;> rw [hk] at h <;> simp [absKind] at h
            exact hkind _ hk)

end Lift

/-! ## Contexts -/

/-- The origin of binder `b`: its list's element origin, as read outside the list. -/
def borig (lists : List (Option Usize)) (origs : List check.Origin) (b : Nat) : check.Origin :=
  match lists[b]? with
  | some (some l) => outsideL origs[l.val]!
  | _ => .Several

/-- An origin context for term `t`: of its definition, binding its free binders at their
origin types. -/
def CtxO (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn)
    (lists : List (Option Usize)) (origs : List check.Origin) (d : Nat)
    (Δ : List (Nat × LemmaCore.OTy S)) (t : Nat) : Prop :=
  (∀ e, scopes[t]!.owner = some e → d = e.val) ∧
    ∀ b ∈ scopes[t]!.free.val,
      LemmaCore.lookup Δ.reverse b.val = some (oshape P (borig lists origs b.val) (bty syns lists b.val))

section Ctx
variable {P : program.Program S} {scopes : List check.Scope} {syns : List check.Syn}
  {lists : List (Option Usize)} {origs : List check.Origin} {term : program.Term S} {t : Nat}

theorem ctxO_child (hS : ScopeOK P (scopes.take t) term t scopes[t]!) {d : Nat}
    {Δ : List (Nat × LemmaCore.OTy S)} (h : CtxO P scopes syns lists origs d Δ t) (k : Kid)
    (hk : k ∈ kidsOf term) (hn : k.2 = none) : CtxO P scopes syns lists origs d Δ k.1.val := by
  have hlt := hS.lt k hk
  refine ⟨fun e he => h.1 e (hS.owner k hk e (by rwa [take_get! _ _ _ hlt])), fun b hb => ?_⟩
  exact h.2 b (hS.free k hk b (by rwa [take_get! _ _ _ hlt]) (by rw [hn]; simp))

theorem ctxO_body (hS : ScopeOK P (scopes.take t) term t scopes[t]!) {d : Nat}
    {Δ : List (Nat × LemmaCore.OTy S)} (h : CtxO P scopes syns lists origs d Δ t) (k : Kid)
    (hk : k ∈ kidsOf term) (b : Usize) (hb : k.2 = some b) :
    CtxO P scopes syns lists origs d
      (Δ ++ [(b.val, oshape P (borig lists origs b.val) (bty syns lists b.val))]) k.1.val := by
  have hlt := hS.lt k hk
  refine ⟨fun e he => h.1 e (hS.owner k hk e (by rwa [take_get! _ _ _ hlt])), fun x hx => ?_⟩
  rw [lookup_rev_push]
  by_cases hbx : b.val = x.val
  · simp only [hbx, ↓reduceIte]
  · simp only [hbx, ↓reduceIte]
    have hne : k.2 ≠ some x := by rw [hb]; intro he; exact hbx (by cases he; rfl)
    exact h.2 x (hS.free k hk x (by rwa [take_get! _ _ _ hlt]) hne)

end Ctx

theorem fits_leaf_outside (o : check.Origin) : fitsB o (leafL (outsideL o)) = true :=
  fitsB_trans (fits_outside o) (fits_leaf _)

/-- The model's origin of a measure value of origin `o` (`check.leaf`). -/
def leafOrig (P : program.Program S) (o : check.Origin) : LemmaCore.Orig S :=
  match leafL o with
  | .Static => .dot
  | .One s => .one (absSizer P s)
  | _ => .several

theorem oshape_leaf_measure (P : program.Program S) (o : check.Origin) (F : Nat) (sz : Bool)
    (h : isOwnedB (leafL o) = false) : oshape P (leafL o) (.measure F sz) = .leaf (leafOrig P o) := by
  cases o <;> simp_all [leafL, isOwnedB, oshape, leafShape, leafOrig]

theorem owned_of_several {o : check.Origin} (h : isSeveralB o = false) : isOwnedB o = false := by
  cases o <;> simp_all [isSeveralB, isOwnedB]

/-- A term whose every type is a measure type has a measure family (`check.syn_elem_family`). -/
theorem synElem_of_meas {s : check.Syn} {F : Nat} {sz : Bool} (h : ∀ ty, Sem s ty → ty = .measure F sz) :
    synElemFamL s ≠ none := by
  have hp := h _ (sem_pick s)
  unfold pickP absTy at hp
  unfold synElemFamL
  revert hp
  cases s.flex with
  | Any => intro hp; obtain ⟨_, f, hb, _⟩ := wrap_measure _ _ _ _ hp; cases hb
  | AtLeast ds => intro hp; obtain ⟨_, f, hb, _⟩ := wrap_measure _ (.Inst ds) _ _ hp; cases hb
  | Exact b =>
    intro hp
    obtain ⟨_, f, rfl, _⟩ := wrap_measure _ _ _ _ hp
    simp

theorem oshape_measure_sz (P : program.Program S) (o : check.Origin) (F : Nat) (s s' : Bool) :
    oshape P o (.measure F s) = oshape P o (.measure F s') := by
  cases o <;> rfl

theorem leafOrig_ne (P : program.Program S) {o : check.Origin} (h : isSeveralB (leafL o) = false) :
    leafOrig P o ≠ .several := by
  unfold leafOrig
  revert h
  cases o <;> simp [leafL, isSeveralB]

theorem leafOrig_local (P : program.Program S) {o : check.Origin} (h : OriginPaths P o) :
    (leafOrig P (outsideL o)).Local := by
  cases o with
  | One s =>
    cases s with
    | Frame => trivial
    | Path pa =>
      simp only [outsideL]
      split
      · next hm => exact absPath_local P hm
      · trivial
  | _ => trivial

/-! ## Every term is judged -/

theorem og_terms (inst : program.Scalar S) (P : program.Program S) (hn : P.names.val.Nodup)
    (lists : List (Option Usize)) (scopes : List check.Scope) (syns : List check.Syn)
    (paths : List check.Path) (origs : List check.Origin)
    (hT : TermsOK inst P lists scopes syns) (hM : MembersOK P scopes syns) (hPL : PathsL P paths)
    (hO : OriginsOK P syns lists paths origs) :
    ∀ (i : Usize), i.val < P.terms.val.length → ∀ m, i.val < m → ∀ d Δ,
      CtxO P scopes syns lists origs d Δ i.val → ∀ ty, Sem syns[i.val]! ty → ∀ ot,
      OSem P origs[i.val]! ty ot → LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ (absT P m i) ot := by
  have hkids : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j :=
    fun j h => (hT.2.2 j h).1.lt
  have hol : origs.length = P.terms.val.length := hO.1
  have hpath : ∀ c : Usize, c.val < P.terms.val.length → absPath P paths[c.val]! = absTerm P c :=
    absPath_eq P paths hPL hkids
  have hpok : ∀ c : Usize, c.val < P.terms.val.length → OriginPaths P origs[c.val]! := fun c hc => by
    have hc' : c.val < origs.length := by omega
    rw [get!_eq _ _ hc']; exact hO.2.1 _ (List.getElem_mem hc')
  intro i
  obtain ⟨t, ht⟩ : ∃ t, i.val = t := ⟨_, rfl⟩
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
  intro hi m hm d Δ hΔ ty hty ot hot
  subst ht
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [absT_succ P m' i hi]
  obtain ⟨hso, htl⟩ := hT.2.2 i.val hi
  obtain ⟨o, hloc, -, hso', hsevo⟩ := hO.2.2 i.val hi hi
  replace hot := osem_same hso' hot
  generalize hterm : P.terms.val[i.val] = term at hso htl hloc
  have hlt : ∀ k ∈ kidsOf term, k.1.val < i.val := hso.lt
  have hts : ∀ c : Usize, c.val < i.val → (syns.take i.val)[c.val]! = syns[c.val]! :=
    fun c hc => take_get! _ _ _ hc
  have child : ∀ (c : Usize) ty', (c, none) ∈ kidsOf term → Sem syns[c.val]! ty' → ∀ ot',
      OSem P origs[c.val]! ty' ot' →
      LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ (absT P m' c) ot' := by
    intro c ty' hk hs ot' ho'
    have hc := hlt (c, none) hk
    simp only at hc
    exact ih c.val hc c rfl (by omega) m' (by omega) d Δ (ctxO_child hso hΔ (c, none) hk rfl) ty' hs ot' ho'
  have body : ∀ (c b : Usize) ty', (c, some b) ∈ kidsOf term → Sem syns[c.val]! ty' → ∀ ot',
      OSem P origs[c.val]! ty' ot' →
      LemmaCore.Og (absProgram P) (oassignL P paths origs) d
        (Δ ++ [(b.val, oshape P (borig lists origs b.val) (bty syns lists b.val))]) (absT P m' c) ot' := by
    intro c b ty' hk hs ot' ho'
    have hc := hlt (c, some b) hk
    simp only at hc
    exact ih c.val hc c rfl (by omega) m' (by omega) _ _ (ctxO_body hso hΔ (c, some b) hk b rfl) ty' hs ot' ho'
  have childSev : ∀ (c : Usize), (c, none) ∈ kidsOf term →
      LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ (absT P m' c) .top := fun c hk =>
    og_top_of (child c _ hk (sem_pick _))
  -- the list of a list operator, read at its element origin type
  have listop : ∀ (l b : Usize) (te : program.Ty), (l, none) ∈ kidsOf term →
      ListOp (syns.take i.val) lists l b te →
      LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ (absT P m' l)
        (oshape P (outsideL origs[l.val]!) (.list (absTy te))) ∧
      LemmaCore.ElemOf (oshape P (outsideL origs[l.val]!) (.list (absTy te)))
        (oshape P (borig lists origs b.val) (bty syns lists b.val)) ∧
      (oshape P (borig lists origs b.val) (bty syns lists b.val)).Local := by
    intro l b te hk hop
    have hl := hlt (l, none) hk
    simp only at hl
    have hb : borig lists origs b.val = outsideL origs[l.val]! := by simp [borig, hop.2.1]
    have hbt : bty syns lists b.val = absTy te := bty_listOp hop hl
    have hsl : Sem syns[l.val]! (.list (absTy te)) := by have := hop.2.2.2; rwa [hts l hl] at this
    rw [hb, hbt]
    refine ⟨og_fits (fits_outside _) (fun hb ha => (outside_static_loose _ hb ha).elim) (child l _ hk hsl) _ (Or.inr rfl), elemOf_oshape P (outside_not_any _) _,
      oshape_outside_local P (hpok l (by omega)) _⟩
  have notAny : ∀ x {ty' : LTy}, isAnyB x = false → OSem P x ty' ot → ot = oshape P x ty' := by
    intro x ty' hx h
    rcases h with h | h
    · rw [h] at hx; simp [isAnyB] at hx
    · exact h
  cases term
  case Lit l => exact .flat (.lit _)
  case Veto msg => exact .flat (.veto _)
  case Op op ts => exact .flat (.op _ _)
  case IsVeto c => exact .flat (.isVeto _)
  case EmptyList => exact .emptyList
  case Param d' j =>
    obtain ⟨pd, hpd, hpt⟩ := htl
    obtain ⟨pd2, hpd2, rfl⟩ := hloc
    rw [hpd] at hpd2; cases hpd2
    have hdd : d = d'.val := hΔ.1 d' (hso.base_owner d' rfl)
    subst hdd
    rw [notAny _ (declOrig_not_any _ _ _) hot, hpt ty hty, ← oassign_par P paths origs hpd]
    exact .param
  case Rows d' j =>
    obtain ⟨pd, rk, hpd, -, hpt⟩ := htl
    obtain ⟨pd2, hpd2, rfl⟩ := hloc
    rw [hpd] at hpd2; cases hpd2
    have hdd : d = d'.val := hΔ.1 d' (hso.base_owner d' rfl)
    subst hdd
    rw [notAny _ (declOrig_not_any _ _ _) hot, hpt ty hty, ← oassign_par P paths origs hpd]
    exact .rows
  case Result d' j =>
    obtain ⟨rd, hrd, hrt⟩ := htl
    obtain ⟨rd2, hrd2, rfl⟩ := hloc
    rw [hrd] at hrd2; cases hrd2
    have hdd : d = d'.val := hΔ.1 d' (hso.base_owner d' rfl)
    subst hdd
    by_cases hv : ∃ m, P.terms.val[rd.body.val]? = some (.Veto m)
    · obtain ⟨m, hm⟩ := hv
      exact og_resultFlat hrd hm _
    have hro : readOrigL P origs rd = resOrigL origs rd := by
      unfold readOrigL
      split
      · next tm htm =>
        cases tm <;> simp [isVetoB]
        exact absurd ⟨_, htm⟩ hv
      · rfl
    rw [hro] at hot
    rw [notAny _ (resOrig_not_any _ _) hot, hrt ty hty]
    unfold resOrigL
    rw [← oassign_res P paths origs hrd]
    exact .result
  case Bound b =>
    obtain ⟨l, te, -, hl, hli, hbt, hte⟩ := htl
    obtain ⟨l2, hl2, rfl⟩ := hloc
    rw [hl] at hl2; cases hl2
    have hlk := hΔ.2 b (hso.base_free b rfl)
    have hb1 : borig lists origs b.val = outsideL origs[l.val]! := by simp [borig, hl]
    have hb2 : bty syns lists b.val = absTy te := by
      simp only [bty, hl]; rw [hts l hli] at hbt; rw [hbt]; rfl
    rw [hb1, hb2] at hlk
    rw [notAny _ (outside_not_any _) hot, hte ty hty]
    exact .bound hlk
  case Implicit g =>
    obtain ⟨ig, hig, hgt⟩ := htl
    subst hloc
    rw [notAny _ (implOrig_not_any P g) hot, hgt ty hty, ← impOT_of P hig]
    exact .implicit
  case And ts =>
    subst hloc
    rw [notAny _ rfl hot]
    refine .and (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact childSev c' (by simp [kidsOf]; exact hc')
  case Or ts =>
    subst hloc
    rw [notAny _ rfl hot]
    refine .or (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact childSev c' (by simp [kidsOf]; exact hc')
  case Fold k l b bd z =>
    subst hloc
    rw [notAny _ rfl hot]
    obtain ⟨te, hop, -⟩ := htl
    obtain ⟨hl, hel, hloc'⟩ := listop l b te (by simp [kidsOf]) hop
    exact .fold hl hel hloc' (og_top_of (body bd b _ (by simp [kidsOf]) (sem_pick _))) trivial
  case Map l b bd =>
    simp only [OLocal] at hloc
    obtain ⟨te, hop, hbt⟩ := htl
    obtain ⟨u, rfl, hu⟩ := hbt ty hty
    obtain ⟨hl, hel, hloc'⟩ := listop l b te (by simp [kidsOf]) hop
    have hbd : bd.val < i.val := by have := hlt (bd, some b) (by simp [kidsOf]); simpa using this
    rw [hts bd hbd] at hu
    subst hloc
    have hm := LemmaCore.Og.map (P := absProgram P) (A := oassignL P paths origs) (b := b.val) hl hel hloc'
      (og_fits (fits_outside _) (fun hb ha => (outside_static_loose _ hb ha).elim) (body bd b u (by simp [kidsOf]) hu) _ (Or.inr rfl))
      (oshape_outside_local P (hpok bd (by omega)) u)
    rw [notAny _ (outside_not_any _) hot]
    cases hs : isOwnedB (outsideL origs[bd.val]!)
    · rw [oshape_list P (outside_not_any _) hs]; exact hm
    · have hs' : outsideL origs[bd.val]! = .Several := by
        revert hs
        generalize outsideL origs[bd.val]! = x
        intro hs
        cases x with
        | Several => rfl
        | _ => simp [isOwnedB] at hs
      rw [hs']; exact .weak hm (.top _) (fun _ h => by cases h)
  case Filter l b bd =>
    simp only [OLocal] at hloc
    obtain ⟨te, hop, -, hft⟩ := htl
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    rw [hft ty hty] at hot
    have hsl : Sem syns[l.val]! (.list (absTy te)) := by have := hop.2.2.2; rwa [hts l hl] at this
    exact .filter (child l _ (by simp [kidsOf]) hsl ot hot)
  case «Sort» l b bd desc =>
    simp only [OLocal] at hloc
    obtain ⟨te, hop, -, hft⟩ := htl
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    rw [hft ty hty] at hot
    have hsl : Sem syns[l.val]! (.list (absTy te)) := by have := hop.2.2.2; rwa [hts l hl] at this
    exact .sort (child l _ (by simp [kidsOf]) hsl ot hot)
  case Top l c =>
    simp only [OLocal] at hloc
    obtain ⟨-, htt⟩ := htl
    obtain ⟨hsl, -⟩ := htt ty hty
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    rw [hts l hl] at hsl
    exact .top (child l _ (by simp [kidsOf]) hsl ot hot)
  case Find l b bd =>
    simp only [OLocal] at hloc
    obtain ⟨te, hop, -, hft⟩ := htl
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    have hsl : Sem syns[l.val]! (.list (absTy te)) := by have := hop.2.2.2; rwa [hts l hl] at this
    rw [hft ty hty] at hot
    rcases hot with ha | rfl
    · exact .find (child l _ (by simp [kidsOf]) hsl (.list ot) (Or.inl ha)) rfl
    · cases hx : isAnyB origs[l.val]!
      · exact .find (child l _ (by simp [kidsOf]) hsl _ (Or.inr rfl)) (elemOf_oshape P hx _)
      · rw [isAnyB_iff] at hx
        exact .find (child l _ (by simp [kidsOf]) hsl (.list _) (Or.inl hx)) rfl
  case First l =>
    simp only [OLocal] at hloc
    have hsl := htl ty hty
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    rw [hts l hl] at hsl
    rcases hot with ha | rfl
    · exact .first (child l _ (by simp [kidsOf]) hsl (.list ot) (Or.inl ha)) rfl
    · cases hx : isAnyB origs[l.val]!
      · exact .first (child l _ (by simp [kidsOf]) hsl _ (Or.inr rfl)) (elemOf_oshape P hx _)
      · rw [isAnyB_iff] at hx
        exact .first (child l _ (by simp [kidsOf]) hsl (.list _) (Or.inl hx)) rfl
  case Last l =>
    simp only [OLocal] at hloc
    have hsl := htl ty hty
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    subst hloc
    rw [hts l hl] at hsl
    rcases hot with ha | rfl
    · exact .last (child l _ (by simp [kidsOf]) hsl (.list ot) (Or.inl ha)) rfl
    · cases hx : isAnyB origs[l.val]!
      · exact .last (child l _ (by simp [kidsOf]) hsl _ (Or.inr rfl)) (elemOf_oshape P hx _)
      · rw [isAnyB_iff] at hx
        exact .last (child l _ (by simp [kidsOf]) hsl (.list _) (Or.inl hx)) rfl
  case Append l r =>
    simp only [OLocal] at hloc
    obtain ⟨hsl, hsr, -⟩ := htl ty hty
    have hl : l.val < i.val := by have := hlt (l, none) (by simp [kidsOf]); simpa using this
    have hr : r.val < i.val := by have := hlt (r, none) (by simp [kidsOf]); simpa using this
    rw [hts l hl] at hsl
    rw [hts r hr] at hsr
    obtain ⟨a1, h1, w1⟩ := og_fitsW hloc.1 (child l _ (by simp [kidsOf]) hsl) ot hot
    obtain ⟨a2, h2, w2⟩ := og_fitsW hloc.2 (child r _ (by simp [kidsOf]) hsr) ot hot
    exact .append h1 h2 w1 w2
  case Select key cands =>
    simp only [OLocal] at hloc
    obtain ⟨-, hc⟩ := htl
    have hw : ∀ t ∈ (cands.val.map fun c => (c.1, absT P m' c.2)).map Prod.snd, ∃ a,
        LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ t a ∧ LemmaCore.OWeak a ot := by
      intro t ht
      simp only [List.map_map, List.mem_map, Function.comp_def] at ht
      obtain ⟨c', hc', rfl⟩ := ht
      have hk : (c'.2, none) ∈ kidsOf (program.Term.Select key cands : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨c'.1, hc'⟩
      have hcl : c'.2.val < i.val := by have := hlt _ hk; simpa using this
      have hs := hc ty hty c' hc'
      rw [hts _ hcl] at hs
      exact og_fitsW (hloc c' hc') (child _ _ hk hs) ot hot
    obtain ⟨oc, hoc, hwc⟩ := join_witness hw
    exact .select oc (fun c hc => hoc c.2 (List.mem_map_of_mem hc)) (fun c hc => hwc c.2 (List.mem_map_of_mem hc))
  case Choose dft bs =>
    simp only [OLocal] at hloc
    obtain ⟨-, hbr⟩ := htl
    obtain ⟨hsd, hsb⟩ := hbr ty hty
    have hdl : dft.val < i.val := by have := hlt (dft, none) (by simp [kidsOf]); simpa using this
    rw [hts _ hdl] at hsd
    have hw : ∀ t ∈ absT P m' dft :: (bs.val.map fun b => (absT P m' b.1, absT P m' b.2)).map Prod.snd, ∃ a,
        LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ t a ∧ LemmaCore.OWeak a ot := by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact og_fitsW hloc.1 (child _ _ (by simp [kidsOf]) hsd) ot hot
      simp only [List.map_map, List.mem_map, Function.comp_def] at ht
      obtain ⟨b, hb', rfl⟩ := ht
      have hk : (b.2, none) ∈ kidsOf (program.Term.Choose dft bs : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨b.1, b.2, hb', by simp⟩
      have hbl : b.2.val < i.val := by have := hlt _ hk; simpa using this
      have hs := hsb b hb'
      rw [hts _ hbl] at hs
      exact og_fitsW (hloc.2 b hb') (child _ _ hk hs) ot hot
    obtain ⟨oc, hoc, hwc⟩ := join_witness hw
    exact .choose oc (hoc _ List.mem_cons_self) (hwc _ List.mem_cons_self)
      (fun p hp => hoc p.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))
      (fun p hp => hwc p.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))
  case ListLit ts =>
    simp only [OLocal] at hloc
    obtain ⟨te, rfl, hts'⟩ := htl ty hty
    obtain ⟨hna, hfit⟩ := hloc
    have hall : ∀ c ∈ ts.val.map (absT P m'), ∀ ot', OSem P o te ot' →
        ∃ a, LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ c a ∧ LemmaCore.OWeak a ot' := by
      intro c hc ot' ho'
      simp only [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      have hk : (c', none) ∈ kidsOf (program.Term.ListLit ts : program.Term S) := by simp [kidsOf]; exact hc'
      have hcl : c'.val < i.val := by have := hlt _ hk; simpa using this
      have hs := hts' c' hc'
      rw [hts _ hcl] at hs
      have hf := hfit c' hc'
      exact og_fitsW hf (child _ _ hk hs) ot' ho'
    rw [notAny _ hna hot]
    cases hs : isOwnedB o
    · rw [oshape_list P hna hs]
      obtain ⟨oc, hoc, hwc⟩ := join_witness (fun c hc => hall c hc _ (Or.inr rfl))
      exact .listLit oc hoc hwc
    · have hs' : o = .Several := by
        cases o with
        | Several => rfl
        | _ => simp [isOwnedB] at hs
      subst hs'
      obtain ⟨oc, hoc, hwc⟩ := join_witness (fun c hc => hall c hc _ (Or.inr rfl))
      exact .weak (.listLit oc hoc hwc) (.top _) (fun _ h => by cases h)
  case MeasLit n f u own w =>
    obtain ⟨fam, ⟨hfam, -⟩, -, hcase⟩ := htl
    simp only [OLocal] at hloc
    subst hloc
    rcases hcase with ⟨hll, hft⟩ | ⟨hown, hft⟩
    · obtain ⟨rfl, rfl, hst, -⟩ := looseLitB_static hll
      rw [hft ty hty] at hot
      have hlo : litOrigL P f .Static none paths = .Loose := by simp [litOrigL, hfam, hst]
      rw [hlo] at hot
      rw [notAny _ rfl hot]
      exact .weak .litStatic .dotSeveral (by intro h; simp [LemmaCore.IsKept, absNode] at h)
    rw [hft ty hty] at hot
    cases own with
    | Static =>
      obtain ⟨-, hst⟩ := hown
      have hlo : litOrigL P f .Static w paths = .Static := by simp [litOrigL, hfam, hst]
      rw [hlo] at hot
      rw [notAny _ rfl hot]; exact .litStatic
    | Frame => rw [notAny _ rfl hot]; exact .litSelf
    | Term =>
      obtain ⟨c, rfl, -⟩ := hown
      have hc : c.val < i.val := by have := hlt (c, none) (by simp [kidsOf, optKid]); simpa using this
      rw [notAny _ rfl hot]
      show LemmaCore.Og _ _ d Δ (.measLit n f.val u.val .term (some (absT P m' c))) _
      simp only [oshape, litOrigL, ownerOrigL, leafShape, absSizer]
      rw [hpath c (by omega), ← absT_term P hkids c (by omega) m' (by omega)]
      exact .litTerm
  case Conv e f u b =>
    simp only [OLocal] at hloc
    cases b with
    | true => exact .flat (.inNum _ _ _)
    | false =>
      obtain ⟨fam, sz, -, hse, -, hft⟩ := htl
      have he : e.val < i.val := by have := hlt (e, none) (by simp [kidsOf]); simpa using this
      rw [hts e he] at hse
      simp only [Bool.false_eq_true, ite_false] at hloc hft
      subst hloc
      have hno : isOwnedB (leafL origs[e.val]!) = false := by
        cases hb : isOwnedB (leafL origs[e.val]!) with
        | false => rfl
        | true => exact absurd (hsevo hb) (synElem_of_meas hft)
      rw [hft ty hty] at hot
      rw [notAny _ (leaf_not_any _) hot, oshape_leaf_measure _ _ _ _ hno]
      have := og_fits (fits_leaf _) (fun hb ha => (leaf_static_loose _ hb ha).elim) (child e _ (by simp [kidsOf]) hse) _ (Or.inr rfl)
      rw [oshape_leaf_measure _ _ _ _ hno] at this
      exact .conv this
  case Mop op ts res w =>
    obtain ⟨args, bases, rt, hal, hsem, -, -, -, hml⟩ := htl
    simp only [OLocal] at hloc
    cases res with
    | Plain => exact .flat (.mopPlain _ _ _)
    | Loose u =>
      subst hloc
      obtain ⟨-, -, f, fam, -, -, hft⟩ := hml
      rw [hft ty hty] at hot
      rw [notAny _ rfl hot]; exact .loose
    | Keep k =>
      obtain ⟨tk, htkk, rfl, hksev, -⟩ := hloc
      obtain ⟨-, -, F, sz, hkF, hft⟩ := hml
      have hk : k.val < ts.val.length := (List.getElem?_eq_some_iff.1 htkk).1
      have hka : k.val < args.val.length := by omega
      have htke : ts.val[k.val] = tk := (List.getElem?_eq_some_iff.1 htkk).2
      have hargk : absTy args.val[k.val] = .measure F sz := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hka] at hkF
        simpa using hkF
      have hs := hsem k.val hk hka
      rw [hargk, htke] at hs
      have hkk : (tk, none) ∈ kidsOf (program.Term.Mop op ts (.Keep k) w : program.Term S) := by
        simp [kidsOf]; exact Or.inl (htke ▸ List.getElem_mem hk)
      have htkl : tk.val < i.val := by have := hlt _ hkk; simpa using this
      rw [hts tk htkl] at hs
      rw [hft ty hty] at hot
      have htk' : (ts.val.map (absT P m'))[k.val]? = some (absT P m' tk) := by simp [List.getElem?_map, htkk]
      unfold keepL at hot hksev
      split at hot
      · next ha =>
        rw [notAny _ rfl hot]
        exact .keep (tk := absT P m' tk) (o := .dot) htk' (child tk _ hkk hs _ (Or.inl ((isAnyB_iff _).1 ha)))
          (by intro h; cases h)
      · next ha =>
        simp only [ha, Bool.false_eq_true, reduceIte] at hksev
        rw [notAny _ (leaf_not_any _) hot, oshape_leaf_measure _ _ _ _ (owned_of_several hksev)]
        have := og_fits (fits_leaf _) (fun hb ha => (leaf_static_loose _ hb ha).elim) (child tk _ hkk hs) _ (Or.inr rfl)
        rw [oshape_leaf_measure _ _ _ _ (owned_of_several hksev)] at this
        exact .keep (tk := absT P m' tk) htk' this (leafOrig_ne P hksev)
    | Fresh g u own =>
      obtain ⟨-, fam, -, hown, hft⟩ := hml
      subst hloc
      rw [hft ty hty] at hot
      cases own with
      | Static => rw [notAny _ rfl hot]; exact .freshStatic
      | Frame => rw [notAny _ rfl hot]; exact .freshSelf
      | Term =>
        obtain ⟨c, rfl, -⟩ := hown
        have hc : c.val < i.val := by
          have := hlt (c, none) (by simp [kidsOf, optKid]); simpa using this
        rw [notAny _ rfl hot]
        show LemmaCore.Og _ _ d Δ (.mop (absOp op) (ts.val.map (absT P m')) (.fresh g.val u.val .term)
          (some (absT P m' c))) _
        simp only [oshape, ownerOrigL, leafShape, absSizer]
        rw [hpath c (by omega), ← absT_term P hkids c (by omega) m' (by omega)]
        exact .freshTerm
  case Mfold kd l b bd res zero =>
    obtain ⟨te, f, sz, hop, hsb, hml⟩ := htl
    simp only [OLocal] at hloc
    obtain ⟨hl, hel, hloc'⟩ := listop l b te (by simp [kidsOf]) hop
    have hbd : bd.val < i.val := by have := hlt (bd, some b) (by simp [kidsOf]); simpa using this
    rw [hts bd hbd] at hsb
    -- the result type and the zero, from the fold's typing
    have hsum : ∀ x, res = .Keep x → (∀ ty, Sem syns[i.val]! ty → ty = .measure f.val sz) ∧
        ∀ z, zero = some z → Sem syns[z.val]! (.measure f.val true) := by
      intro x hx
      subst hx
      cases kd <;> simp only [MfoldLocal, SumLocal] at hml
      all_goals first
        | (obtain ⟨rfl, hs⟩ := hml; exact ⟨hs, fun z hz => by cases hz⟩)
        | (obtain ⟨⟨zc, rfl, -, ⟨sz0, hz, hsz⟩, -⟩, hs⟩ := hml
           refine ⟨hs, fun z hz' => ?_⟩
           cases hz'
           obtain rfl := hsz rfl
           have hzl : zc.val < i.val := by
             have := hlt (zc, none) (by simp [kidsOf, optKid]); simpa using this
           rwa [hts zc hzl] at hz)
    cases res with
    | Keep x =>
      obtain ⟨hft, hzs⟩ := hsum x rfl
      obtain ⟨rfl, hsev, hzf⟩ := hloc
      rw [hft ty hty] at hot
      -- the zero, judged at the fold's origin
      have hzero : ∀ (o' : check.Origin), o' ≠ .Loose → (∀ zc, zero = some zc → fitsB origs[zc.val]! o' = true) →
          ∀ z, zero.map (absT P m') = some z →
            LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ z (oshape P o' (.measure f.val sz)) := by
        intro o' hnl hz' z hz
        simp only [Option.map_eq_some_iff] at hz
        obtain ⟨zc, rfl, rfl⟩ := hz
        have hzc := child zc _ (by simp [kidsOf, optKid]) (hzs zc rfl)
        rw [oshape_measure_sz P o' f.val sz true]
        exact og_fits (hz' zc rfl) (fun hb _ => absurd hb hnl) hzc _ (Or.inr rfl)
      unfold mfoldKeepL at hot hsev hzf
      split at hot
      · next ha =>
        simp only [ha, reduceIte] at hsev hzf
        have hbody := fun ot' => body bd b _ (by simp [kidsOf]) hsb ot' (Or.inl ((isAnyB_iff _).1 ha))
        cases zero with
        | none =>
          simp only [vetoFoldL] at hot
          rw [notAny _ rfl hot]
          exact .mfoldKeep hl hel hloc' (hbody _) trivial (by intro h; cases h) (fun z hz => by cases hz)
        | some zc =>
          simp only [vetoFoldL] at hot hsev hzf
          split at hot
          · next hza =>
            rw [notAny _ rfl hot]
            exact .mfoldKeep hl hel hloc' (hbody _) trivial (by intro h; cases h) (hzero .Static (by intro h; cases h) (by
              intro zc' hzc'; cases hzc'; simp only [fitsB, hza, Bool.true_or]))
          · next hza =>
            simp only [hza, Bool.false_eq_true, reduceIte] at hsev hzf
            rw [notAny _ (leaf_not_any _) hot, oshape_leaf_measure _ _ _ _ (owned_of_several hsev)]
            have hz := hzero _ (fun h => by rw [h] at hsev; simp [isSeveralB] at hsev) hzf
            rw [oshape_leaf_measure _ _ _ _ (owned_of_several hsev)] at hz
            exact .mfoldKeep hl hel hloc' (hbody _)
              (leafOrig_local P (hpok zc (by have := hlt (zc, none) (by simp [kidsOf, optKid]); simp at this; omega)))
              (leafOrig_ne P hsev) hz
      · next ha =>
        simp only [ha, Bool.false_eq_true, reduceIte] at hsev hzf
        rw [notAny _ (leaf_not_any _) hot, oshape_leaf_measure _ _ _ _ (owned_of_several hsev)]
        have hb := og_fits (fits_leaf_outside _) (fun hb ha => (leaf_outside_static_loose _ hb ha).elim) (body bd b _ (by simp [kidsOf]) hsb) _ (Or.inr rfl)
        rw [oshape_leaf_measure _ _ _ _ (owned_of_several hsev)] at hb
        have hz := hzero _ (fun h => by rw [h] at hsev; simp [isSeveralB] at hsev) hzf
        rw [oshape_leaf_measure _ _ _ _ (owned_of_several hsev)] at hz
        exact .mfoldKeep hl hel hloc' hb (leafOrig_local P (hpok bd (by omega))) (leafOrig_ne P hsev) hz
    | Loose u =>
      simp only [MfoldRel] at hloc
      obtain ⟨rfl, hzl⟩ := hloc
      have hft : ∀ ty, Sem syns[i.val]! ty → ty = .measure f.val false := by
        cases kd <;> simp only [MfoldLocal, SumLocal] at hml
        all_goals exact hml.2.2
      rw [hft ty hty] at hot
      rw [notAny _ rfl hot]
      refine .mfoldLoose (fun z hz => ?_)
      simp only [Option.map_eq_some_iff] at hz
      obtain ⟨zc, rfl, rfl⟩ := hz
      have hzs : ∃ sz', Sem syns[zc.val]! (.measure f.val sz') := by
        cases kd <;> simp only [MfoldLocal] at hml
        all_goals first
          | (obtain ⟨⟨zc', hzc', -, ⟨sz', hz', -⟩, -⟩, -⟩ := hml
             cases hzc'
             have hzlt : zc.val < i.val := by
               have := hlt (zc, none) (by simp [kidsOf, optKid]); simpa using this
             exact ⟨sz', by rwa [hts zc hzlt] at hz'⟩)
          | (obtain ⟨h0, -⟩ := hml; cases h0)
      obtain ⟨sz', hzs'⟩ := hzs
      have hnk : ¬ LemmaCore.IsKept (absT P m' zc) := by
        cases kd <;> simp only [MfoldLocal] at hml
        all_goals first
          | (obtain ⟨⟨zc', hzc', ⟨zt, hzt, hzm⟩, -⟩, -⟩ := hml
             cases hzc'
             exact absT_measLit_not_kept hzt hzm m')
          | (obtain ⟨h0, -⟩ := hml; cases h0)
      have := og_fits (hzl zc rfl) (fun _ _ => hnk) (child zc _ (by simp [kidsOf, optKid]) hzs') _ (Or.inr rfl)
      simpa [oshape, leafShape] using this
    | Plain => cases kd <;> simp [MfoldLocal, SumLocal] at hml
    | Fresh g u own => cases kd <;> simp [MfoldLocal, SumLocal] at hml
  case Project r f =>
    obtain ⟨hfn, ds', fty, hds', hne, hfields, hft⟩ := htl
    simp only [OLocal, ProjRel] at hloc
    have hr : r.val < i.val := by have := hlt (r, none) (by simp [kidsOf]); simpa using this
    rw [hts r hr] at hds'
    rcases hloc with ⟨hra, rfl⟩ | ⟨-, -, rfl⟩ | ⟨hinst, ds, hds, hlifts⟩
    · -- a record that vetoes: an instance of no definition
      have hrec := child r _ (by simp [kidsOf]) (inst_defs_sem (ds := ds') hds') (.inst []) (Or.inl ((isAnyB_iff _).1 hra))
      exact .projectT hrec (fun d' hd' => by simp at hd')
    · rw [notAny _ rfl hot]
      exact .project (childSev r (by simp [kidsOf])) (fun _ _ _ _ _ => Or.inr (.top _))
    · rw [hds] at hds'
      simp only [ok.injEq, Option.some.injEq] at hds'
      subst hds'
      have hrec : LemmaCore.Og (absProgram P) (oassignL P paths origs) d Δ (absT P m' r) (.inst (ids ds)) := by
        have := child r _ (by simp [kidsOf]) (inst_defs_sem hds) _ (Or.inr rfl)
        rw [(isInstB_iff _).1 hinst] at this
        exact this
      have hE : OEnv inst P lists scopes syns paths := ⟨hT, hM, hPL⟩
      refine .projectT hrec (fun d' hd' dd' ft hdd' hft' => ?_)
      obtain ⟨x, hx, rfl⟩ := mem_ids hd'
      obtain ⟨dd, fld, ⟨hdd, hfo, hfi, hdecl, -⟩, hrest⟩ := hlifts x hx
      obtain ⟨dd2, fld2, fty', hdd2, hfo2, -, hfty, hfta⟩ := hfields x hx
      rw [hdd] at hdd2; cases hdd2
      rw [hfo] at hfo2; simp only [ok.injEq, Option.some.injEq] at hfo2; subst hfo2
      rw [abs_def_get P hdd] at hdd'
      cases hdd'
      rw [fieldTerm_abs P hn dd (names_in P scopes syns hM x dd hdd) f hfn fld hfi] at hft'
      cases hft'
      rcases hrest with hfl | ⟨hoa, lo, hlr, hfit⟩
      · -- a result whose body is a veto: its value has every origin
        left
        cases fld with
        | Param j => simp [flatFieldB] at hfl
        | Result j =>
          simp only [flatFieldB] at hfl
          split at hfl
          · next rd hrd =>
            split at hfl
            · next tm htm =>
              have hv : ∃ m, tm = .Veto m := by cases tm <;> simp [isVetoB] at hfl ⊢
              obtain ⟨m, rfl⟩ := hv
              have hrd' : resultDecl P x j = some rd := by simp [resultDecl, hdd, hrd]
              exact flatField_of hrd' htm
            · cases hfl
          · cases hfl
      right
      rw [hft ty hty] at hot
      rw [notAny _ hoa hot]
      have hrabs : absPath P paths[r.val]! = absT P m' r := by
        rw [hpath r (by omega), absT_term P hkids r (by omega) m' (by omega)]
      rw [← hrabs]
      have hnames : ∀ dd', P.defs.val[x.val]? = some dd' → NamesIn P dd' := fun dd' h => names_in P scopes syns hM x dd' h
      cases fld with
      | Param j =>
        have hj : j.val < dd.params.val.length := by obtain ⟨h1, _⟩ := hfi; simpa using h1
        have hpd : paramDecl P x j = some dd.params.val[j.val] := by
          simp [paramDecl, hdd, List.getElem?_eq_getElem hj]
        have hfoe : fieldOrigL P paths origs dd (.Param j) = declOrigL P paths dd.params.val[j.val] := by
          simp [fieldOrigL, List.getElem?_eq_getElem hj]
        rw [hfoe] at hlr
        simp only [fieldTyOf, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hfty
        subst hfty
        show LemmaCore.Lift _ _ _ ((oassignL P paths origs).par x.val j.val) _
        rw [oassign_par P paths origs hpd, hfta]
        exact lift_fits hn hlr (fun pa h => by
          have := hE.declPaths dd.params.val[j.val] (hdecl _ (List.getElem_mem hj))
          rw [h] at this; exact this) hnames hfit _
      | Result j =>
        have hj : j.val < dd.results.val.length := by obtain ⟨-, h1, _⟩ := hfi; simpa using h1
        have hrd : resultDecl P x j = some dd.results.val[j.val] := by
          simp [resultDecl, hdd, List.getElem?_eq_getElem hj]
        have hfoe : fieldOrigL P paths origs dd (.Result j) =
            resOrigL origs dd.results.val[j.val] := by
          simp [fieldOrigL, List.getElem?_eq_getElem hj]
        rw [hfoe] at hlr
        simp only [fieldTyOf, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hfty
        subst hfty
        show LemmaCore.Lift _ _ _ ((oassignL P paths origs).res x.val j.val) _
        rw [oassign_res P paths origs hrd, hfta]
        unfold resOrigL at hlr
        have hb : dd.results.val[j.val].body.val < P.terms.val.length :=
          hE.bodyLt hdd (List.getElem_mem hj)
        exact lift_fits hn hlr (fun pa h => by
          have := outside_paths (hpok dd.results.val[j.val].body hb)
          rw [h] at this; exact this) hnames hfit _
  case Apply e nm args provides callees =>
    classical
    obtain ⟨dd, hdd, hargs, hprov, hinst, hcal⟩ := htl
    simp only [OLocal] at hloc
    obtain ⟨rfl, hbinds, hcfits, hpfits⟩ := hloc
    obtain ⟨es, rfl, hes⟩ := hinst ty hty
    rw [notAny _ rfl hot]
    have hE : OEnv inst P lists scopes syns paths := ⟨hT, hM, hPL⟩
    let args' := args.val.map (fun a => (a.1.val, absT P m' a.2)) ++ callees.val.map absCallee
    let A := oassignL P paths origs
    have hex : ∀ a ∈ args.val, ∃ ot', LemmaCore.Og (absProgram P) A d Δ (absT P m' a.2) ot' ∧
        (LemmaCore.Flat (absT P m' a.2) ∨ LemmaCore.BindL (absProgram P) args' e.val ot' (A.par e.val a.1.val)) := by
      intro a ha
      obtain ⟨pd, hpd, hbr⟩ := hbinds a ha
      rcases hbr with ⟨mv, hmv⟩ | hbr
      · have hf := absT_veto_flat hmv m'
        exact ⟨.top, .flat hf, Or.inl hf⟩
      obtain ⟨pd2, hpd2, hsem⟩ := hargs a ha
      have hpd' : paramDecl P e a.1 = some pd2 := by simp [paramDecl, hdd]; exact hpd2
      rw [hpd] at hpd'; cases hpd'
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply e nm args provides callees : program.Term S) := by
        simp [kidsOf]; exact Or.inl ⟨a.1, ha⟩
      have hal : a.2.val < i.val := by have := hlt _ hk; simpa using this
      rw [hts _ hal] at hsem
      have hpd3 := hpd
      obtain ⟨hdl, hil, hpe⟩ := paramDecl_at hpd3
      have hdecl := hE.declOK (pd := pd) (List.getElem?_eq_getElem hdl) (by rw [← hpe]; exact List.getElem_mem hil)
      rw [oassign_par P paths origs hpd]
      obtain ⟨ot', h1, h2⟩ := bind_exists hbr (child a.2 _ hk hsem)
        (fun pa h => by have := hE.declPaths pd hdecl.1; rw [h] at this; exact this)
        (fun x hx => by
          have hxk : (x.2, none) ∈ kidsOf (program.Term.Apply e nm args provides callees : program.Term S) := by
            simp [kidsOf]; exact Or.inl ⟨x.1, hx⟩
          have hxl : x.2.val < i.val := by have := hlt _ hxk; simpa using this
          rw [hpath x.2 (by omega), absT_term P hkids x.2 (by omega) m' (by omega)])
        (fun x => absT_not_callee P m' x)
      exact ⟨ot', h1, Or.inr h2⟩
    have hpw : ∀ p ∈ provides.val.map (fun a => (a.1.val, absT P m' a.2)), ∃ a,
        LemmaCore.Og (absProgram P) A d Δ p.2 a ∧ LemmaCore.OWeak a (LemmaCore.impOT (absProgram P) p.1) := by
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨ig, hig, hsem⟩ := hprov a ha
      have hk : (a.2, none) ∈ kidsOf (program.Term.Apply e nm args provides callees : program.Term S) := by
        simp [kidsOf]; exact Or.inr ⟨a.1, ha⟩
      have hal : a.2.val < i.val := by have := hlt _ hk; simpa using this
      rw [hts _ hal] at hsem
      show ∃ a', LemmaCore.Og _ _ _ _ _ a' ∧ LemmaCore.OWeak a' (LemmaCore.impOT (absProgram P) a.1.val)
      rw [impOT_of P hig]
      exact og_fitsW (hpfits a ha) (child a.2 _ hk hsem) _ (Or.inr rfl)
    refine .apply (fun j t => if h : ∃ ot', LemmaCore.Og (absProgram P) A d Δ t ot' ∧
        (LemmaCore.Flat t ∨ LemmaCore.BindL (absProgram P) args' e.val ot' (A.par e.val j))
        then Classical.choose h else .leaf .several)
      (fun ds h => by simp only [instShape, oshape] at h; cases h; exact hes) ?_ ?_ ?_
      (fun p => if h : ∃ a, LemmaCore.Og (absProgram P) A d Δ p.2 a ∧
        LemmaCore.OWeak a (LemmaCore.impOT (absProgram P) p.1) then Classical.choose h else .top) ?_ ?_
    · intro j t hjt hc
      rcases List.mem_append.1 hjt with hjt | hjt
      · simp only [List.mem_map] at hjt
        obtain ⟨a, -, ha⟩ := hjt
        cases ha
        exact absurd hc (absT_not_callee P m' a.2)
      · simp only [List.mem_map] at hjt
        obtain ⟨c, hcm, hc'⟩ := hjt
        simp only [absCallee] at hc'
        cases hc'
        obtain ⟨pd, hpd, hfit⟩ := hcfits c hcm
        obtain ⟨fam, pd0, sz, -, -, -, hpd0, hpt⟩ := hcal c hcm
        have hpd0' : paramDecl P e c.param = some pd0 := by simp [paramDecl, hdd]; exact hpd0
        rw [hpd] at hpd0'; cases hpd0'
        rw [oassign_par P paths origs hpd, hpt]
        generalize declOrigL P paths pd = po at hfit
        cases po with
        | One s =>
          cases s with
          | Frame => rfl
          | Path _ => simp [calleeFitsB] at hfit
        | _ => simp [calleeFitsB] at hfit
    · intro j t hjt hc
      rcases List.mem_append.1 hjt with hjt | hjt
      · simp only [List.mem_map] at hjt
        obtain ⟨a, ha, he⟩ := hjt
        cases he
        have h := hex a ha
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (Classical.choose_spec h).1
      · simp only [List.mem_map] at hjt
        obtain ⟨c, -, hc'⟩ := hjt
        cases hc'
        exact absurd (.lit _ _ _ _) hc
    · intro j t hjt hc
      rcases List.mem_append.1 hjt with hjt | hjt
      · simp only [List.mem_map] at hjt
        obtain ⟨a, ha, he⟩ := hjt
        cases he
        have h := hex a ha
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (Classical.choose_spec h).2
      · simp only [List.mem_map] at hjt
        obtain ⟨c, -, hc'⟩ := hjt
        cases hc'
        exact absurd (.lit _ _ _ _) hc
    · intro p hp
      have h := hpw p hp
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (Classical.choose_spec h).1
    · intro p hp
      have h := hpw p hp
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (Classical.choose_spec h).2

end LemmaVerified

namespace LemmaVerified

variable {S : Type}

/-! ## An accepted program's origins are judged -/

theorem origPaths_get (P : program.Program S) (origs : List check.Origin)
    (h : ∀ j (hj : j < origs.length), OriginPaths P origs[j]) (j : Nat) : OriginPaths P origs[j]! := by
  by_cases hj : j < origs.length
  · rw [get!_eq _ _ hj]; exact h j hj
  · simp [hj]; trivial

theorem oshape_local (P : program.Program S) {o : check.Origin} (hp : OriginPaths P o)
    (hm : ∀ pa, o = .One (.Path pa) → isMemberRoot pa.root = true) (ty : LTy) : (oshape P o ty).Local := by
  cases o with
  | Any => trivial
  | Several => trivial
  | Loose => exact leafShape_local (o := .several) trivial ty
  | Inst => exact instShape_local ty
  | Static => exact leafShape_local (o := .dot) trivial ty
  | One s =>
    cases s with
    | Frame => exact leafShape_local (o := .one .self) trivial ty
    | Path pa => exact leafShape_local (o := .one (.term (absPath P pa))) (absPath_local P (hm pa rfl)) ty

theorem declOrig_local (P : program.Program S) (paths : List check.Path) (pd : program.ParamDecl)
    (hp : OriginPaths P (declOrigL P paths pd))
    (hm : ∀ o, pd.origin = some o → isMemberRoot paths[o.val]!.root = true) (ty : LTy) :
    (oshape P (declOrigL P paths pd) ty).Local := by
  refine oshape_local P hp (fun pa hpa => ?_) ty
  unfold declOrigL at hpa
  split at hpa
  · cases hpa
  · split at hpa
    · next o ho => cases hpa; exact hm o ho
    · split at hpa
      · split at hpa <;> cases hpa
      · cases hpa
  · cases hpa

theorem noMeasure_wrap {b : LTy} (hb : LemmaCore.NoMeasure b) : ∀ n, LemmaCore.NoMeasure (wrap n b)
  | 0 => hb
  | n + 1 => noMeasure_wrap hb n

theorem measured_leaf (o : LemmaCore.Orig S) : ∀ t : LTy, LemmaCore.Measured t (leafShape o t)
  | .list t => measured_leaf o t
  | .measure _ _ => ⟨o, rfl⟩
  | .mrange _ _ => ⟨o, rfl⟩
  | .bool => trivial
  | .scalar _ => trivial
  | .inst _ => trivial

theorem measured_inst : ∀ t : LTy, LemmaCore.Measured t (instShape t : LemmaCore.OTy S)
  | .list t => measured_inst t
  | .measure _ _ => ⟨.several, rfl⟩
  | .mrange _ _ => ⟨.several, rfl⟩
  | .bool => trivial
  | .scalar _ => trivial
  | .inst _ => trivial

/-- The origin type of a member of type `ty` claims an origin for its measures
(`LemmaCore.Measured`) unless it is `several` with owners, which a measure type does not have. -/
theorem measured_oshape (P : program.Program S) (o : check.Origin) (ty : program.Ty) (hna : isAnyB o = false)
    (h : ∀ f s, ty.base = .Measure f s → isOwnedB o = false) :
    LemmaCore.Measured (absTy ty) (oshape P o (absTy ty)) := by
  cases o with
  | Any => simp [isAnyB] at hna
  | Several =>
    unfold absTy
    simp only [oshape]
    cases hb : ty.base with
    | Measure f s => exact absurd (h f s hb) (by simp [isOwnedB])
    | _ =>
      cases hn : ty.lists.val with
      | zero => simp [wrap, absBase, LemmaCore.Measured]
      | succ n => exact noMeasure_wrap (by simp [absBase, LemmaCore.NoMeasure]) n
  | Inst => exact measured_inst _
  | Static => exact measured_leaf _ _
  | Loose => exact measured_leaf _ _
  | One s => exact measured_leaf _ _

theorem declOrig_not_owned (P : program.Program S) (paths : List check.Path) (pd : program.ParamDecl)
    (hin : DeclIn P paths.length pd) : ∀ f s, pd.ty.base = .Measure f s → isOwnedB (declOrigL P paths pd) = false := by
  intro f s hb
  have hf := hin.1 f s hb
  unfold declOrigL
  rw [hb]
  simp only
  split
  · rfl
  · rw [List.getElem?_eq_getElem hf]
    simp only
    split <;> rfl

/-- Proof 2 for origins: an accepted program satisfies `LemmaCore.OrigOK` under the origins the
checker computes, for every root, so origin soundness (`LemmaCore.origin_soundness`) holds for it. -/
theorem check_origins (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (hn : P.names.val.Nodup) (c : check.Checked) (h : check.check inst P = ok (.Ok c)) (C : LemmaCore.Ctx S) :
    LemmaCore.OrigOK (absProgram P) C (oassign P c) := by
  obtain ⟨r, hr, hri⟩ := check_spec inst hl P
  rw [h] at hr
  simp only [ok.injEq] at hr
  obtain ⟨lists, scopes, F, B, hll, hT, hM, hFm, hFN, hFR, hpas, hS, hH, hRe, hPR, hBn, hR, hPL, hO, hPO, hGO⟩ :=
    hri c hr.symm
  have hE : OEnv inst P lists scopes c.syns.val c.paths.val := ⟨hT, hM, hPL⟩
  have hkids : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j :=
    fun j h => (hT.2.2 j h).1.lt
  have hsc : scopes.length = P.terms.val.length := hT.1
  have hop : ∀ j, OriginPaths P c.origins.val[j]! :=
    origPaths_get P _ (fun j hj => hO.2.1 _ (List.getElem_mem hj))
  have og := og_terms inst P hn lists scopes c.syns.val c.paths.val c.origins.val hT hM hPL hO
  have term_og : ∀ (a : Usize) (dopt : Option Usize) (ty : Option program.Ty) (dn : Nat),
      MemberOK scopes c.syns.val a dopt ty → (∀ o, dopt = some o → dn = o.val) → ∀ t,
      (∀ t0, ty = some t0 → t = absTy t0) → (ty = none → Sem c.syns.val[a.val]! t) → ∀ ot,
      OSem P c.origins.val[a.val]! t ot → LemmaCore.Og (absProgram P) (oassign P c) dn [] (absTerm P a) ot := by
    intro a dopt ty dn hm hd t ht hnone ot hot
    have ha : a.val < P.terms.val.length := by have := hm.1; omega
    refine og a ha _ ha dn [] ⟨fun o ho => hd o (hm.2.2.1 o ho), fun b hb => by rw [hm.2.1] at hb; cases hb⟩ t ?_ ot hot
    cases hty : ty with
    | none => exact hnone hty
    | some t0 => rw [ht t0 hty]; exact hm.2.2.2 t0 hty
  have getdef : ∀ d (dd : LemmaCore.Def S program.ScalarKind), (absProgram P).defs[d]? = some dd →
      ∃ (du : Usize) (dd0 : program.Def), du.val = d ∧ P.defs.val[du.val]? = some dd0 ∧ dd = absDef P dd0 := by
    intro d dd hd
    obtain ⟨hdl, rfl⟩ := (abs_defs P d dd).1 hd
    obtain ⟨du, hdu⟩ := exists_usize d (by have := P.defs.property; omega)
    exact ⟨du, _, hdu, by simp [hdu, hdl], rfl⟩
  have get_param : ∀ (dd0 : program.Def) i pd, (absDef P dd0).params[i]? = some pd →
      ∃ (iu : Usize) (pd0 : program.ParamDecl), iu.val = i ∧ dd0.params.val[i]? = some pd0 ∧ pd = absParam P pd0 := by
    intro dd0 i pd hp
    simp only [absDef, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨pd0, h0, rfl⟩ := hp
    have hil : i < dd0.params.val.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨iu, hiu⟩ := exists_usize i (by have := dd0.params.property; omega)
    exact ⟨iu, pd0, hiu, h0, rfl⟩
  have get_result : ∀ (dd0 : program.Def) i rd, (absDef P dd0).results[i]? = some rd →
      ∃ (iu : Usize) (rd0 : program.ResultDecl), iu.val = i ∧ dd0.results.val[i]? = some rd0 ∧ rd = absResult P rd0 := by
    intro dd0 i rd hp
    simp only [absDef, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨rd0, h0, rfl⟩ := hp
    have hil : i < dd0.results.val.length := (List.getElem?_eq_some_iff.1 h0).1
    obtain ⟨iu, hiu⟩ := exists_usize i (by have := dd0.results.property; omega)
    exact ⟨iu, rd0, hiu, h0, rfl⟩
  have pdecl : ∀ (du iu : Usize) (dd0 : program.Def) (pd0 : program.ParamDecl), P.defs.val[du.val]? = some dd0 →
      dd0.params.val[iu.val]? = some pd0 → paramDecl P du iu = some pd0 := fun du iu dd0 pd0 h1 h2 => by
    simp [paramDecl, h1, h2]
  have rdecl : ∀ (du iu : Usize) (dd0 : program.Def) (rd0 : program.ResultDecl), P.defs.val[du.val]? = some dd0 →
      dd0.results.val[iu.val]? = some rd0 → resultDecl P du iu = some rd0 := fun du iu dd0 rd0 h1 h2 => by
    simp [resultDecl, h1, h2]
  refine ⟨fun d i => ?_, fun d i => ?_, fun d dd i r hd hr' => ?_, fun d dd i pd hd hpd => ?_,
    fun d dd i r hd hr' => ?_, fun d dd i pd t hd hpd ht => ?_,
    fun d dd i pd F sz fam hd hpd hty hfam => ?_, fun d dd i pd rd hd hpd hk => ?_,
    fun d dd g t hd hgt => ?_, ?_⟩
  · -- result origins are local
    simp only [oassign, oassignL]
    split
    · split
      · exact oshape_outside_local P (hop _) _
      · trivial
    · trivial
  · -- declared origins are local
    simp only [oassign, oassignL]
    split
    · next dd0 hdd0 =>
      split
      · next pd0 hpd0 =>
        obtain ⟨du, hdu⟩ := exists_usize d (by have := (List.getElem?_eq_some_iff.1 hdd0).1; have := P.defs.property; omega)
        subst hdu
        have hmem := List.mem_of_getElem? hpd0
        exact declOrig_local P _ pd0 (hE.declPaths pd0 (hE.declOK hdd0 hmem).1) ((hPO du dd0 hdd0).1 pd0 hmem).1 _
      · trivial
    · trivial
  · -- results claim an origin for their measures
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, rd0, rfl, hrd0, rfl⟩ := get_result dd0 i r hr'
    have hrd := rdecl du iu dd0 rd0 hdd0 hrd0
    show LemmaCore.Measured (absTy rd0.ty) ((oassignL P c.paths.val c.origins.val).res du.val iu.val)
    rw [oassign_res P _ _ hrd]
    exact measured_oshape P _ rd0.ty (outside_not_any _)
      (fun f s hb => (hPO du dd0 hdd0).2.1 rd0 (List.mem_of_getElem? hrd0) f s hb)
  · -- parameters claim an origin for their measures
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
    have hmem := List.mem_of_getElem? hpd0
    show LemmaCore.Measured (absTy pd0.ty) ((oassignL P c.paths.val c.origins.val).par du.val iu.val)
    rw [oassign_par P _ _ (pdecl du iu dd0 pd0 hdd0 hpd0)]
    exact measured_oshape P _ pd0.ty (declOrig_not_any _ _ _)
      (declOrig_not_owned P _ pd0 (hE.declOK hdd0 hmem).1)
  · -- result bodies have their origins
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, rd0, rfl, hrd0, rfl⟩ := get_result dd0 i r hr'
    have hm := (hM.results du dd0 hdd0 rd0 (List.mem_of_getElem? hrd0)).2
    have hrd := rdecl du iu dd0 rd0 hdd0 hrd0
    show LemmaCore.Og _ _ _ _ (absTerm P rd0.body) ((oassignL P c.paths.val c.origins.val).res du.val iu.val)
    rw [oassign_res P _ _ hrd]
    exact og_fits (fits_outside _) (fun hb ha => (outside_static_loose _ hb ha).elim) (term_og rd0.body (some du) (some rd0.ty) du.val hm (fun o h => by cases h; rfl)
      (absTy rd0.ty) (fun t0 h => by cases h; rfl) (fun h => by cases h)) _ (Or.inr rfl)
  · -- defaults have their parameter's origin
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
    have hmem := List.mem_of_getElem? hpd0
    simp only [absParam, Option.map_eq_some_iff] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    have hm := (hM.params du dd0 hdd0 pd0 hmem).2.2.1 a ha
    have hfit := ((hPO du dd0 hdd0).1 pd0 hmem).2 a ha
    show LemmaCore.Og _ _ _ _ (absTerm P a) ((oassignL P c.paths.val c.origins.val).par du.val iu.val)
    rw [oassign_par P _ _ (pdecl du iu dd0 pd0 hdd0 hpd0)]
    exact og_fits hfit (fun hb _ => (declOrig_not_loose _ _ _ hb).elim) (term_og a (some du) (some pd0.ty) du.val hm (fun o h => by cases h; rfl)
      (absTy pd0.ty) (fun t0 h => by cases h; rfl) (fun h => by cases h)) _ (Or.inr rfl)
  · -- request values are sized by their declared origin
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
    have hmem := List.mem_of_getElem? hpd0
    have hty' : absTy pd0.ty = .measure F sz := hty.resolve_right (absTy_not_mrange pd0.ty F sz)
    obtain ⟨hl0, f, hb, rfl⟩ := absTy_measure hty'
    simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff] at hfam
    obtain ⟨fam0, hfam0, rfl⟩ := hfam
    show LemmaCore.OWeak _ ((oassignL P c.paths.val c.origins.val).par du.val iu.val)
    rw [oassign_par P _ _ (pdecl du iu dd0 pd0 hdd0 hpd0), hty']
    have hin := (hE.declOK hdd0 hmem).1
    unfold declOrigL
    rw [hb]
    unfold LemmaCore.reqOrig
    simp only [absParam]
    cases ho : pd0.origin with
    | none =>
      simp only [hfam0, Option.map_none, absFamily_static]
      cases staticL fam0 <;> exact .refl _
    | some o =>
      simp only [Option.map_some, oshape, leafShape, absSizer]
      have hol : o.val < P.terms.val.length := by have := hin.2 o ho; have := hPL.1; omega
      rw [absPath_eq P _ hPL hkids o hol]
      exact .refl _
  · -- the rows of a rows parameter fit its origin
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    obtain ⟨iu, pd0, rfl, hpd0, rfl⟩ := get_param dd0 i pd hpd
    have hmem := List.mem_of_getElem? hpd0
    obtain ⟨-, hkind, -, -, -⟩ := hM.params du dd0 hdd0 pd0 hmem
    simp only [absParam] at hk
    rcases hkk : pd0.kind with _ | _ | rd0
    · rw [hkk] at hk; cases hk
    · rw [hkk] at hk; cases hk
    · unfold KindOK at hkind
      rw [hkk] at hk hkind
      simp only [absKind, LemmaCore.ParamKind.rows.injEq] at hk
      subst hk
      obtain ⟨-, hl1, ds, hb, hds⟩ := hkind
      show LemmaCore.RowsOT _ ((oassignL P c.paths.val c.origins.val).par du.val iu.val)
      rw [oassign_par P _ _ (pdecl du iu dd0 pd0 hdd0 hpd0)]
      have hdo : declOrigL P c.paths.val pd0 = .Inst := by simp [declOrigL, hb]
      rw [hdo]
      simp [oshape, absTy, hl1, hb, absBase, ids, hds, wrap, instShape, LemmaCore.RowsOT]
  · -- provider bindings are judged at their implicit's origin type
    obtain ⟨du, dd0, rfl, hdd0, rfl⟩ := getdef d dd hd
    simp only [absDef, List.mem_map] at hgt
    obtain ⟨pv, hpv, he⟩ := hgt
    cases he
    obtain ⟨ig, hig, hm⟩ := hM.providers du dd0 hdd0 pv hpv
    rw [impOT_of P hig]
    exact og_fitsW ((hPO du dd0 hdd0).2.2 pv hpv) (term_og pv.2 (some du) (some ig.ty) du.val hm
      (fun o h => by cases h; rfl) (absTy ig.ty) (fun t0 h => by cases h; rfl) (fun h => by cases h)) _
      (Or.inr rfl)
  · -- globals are judged at their implicit's origin type
    intro g t ty hgt
    simp only [absProgram, List.getElem?_map, Option.map_eq_some_iff] at hgt
    obtain ⟨ig, hig, he⟩ := hgt
    have hgl : g < P.implicits.val.length := (List.getElem?_eq_some_iff.1 hig).1
    obtain ⟨gu, hgu⟩ := exists_usize g (by have := P.implicits.property; omega)
    subst hgu
    rcases hroot : ig.root with _ | _ | a
    · rw [hroot] at he; simp [absRoot] at he
    · rw [hroot] at he; simp [absRoot] at he
    · rw [hroot] at he
      simp only [absRoot, Prod.mk.injEq, LemmaCore.RootBinding.global.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hm := hM.implicits ig (List.mem_of_getElem? hig)
      rw [hroot] at hm
      rw [impOT_of P hig]
      exact og_fitsW (hGO gu ig a hig hroot) (term_og a none (some ig.ty) C.root hm (fun o h => by cases h)
        (absTy ig.ty) (fun t0 h => by cases h; rfl) (fun h => by cases h)) _ (Or.inr rfl)

/-- The operands of a kept measure operation in an accepted program (`check.keep_step`,
`CORE.md` 6.3): every operand that is exactly a measure of a family with a dynamic unit, other
than a rounding step that is a literal in a unit with a literal scale, has the origin of the
kept operand `tk`, or one of them has every origin (it vetoes). Every term is judged at the
origin type of its origin (`og_terms`), and terms of the same origin have the same origin
type (`oshape_same`), so such an operand is judged at the kept operand's origin: a step in a
dynamic unit is sized by the instance that sizes the operand. -/
theorem check_keep_operands (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (c : check.Checked) (h : check.check inst P = ok (.Ok c)) (j : Nat) (hj : j < P.terms.val.length)
    {op : program.Op} {ts : alloc.vec.Vec Usize} {k : Usize} {w : Option Usize}
    (ht : P.terms.val[j] = .Mop op ts (.Keep k) w) :
    ∃ tk, ts.val[k.val]? = some tk ∧
      ∀ a ∈ ts.val, KeepArgL P c.syns.val c.origins.val op c.origins.val[tk.val]! a := by
  obtain ⟨r, hr, hri⟩ := check_spec inst hl P
  rw [h] at hr
  simp only [ok.injEq] at hr
  obtain ⟨lists, scopes, F, B, hll, hT, hM, hFm, hFN, hFR, hpas, hS, hH, hRe, hPR, hBn, hR, hPL, hO, hPO, hGO⟩ :=
    hri c hr.symm
  obtain ⟨o, hloc, -, -, -⟩ := hO.2.2 j hj hj
  rw [ht] at hloc
  obtain ⟨tk, htk, -, -, hargs⟩ := hloc
  exact ⟨tk, htk, hargs⟩

end LemmaVerified
