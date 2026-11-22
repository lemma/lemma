import LemmaVerified.CheckerAbs

/-!
# Proof 2: accepted terms are typed and ranked

By strong induction on term ids, from what the checker establishes per term:
`typed_terms` derives `LemmaCore.Typed` and `ranked_terms` derives `LemmaCore.Bnd` for
every term, in every context that binds its free binders at their types (`CtxT`) and
bounds (`CtxR`). Terms are shared, so the facts of a term hold in every such context.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- The element type of binder `b`: the element type of its list. -/
def bty (syns : List check.Syn) (lists : List (Option Usize)) (b : Nat) : LTy :=
  match lists[b]? with
  | some (some l) => (bTyL syns[l.val]!).getD .bool
  | _ => .bool

/-- The bound of binder `b`: the bound of its list. -/
def bnd (needs : List Usize) (lists : List (Option Usize)) (b : Nat) : Nat :=
  match lists[b]? with
  | some (some l) => (needs[l.val]!).val
  | _ => 0

/-- A typing context for term `t`: of its definition, binding its free binders. -/
def CtxT (scopes : List check.Scope) (syns : List check.Syn) (lists : List (Option Usize))
    (Γ : LemmaCore.TyCtx program.ScalarKind) (t : Nat) : Prop :=
  (∀ d, scopes[t]!.owner = some d → Γ.def_ = d.val) ∧
    ∀ b ∈ scopes[t]!.free.val, LemmaCore.lookup Γ.binders.reverse b.val = some (bty syns lists b.val)

/-- A ranking context for term `t`: binding its free binders, at the strict bounds
`needs` of their lists. -/
def CtxR (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn)
    (lists : List (Option Usize)) (needs : List Usize) (Γ : LemmaCore.RCtx program.ScalarKind) (t : Nat) : Prop :=
  ∀ b ∈ scopes[t]!.free.val,
    LemmaCore.lookup Γ.reverse b.val = some (bnd needs lists b.val, bty syns lists b.val, rowB P lists b)

theorem lookup_rev_push {α : Type} (l : List (Nat × α)) (b x : Nat) (v : α) :
    LemmaCore.lookup (l ++ [(b, v)]).reverse x = if b = x then some v else LemmaCore.lookup l.reverse x := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, LemmaCore.lookup_cons]

section Ctx
variable {P : program.Program S} {scopes : List check.Scope} {syns : List check.Syn} {lists : List (Option Usize)}
variable {term : program.Term S} {t : Nat}

theorem ctxT_child (hS : ScopeOK P (scopes.take t) term t scopes[t]!) {Γ : LemmaCore.TyCtx program.ScalarKind}
    (h : CtxT scopes syns lists Γ t) (k : Kid) (hk : k ∈ kidsOf term) (hn : k.2 = none) :
    CtxT scopes syns lists Γ k.1.val := by
  have hlt := hS.lt k hk
  refine ⟨fun d hd => h.1 d (hS.owner k hk d (by rwa [take_get! _ _ _ hlt])), fun b hb => ?_⟩
  exact h.2 b (hS.free k hk b (by rwa [take_get! _ _ _ hlt]) (by rw [hn]; simp))

theorem ctxT_body (hS : ScopeOK P (scopes.take t) term t scopes[t]!) {Γ : LemmaCore.TyCtx program.ScalarKind}
    (h : CtxT scopes syns lists Γ t) (k : Kid) (hk : k ∈ kidsOf term) (b : Usize) (hb : k.2 = some b) :
    CtxT scopes syns lists (Γ.push b.val (bty syns lists b.val)) k.1.val := by
  have hlt := hS.lt k hk
  refine ⟨fun d hd => h.1 d (hS.owner k hk d (by rwa [take_get! _ _ _ hlt])), fun x hx => ?_⟩
  simp only [LemmaCore.TyCtx.push]
  rw [lookup_rev_push]
  by_cases hbx : b.val = x.val
  · simp only [hbx, ↓reduceIte]
  · simp only [hbx, ↓reduceIte]
    have hne : k.2 ≠ some x := by rw [hb]; intro he; exact hbx (by cases he; rfl)
    exact h.2 x (hS.free k hk x (by rwa [take_get! _ _ _ hlt]) hne)

theorem ctxR_child {needs : List Usize} (hS : ScopeOK P (scopes.take t) term t scopes[t]!)
    {Γ : LemmaCore.RCtx program.ScalarKind}
    (h : CtxR P scopes syns lists needs Γ t) (k : Kid) (hk : k ∈ kidsOf term) (hn : k.2 = none) :
    CtxR P scopes syns lists needs Γ k.1.val := by
  have hlt := hS.lt k hk
  exact fun b hb => h b (hS.free k hk b (by rwa [take_get! _ _ _ hlt]) (by rw [hn]; simp))

theorem ctxR_body {needs : List Usize} (hS : ScopeOK P (scopes.take t) term t scopes[t]!)
    {Γ : LemmaCore.RCtx program.ScalarKind}
    (h : CtxR P scopes syns lists needs Γ t) (k : Kid) (hk : k ∈ kidsOf term) (b : Usize) (hb : k.2 = some b) :
    CtxR P scopes syns lists needs
      (Γ.push b.val (bnd needs lists b.val) (bty syns lists b.val) (rowB P lists b)) k.1.val := by
  have hlt := hS.lt k hk
  intro x hx
  simp only [LemmaCore.RCtx.push]
  rw [lookup_rev_push]
  by_cases hbx : b.val = x.val
  · have hbx' : b = x := (usize_eq_iff _ _).2 hbx
    subst hbx'
    simp only [↓reduceIte]
  · simp only [hbx, ↓reduceIte]
    have hne : k.2 ≠ some x := by rw [hb]; intro he; exact hbx (by cases he; rfl)
    exact h x (hS.free k hk x (by rwa [take_get! _ _ _ hlt]) hne)

end Ctx

/-- The model's `rowList` of a term is the checker's `row_list`. -/
theorem rowList_abs (P : program.Program S) (n : Nat) (l : Usize) (hl : l.val < P.terms.val.length) :
    LemmaCore.rowList (absProgram P) (absT P (n + 1) l) = rowL P l := by
  rw [absT_succ P n l hl]
  unfold rowL
  rw [List.getElem?_eq_getElem hl]
  generalize P.terms.val[l.val] = tm
  cases tm
  case Rows d i =>
    simp only [absNode, LemmaCore.rowList, absProgram, List.getElem?_map, paramDecl]
    cases hd : P.defs.val[d.val]? with
    | none => rfl
    | some dd =>
      simp only [Option.map_some, Option.bind_some, absDef, List.getElem?_map]
      cases hp : dd.params.val[i.val]? with
      | none => rfl
      | some pd =>
        simp only [Option.map_some, absParam]
        cases pd.kind <;> cases pd.default <;> rfl
  all_goals rfl

/-- The binder type of a list operator's binder is its list's element type. -/
theorem bty_listOp {syns : List check.Syn} {lists : List (Option Usize)} {t : Nat} {l b : Usize}
    {te : program.Ty} (h : ListOp (syns.take t) lists l b te) (hl : l.val < t) :
    bty syns lists b.val = absTy te := by
  obtain ⟨-, h2, h3, -⟩ := h
  simp only [bty, h2]
  rw [take_get! _ _ _ hl] at h3
  rw [h3]
  rfl

theorem bnd_listOp {needs : List Usize} {syns : List check.Syn} {lists : List (Option Usize)} {t : Nat}
    {l b : Usize} {te : program.Ty} (h : ListOp (syns.take t) lists l b te) :
    bnd needs lists b.val = (needs[l.val]!).val := by
  obtain ⟨-, h2, -, -⟩ := h
  simp only [bnd, h2]

/-! ## Lookups in the abstract program -/

theorem abs_def_get (P : program.Program S) {d : Nat} {dd : program.Def} (h : P.defs.val[d]? = some dd) :
    (absProgram P).defs[d]? = some (absDef P dd) := by
  simp [absProgram, h]

theorem abs_param_get (P : program.Program S) {dd : program.Def} {i : Nat} {pd : program.ParamDecl}
    (h : dd.params.val[i]? = some pd) : (absDef P dd).params[i]? = some (absParam P pd) := by
  simp [absDef, h]

theorem abs_result_get (P : program.Program S) {dd : program.Def} {i : Nat} {rd : program.ResultDecl}
    (h : dd.results.val[i]? = some rd) : (absDef P dd).results[i]? = some (absResult P rd) := by
  simp [absDef, h]

theorem abs_implTy_get (P : program.Program S) {g : Nat} {ig : program.Implicit}
    (h : P.implicits.val[g]? = some ig) : LemmaCore.implTy (absProgram P) g = some (absTy ig.ty) := by
  simp [LemmaCore.implTy, absProgram, h]

theorem abs_family_get (P : program.Program S) {f : Nat} {fam : program.Family S}
    (h : P.families.val[f]? = some fam) : (absProgram P).families[f]? = some (absFamily P fam) := by
  simp [absProgram, h]

theorem absFamily_static (P : program.Program S) (fam : program.Family S) :
    (absFamily P fam).static = staticL fam := by
  simp only [LemmaCore.Family.static, absFamily, staticL, List.all_map]
  congr 1
  funext sc
  cases sc <;> rfl

theorem absFamily_units_len (P : program.Program S) (fam : program.Family S) :
    (absFamily P fam).units.length = fam.units.val.length := by
  simp [absFamily]

theorem absFamily_term (P : program.Program S) (fam : program.Family S) (u : Nat) (t : LemmaCore.Term S)
    (h : (absFamily P fam).units[u]? = some (.term t)) : ∃ a, fam.units.val[u]? = some (.Term a) ∧ t = absTerm P a := by
  simp only [absFamily, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨sc, hsc, he⟩ := h
  cases sc with
  | Lit x => cases he
  | Term a => cases he; exact ⟨a, hsc, rfl⟩

theorem absFamily_lit (P : program.Program S) (fam : program.Family S) (u : Nat) (x : S)
    (h : (absFamily P fam).units[u]? = some (.lit x)) : fam.units.val[u]? = some (.Lit x) := by
  simp only [absFamily, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨sc, hsc, he⟩ := h
  cases sc with
  | Lit y => cases he; exact hsc
  | Term a => cases he

theorem paramDecl_split {P : program.Program S} {d i : Usize} {pd : program.ParamDecl}
    (h : paramDecl P d i = some pd) : ∃ dd, P.defs.val[d.val]? = some dd ∧ dd.params.val[i.val]? = some pd := by
  simp only [paramDecl, Option.bind_eq_some_iff] at h
  exact h

theorem resultDecl_split {P : program.Program S} {d i : Usize} {rd : program.ResultDecl}
    (h : resultDecl P d i = some rd) : ∃ dd, P.defs.val[d.val]? = some dd ∧ dd.results.val[i.val]? = some rd := by
  simp only [resultDecl, Option.bind_eq_some_iff] at h
  exact h

theorem inst_defs_sem {s : check.Syn} {ds : alloc.vec.Vec Usize} (h : check.inst_defs s = ok (some ds)) :
    Sem s (.inst (ids ds)) := by
  obtain ⟨r, hr, hri⟩ := inst_defs_spec s
  rw [h] at hr
  simp only [ok.injEq] at hr
  exact hri ds hr.symm

theorem mem_ids {d : Nat} {ds : alloc.vec.Vec Usize} (h : d ∈ ids ds) : ∃ x ∈ ds.val, x.val = d := by
  simp only [ids, List.mem_map] at h
  exact h

theorem names_in (P : program.Program S) (scopes : List check.Scope) (syns : List check.Syn)
    (hM : MembersOK P scopes syns) (d : Usize) (dd : program.Def) (hdd : P.defs.val[d.val]? = some dd) :
    NamesIn P dd :=
  ⟨fun pd hpd => (hM.params d dd hdd pd hpd).1, fun rd hrd => (hM.results d dd hdd rd hrd).1⟩

theorem zip_typed {α β : Type} {l1 : List α} {l2 : List β} {R : α → β → Prop}
    (h : ∀ k (h1 : k < l1.length) (h2 : k < l2.length), R l1[k] l2[k]) : ∀ p ∈ l1.zip l2, R p.1 p.2 := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.getElem_zip]
  exact h k (by simp at hk; omega) (by simp at hk; omega)

end LemmaVerified
