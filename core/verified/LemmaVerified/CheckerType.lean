import LemmaVerified.CheckerMeas

/-!
# Proof 2: what typing a term establishes

`TLocal` states, per term constructor, what `check.type_term` establishes when it
accepts term `t` with synthesized type `syn`, in terms of the meaning of the types
(`Sem`) of its children. `type_term_spec` proves it, and that `type_term` returns `ok`
whenever the children come before the term.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S X : Type}

/-- What the checker assumes of the primitive scalar type: its kind and operator
typing always return. -/
structure LawfulScalar (inst : program.Scalar S) : Prop where
  kind : ∀ s, ∃ k, inst.kind s = ok k
  op_type : ∀ o a, ∃ r, inst.op_type o a = ok r
  is_one : ∀ s, ∃ b, inst.is_one s = ok b

@[simp] theorem reject_eq (T : Type) (site : check.Site) (reason : check.Reason) :
    check.reject T site reason = ok (.Err ⟨site, reason⟩) := rfl


def paramDecl (P : program.Program S) (d i : Usize) : Option program.ParamDecl :=
  (P.defs.val[d.val]?).bind (fun dd => dd.params.val[i.val]?)

def resultDecl (P : program.Program S) (d i : Usize) : Option program.ResultDecl :=
  (P.defs.val[d.val]?).bind (fun dd => dd.results.val[i.val]?)

/-- A list operator with list `l` and binder `b` whose elements have type `te`. -/
def ListOp (syns : List check.Syn) (lists : List (Option Usize)) (l b : Usize) (te : program.Ty) : Prop :=
  b.val < lists.length ∧ lists[b.val]? = some (some l) ∧ bTyL syns[l.val]! = some (absTy te) ∧
    Sem syns[l.val]! (.list (absTy te))

/-- `o` applied to arguments of types `args` has a result of type `fty`. -/
def OpIs (inst : program.Scalar S) (o : program.Op) (args : List program.Ty) (fty : program.Ty) : Prop :=
  ∃ (s : Slice program.Ty) (r : program.Ty), s.val = args ∧ inst.op_type o s = ok (some r) ∧ absTy r = absTy fty

/-- What typing a fold establishes, beyond its list. -/
def FoldLocal (inst : program.Scalar S) (syns : List check.Syn) (syn : check.Syn) (body : Usize)
    (zero : Option S) : program.FoldKind → Prop
  | .Count => ∀ ty, Sem syn ty → ty = .scalar .Number
  | .Any => Sem syns[body.val]! .bool ∧ ∀ ty, Sem syn ty → ty = .bool
  | .All => Sem syns[body.val]! .bool ∧ ∀ ty, Sem syn ty → ty = .bool
  | .Min => ∃ fty, Sem syns[body.val]! (absTy fty) ∧ OrdL (absTy fty) ∧ ∀ ty, Sem syn ty → ty = absTy fty
  | .Max => ∃ fty, Sem syns[body.val]! (absTy fty) ∧ OrdL (absTy fty) ∧ ∀ ty, Sem syn ty → ty = absTy fty
  | .Sum => ∃ fty, Sem syns[body.val]! (absTy fty) ∧ OpIs inst .Add [fty, fty] fty ∧
      (∃ z k, zero = some z ∧ absTy fty = .scalar k ∧ inst.kind z = ok k) ∧
      ∀ ty, Sem syn ty → ty = absTy fty
  | .Avg => ∃ fty, Sem syns[body.val]! (absTy fty) ∧ OpIs inst .Add [fty, fty] fty ∧
      OpIs inst .Div [fty, numberTy] fty ∧ ∀ ty, Sem syn ty → ty = absTy fty
  | .Product => ∃ fty, Sem syns[body.val]! (absTy fty) ∧ OpIs inst .Mul [fty, fty] fty ∧
      ∀ ty, Sem syn ty → ty = absTy fty

/-- A literal of an application sized by the instance it binds (`LemmaCore.CalleeLit`): a
number in a unit of a family the callee `d` owns, for a parameter of a measure type of
that family. -/
def CalleeOK (inst : program.Scalar S) (P : program.Program S) (dd : program.Def) (d : Usize)
    (c : program.CalleeLit S) : Prop :=
  ∃ fam pd s, UnitOf P c.family c.unit fam ∧ inst.kind c.n = ok .Number ∧ fam.owner = d ∧
    dd.params.val[c.param.val]? = some pd ∧ absTy pd.ty = .measure c.family.val s

/-- What typing a measure operation establishes of its result, from the operand types
`args` and the primitive's result type `rt`. -/
def MopLocal (P : program.Program S) (syns : List check.Syn) (syn : check.Syn)
    (args : List program.Ty) (rt : program.Ty) : program.MRes → Option Usize → Prop
  | .Plain, w => w = none ∧ ∀ ty, Sem syn ty → ty = absTy rt
  | .Keep k, w => w = none ∧ absTy rt = .scalar .Number ∧ ∃ F s,
      (args.map absTy)[k.val]? = some (.measure F s) ∧ ∀ ty, Sem syn ty → ty = .measure F s
  | .Loose u, w => w = none ∧ absTy rt = .scalar .Number ∧ ∃ f fam,
      LemmaCore.measFamTy (args.map absTy) = some f.val ∧ (UnitOf P f u fam ∧ LitUnit fam u) ∧
      ∀ ty, Sem syn ty → ty = .measure f.val false
  | .Fresh g u o, w => absTy rt = .scalar .Number ∧ ∃ fam, UnitOf P g u fam ∧ OwnLocal syns fam o w ∧
      ∀ ty, Sem syn ty → ty = .measure g.val true

/-- The result of a fold over measures of family `f` and sizedness `s`: the elements' type
(`keep`), or not sized in a unit of the family with a literal scale (`loose`). -/
def SumLocal (P : program.Program S) (syn : check.Syn) (f : Usize) (s : Bool) : program.MRes → Prop
  | .Keep _ => ∀ ty, Sem syn ty → ty = .measure f.val s
  | .Loose u => (∃ fam, UnitOf P f u fam ∧ LitUnit fam u) ∧ ∀ ty, Sem syn ty → ty = .measure f.val false
  | _ => False

/-- What typing a fold over measures establishes, beyond its list and body. -/
def isKeepB : program.MRes → Bool
  | .Keep _ => true
  | _ => false

/-- Term `z` is a literal of family `f` in the unit `check.fallback_unit` gives. -/
def ZeroIn (inst : program.Scalar S) (P : program.Program S) (f z : Usize) : Prop :=
  ∃ fam u n own w, P.families.val[f.val]? = some fam ∧ check.fallback_unit inst fam = ok u ∧
    P.terms.val[z.val]? = some (.MeasLit n f u own w)

def MfoldLocal (inst : program.Scalar S) (P : program.Program S) (syns : List check.Syn) (syn : check.Syn)
    (f : Usize) (s : Bool) : program.FoldKind → program.MRes → Option Usize → Prop
  | .Min, r, z => z = none ∧ SumLocal P syn f s r
  | .Max, r, z => z = none ∧ SumLocal P syn f s r
  | .Sum, r, z => (∃ zc, z = some zc ∧ (∃ zt, P.terms.val[zc.val]? = some zt ∧ isMeasLitP zt = true) ∧
      (∃ sz, Sem syns[zc.val]! (.measure f.val sz) ∧ (isKeepB r = true → sz = true)) ∧ ZeroIn inst P f zc) ∧
      SumLocal P syn f s r
  | .Avg, r, z => z = none ∧ SumLocal P syn f s r
  | _, _, _ => False

/-- What `type_term` establishes when it gives term `t` the synthesized type `syn`. -/
def TLocal (inst : program.Scalar S) (P : program.Program S) (syns : List check.Syn)
    (lists : List (Option Usize)) (t : Nat) (syn : check.Syn) : program.Term S → Prop
  | .Lit (.Bool _) => ∀ ty, Sem syn ty → ty = .bool
  | .Lit (.Scalar s) => ∃ k, inst.kind s = ok k ∧ ∀ ty, Sem syn ty → ty = .scalar k
  | .Veto _ => True
  | .Param d i => ∃ pd, paramDecl P d i = some pd ∧ ∀ ty, Sem syn ty → ty = absTy pd.ty
  | .Result d i => ∃ rd, resultDecl P d i = some rd ∧ ∀ ty, Sem syn ty → ty = absTy rd.ty
  | .Rows d i => ∃ pd rd, paramDecl P d i = some pd ∧ pd.kind = .Rows rd ∧
      ∀ ty, Sem syn ty → ty = absTy pd.ty
  | .Bound b => ∃ l te, b.val < lists.length ∧ lists[b.val]? = some (some l) ∧ l.val < t ∧
      bTyL syns[l.val]! = some (absTy te) ∧ ∀ ty, Sem syn ty → ty = absTy te
  | .Implicit g => ∃ ig, P.implicits.val[g.val]? = some ig ∧ ∀ ty, Sem syn ty → ty = absTy ig.ty
  | .Project r f => f.val < P.names.val.length ∧ ∃ ds fty,
      check.inst_defs syns[r.val]! = ok (some ds) ∧ ds.val ≠ [] ∧
      (∀ d ∈ ds.val, ∃ dd fld fty', P.defs.val[d.val]? = some dd ∧
        check.field_of dd f = ok (some fld) ∧ FieldIs dd f (some fld) ∧
        fieldTyOf dd fld = some fty' ∧ absTy fty' = absTy fty) ∧
      ∀ ty, Sem syn ty → ty = absTy fty
  | .Apply d _ args provides callees => ∃ dd, P.defs.val[d.val]? = some dd ∧
      (∀ a ∈ args.val, ∃ pd, dd.params.val[a.1.val]? = some pd ∧ Sem syns[a.2.val]! (absTy pd.ty)) ∧
      (∀ a ∈ provides.val, ∃ ig, P.implicits.val[a.1.val]? = some ig ∧
        Sem syns[a.2.val]! (absTy ig.ty)) ∧
      (∀ ty, Sem syn ty → ∃ es, ty = .inst es ∧ d.val ∈ es) ∧
      ∀ c ∈ callees.val, CalleeOK inst P dd d c
  | .Select key cands => (∃ k, Sem syns[key.val]! (.scalar k)) ∧
      ∀ ty, Sem syn ty → ∀ c ∈ cands.val, Sem syns[c.2.val]! ty
  | .Op o ts => (∃ (args : alloc.vec.Vec program.Ty) (r : program.Ty), args.val.length = ts.val.length ∧
      (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns[(ts.val[k]).val]! (absTy args.val[k])) ∧
      inst.op_type o (alloc.vec.Vec.deref args) = ok (some r) ∧ ∀ ty, Sem syn ty → ty = absTy r) ∨
      (ts.val ≠ [] ∧ ∀ c ∈ ts.val, ∀ ty, Sem syns[c.val]! ty)
  | .And ts => (∀ c ∈ ts.val, Sem syns[c.val]! .bool) ∧ ∀ ty, Sem syn ty → ty = .bool
  | .Or ts => (∀ c ∈ ts.val, Sem syns[c.val]! .bool) ∧ ∀ ty, Sem syn ty → ty = .bool
  | .Choose d bs => (∀ b ∈ bs.val, Sem syns[b.1.val]! .bool) ∧
      ∀ ty, Sem syn ty → Sem syns[d.val]! ty ∧ ∀ b ∈ bs.val, Sem syns[b.2.val]! ty
  | .IsVeto _ => ∀ ty, Sem syn ty → ty = .bool
  | .ListLit ts => ∀ ty, Sem syn ty → ∃ te, ty = .list te ∧ ∀ c ∈ ts.val, Sem syns[c.val]! te
  | .EmptyList => ∀ ty, Sem syn ty → ∃ te, ty = .list te
  | .Map l b body => ∃ te, ListOp syns lists l b te ∧
      ∀ ty, Sem syn ty → ∃ u, ty = .list u ∧ Sem syns[body.val]! u
  | .Fold k l b body z => ∃ te, ListOp syns lists l b te ∧ FoldLocal inst syns syn body z k
  | .Filter l b body => ∃ te, ListOp syns lists l b te ∧ Sem syns[body.val]! .bool ∧
      ∀ ty, Sem syn ty → ty = .list (absTy te)
  | .Sort l b body _ => ∃ te, ListOp syns lists l b te ∧ (∃ kty, Sem syns[body.val]! kty ∧ OrdL kty) ∧
      ∀ ty, Sem syn ty → ty = .list (absTy te)
  | .Find l b body => ∃ te, ListOp syns lists l b te ∧ Sem syns[body.val]! .bool ∧
      ∀ ty, Sem syn ty → ty = absTy te
  | .First l => ∀ ty, Sem syn ty → Sem syns[l.val]! (.list ty)
  | .Last l => ∀ ty, Sem syn ty → Sem syns[l.val]! (.list ty)
  | .Top l c => Sem syns[c.val]! (.scalar .Number) ∧
      ∀ ty, Sem syn ty → Sem syns[l.val]! ty ∧ ∃ te, ty = .list te
  | .Append l r => ∀ ty, Sem syn ty → Sem syns[l.val]! ty ∧ Sem syns[r.val]! ty ∧ ∃ te, ty = .list te
  | .MeasLit n f u o w => ∃ fam, UnitOf P f u fam ∧ inst.kind n = ok .Number ∧
      ((looseLitB fam u o w = true ∧ ∀ ty, Sem syn ty → ty = .measure f.val false) ∨
        (OwnLocal syns fam o w ∧ ∀ ty, Sem syn ty → ty = .measure f.val true))
  | .Conv e f u b => ∃ fam s, UnitOf P f u fam ∧ Sem syns[e.val]! (.measure f.val s) ∧
      (∀ a, fam.units.val[u.val]? = some (.Term a) → s = true) ∧
      ∀ ty, Sem syn ty → ty = if b then .scalar .Number else .measure f.val s
  | .Mop o ts r w => ∃ (args bases : alloc.vec.Vec program.Ty) (rt : program.Ty),
      args.val.length = ts.val.length ∧
      (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns[(ts.val[k]).val]! (absTy args.val[k])) ∧
      LemmaCore.OneFam (absOp o) (args.val.map absTy) ∧ bases.val = args.val.map baseTyP ∧
      inst.op_type o (alloc.vec.Vec.deref bases) = ok (some rt) ∧ MopLocal P syns syn args.val rt r w
  | .Mfold k l b body r z => ∃ te f s, ListOp syns lists l b te ∧ Sem syns[body.val]! (.measure f.val s) ∧
      MfoldLocal inst P syns syn f s k r z

/-! ## Helpers -/

theorem bool_sem (ty : LTy) : Sem ⟨0#usize, .Exact .Bool⟩ ty ↔ ty = .bool := by
  simp [Sem, wrap, absBase]

theorem require_bool_spec (c : Usize) (syns : Slice check.Syn) (hc : c.val < syns.val.length) :
    ∃ r, check.require_bool c syns = ok r ∧ (r = .Ok () → Sem syns.val[c.val]! .bool) := by
  obtain ⟨b, hb, hi⟩ := fits_spec syns.val[c.val] ⟨0#usize, .Bool⟩
  rw [get!_eq _ _ hc]
  cases b with
  | true =>
    refine ⟨_, by simp only [check.require_bool, slice_index syns c hc, check.bool_ty, hb, bind_ok]; rfl,
      fun _ => ?_⟩
    simpa [absTy, wrap, absBase] using hi rfl
  | false =>
    exact ⟨_, by simp only [check.require_bool, slice_index syns c hc, check.bool_ty, hb, bind_ok]; rfl,
      fun h => by simp at h⟩

/-- A `sort` key has an ordered type: a key with every type has number. -/
theorem require_ordered_key_spec (c : Usize) (syns : Slice check.Syn) (hc : c.val < syns.val.length) :
    ∃ r, check.require_ordered_key c syns = ok r ∧
      (r = .Ok () → ∃ kty, Sem syns.val[c.val]! kty ∧ OrdL kty) := by
  rw [get!_eq _ _ hc]
  have hpick : ordTyP (pickP syns.val[c.val]) = true → ∃ kty, Sem syns.val[c.val] kty ∧ OrdL kty :=
    fun h => ⟨_, sem_pick _, ordTyP_abs h⟩
  unfold check.require_ordered_key
  by_cases h0 : syns.val[c.val].lists = 0#usize
  · cases hf : syns.val[c.val].flex with
    | Any =>
      refine ⟨_, by simp [slice_index syns c hc, h0, is_any_eq, hf]; rfl, fun _ => ?_⟩
      refine ⟨.scalar .Number, ?_, by simp [OrdL, kindOrdered]⟩
      simp only [Sem, hf, h0]
      exact ⟨.scalar .Number, rfl⟩
    | Exact b =>
      cases ho : ordTyP (pickP syns.val[c.val]) with
      | false => exact ⟨_, by simp [slice_index syns c hc, h0, is_any_eq, hf, pick_eq, ordered_ty_eq, ho]; rfl,
          fun h => by cases h⟩
      | true => exact ⟨_, by simp [slice_index syns c hc, h0, is_any_eq, hf, pick_eq, ordered_ty_eq, ho]; rfl,
          fun _ => hpick ho⟩
    | AtLeast ds =>
      cases ho : ordTyP (pickP syns.val[c.val]) with
      | false => exact ⟨_, by simp [slice_index syns c hc, h0, is_any_eq, hf, pick_eq, ordered_ty_eq, ho]; rfl,
          fun h => by cases h⟩
      | true => exact ⟨_, by simp [slice_index syns c hc, h0, is_any_eq, hf, pick_eq, ordered_ty_eq, ho]; rfl,
          fun _ => hpick ho⟩
  · cases ho : ordTyP (pickP syns.val[c.val]) with
    | false => exact ⟨_, by simp [slice_index syns c hc, h0, pick_eq, ordered_ty_eq, ho]; rfl,
        fun h => by cases h⟩
    | true => exact ⟨_, by simp [slice_index syns c hc, h0, pick_eq, ordered_ty_eq, ho]; rfl,
        fun _ => hpick ho⟩

theorem join_step_ok (acc : check.Syn) (c t : Usize) (syns : Slice check.Syn) (hc : c.val < syns.val.length) :
    ∃ r, check.join_step (.Ok acc) c t syns = ok r ∧
      ∀ s, r = .Ok s → ∀ ty, Sem s ty → Sem acc ty ∧ Sem syns.val[c.val]! ty := by
  obtain ⟨r, hr, hi⟩ := join_spec acc syns.val[c.val] t
  rw [get!_eq _ _ hc]
  cases r with
  | Err e => exact ⟨_, by simp [check.join_step, slice_index syns c hc, hr]; rfl, fun s h => by cases h⟩
  | Ok o =>
    cases o with
    | none => exact ⟨_, by simp [check.join_step, slice_index syns c hc, hr]; rfl, fun s h => by simp at h⟩
    | some s =>
      exact ⟨_, by simp [check.join_step, slice_index syns c hc, hr]; rfl,
        fun s' h => by cases h; exact hi s rfl⟩

@[simp] theorem join_step_err (e : check.Rejection) (c t : Usize) (syns : Slice check.Syn) :
    check.join_step (.Err e) c t syns = ok (.Err e) := by
  simp [check.join_step]

theorem decl_get (P : program.Program S) (d i : Usize) (hd : d.val < P.defs.val.length)
    (hi : i.val < P.defs.val[d.val].params.val.length) :
    paramDecl P d i = some P.defs.val[d.val].params.val[i.val] := by
  simp [paramDecl, hd, hi]

theorem param_decl_spec (P : program.Program S) (d i t : Usize) :
    ∃ r, check.param_decl P d i t = ok r ∧ ∀ pd, r = .Ok pd → paramDecl P d i = some pd := by
  unfold check.param_decl
  by_cases hd : P.defs.val.length ≤ d.val
  · exact ⟨_, by simp [hd]; rfl, fun pd h => by simp at h⟩
  · have hd' : d.val < P.defs.val.length := by omega
    by_cases hi : P.defs.val[d.val].params.val.length ≤ i.val
    · exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hi]; rfl, fun pd h => by simp at h⟩
    · have hi' : i.val < P.defs.val[d.val].params.val.length := by omega
      refine ⟨_, by simp [hd, vec_index_usize _ _ hd', hi, vec_index_usize _ _ hi']; rfl, fun pd h => ?_⟩
      cases h
      exact decl_get P d i hd' hi'

theorem type_result_spec (P : program.Program S) (d i t : Usize) :
    ∃ r, check.type_result P d i t = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ rd, resultDecl P d i = some rd ∧ ∀ ty, Sem syn ty → ty = absTy rd.ty := by
  unfold check.type_result
  by_cases hd : P.defs.val.length ≤ d.val
  · exact ⟨_, by simp [hd]; rfl, fun pd h => by simp at h⟩
  · have hd' : d.val < P.defs.val.length := by omega
    by_cases hi : P.defs.val[d.val].results.val.length ≤ i.val
    · exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hi]; rfl, fun pd h => by simp at h⟩
    · have hi' : i.val < P.defs.val[d.val].results.val.length := by omega
      refine ⟨_, by simp [hd, vec_index_usize _ _ hd', hi, vec_index_usize _ _ hi', syn_of_ty_eq]; rfl,
        fun syn h => ?_⟩
      cases h
      exact ⟨_, by simp [resultDecl, hd', hi'], fun ty h => (sem_syn_of_ty _ ty).1 h⟩

theorem type_param_spec (P : program.Program S) (d i t : Usize) :
    ∃ r, (do
      let r ← check.param_decl P d i t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let t1 ← program.Ty.Insts.CoreCloneClone.clone val.ty
        let s ← check.syn_of_ty t1
        ok (core.result.Result.Ok s)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          check.Syn (core.convert.FromSame check.Rejection) residual) = ok r ∧
      ∀ syn, r = .Ok syn → ∃ pd, paramDecl P d i = some pd ∧ ∀ ty, Sem syn ty → ty = absTy pd.ty := by
  obtain ⟨r, hr, hi⟩ := param_decl_spec P d i t
  cases r with
  | Err e => exact ⟨_, by simp [hr]; rfl, fun syn h => by cases h⟩
  | Ok pd =>
    exact ⟨_, by simp [hr, syn_of_ty_eq]; rfl, fun syn h => by
      cases h; exact ⟨pd, hi pd rfl, fun ty h => (sem_syn_of_ty _ ty).1 h⟩⟩

theorem type_rows_spec (P : program.Program S) (d i t : Usize) :
    ∃ r, check.type_rows P d i t = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ pd rd, paramDecl P d i = some pd ∧ pd.kind = .Rows rd ∧ ∀ ty, Sem syn ty → ty = absTy pd.ty := by
  unfold check.type_rows
  obtain ⟨r, hr, hi⟩ := param_decl_spec P d i t
  cases r with
  | Err e => exact ⟨_, by simp [hr]; rfl, fun syn h => by cases h⟩
  | Ok pd =>
    rcases hk : pd.kind with _ | _ | rd
    · exact ⟨_, by simp [hr, hk]; rfl, fun syn h => by simp at h⟩
    · exact ⟨_, by simp [hr, hk]; rfl, fun syn h => by simp at h⟩
    · exact ⟨_, by simp [hr, hk, syn_of_ty_eq]; rfl, fun syn h => by
        cases h; exact ⟨pd, rd, hi pd rfl, hk, fun ty h => (sem_syn_of_ty _ ty).1 h⟩⟩

theorem type_bound_spec (b t : Usize) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (hlen : syns.val.length = t.val) :
    ∃ r, check.type_bound b t syns lists = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ l te, b.val < lists.val.length ∧ lists.val[b.val]? = some (some l) ∧ l.val < t.val ∧
        bTyL syns.val[l.val]! = some (absTy te) ∧ ∀ ty, Sem syn ty → ty = absTy te := by
  unfold check.type_bound
  by_cases hb : lists.val.length ≤ b.val
  · exact ⟨_, by simp [hb]; rfl, fun syn h => by simp at h⟩
  · have hb' : b.val < lists.val.length := by omega
    rcases he : lists.val[b.val] with _ | l
    · exact ⟨_, by simp [hb, slice_index lists b hb', he]; rfl, fun syn h => by simp at h⟩
    · by_cases hl : t.val ≤ l.val
      · exact ⟨_, by simp [hb, slice_index lists b hb', he, hl]; rfl, fun syn h => by simp at h⟩
      · have hl' : l.val < syns.val.length := by omega
        obtain ⟨r, hr, hi⟩ := binder_ty_spec syns.val[l.val]
        cases r with
        | none => exact ⟨_, by simp [hb, slice_index lists b hb', he, hl, slice_index syns l hl', hr]; rfl,
            fun syn h => by simp at h⟩
        | some te =>
          refine ⟨_, by simp [hb, slice_index lists b hb', he, hl, slice_index syns l hl', hr, syn_of_ty_eq]; rfl,
            fun syn h => ?_⟩
          cases h
          refine ⟨l, te, hb', by simp [hb', he], by omega, by rw [get!_eq _ _ hl']; exact (hi te rfl).1,
            fun ty h => (sem_syn_of_ty _ ty).1 h⟩

theorem type_implicit_spec (P : program.Program S) (g t : Usize) :
    ∃ r, check.type_implicit P g t = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ ig, P.implicits.val[g.val]? = some ig ∧ ∀ ty, Sem syn ty → ty = absTy ig.ty := by
  unfold check.type_implicit
  by_cases hg : P.implicits.val.length ≤ g.val
  · exact ⟨_, by simp [hg]; rfl, fun syn h => by simp at h⟩
  · have hg' : g.val < P.implicits.val.length := by omega
    refine ⟨_, by simp [hg, vec_index_usize _ _ hg', syn_of_ty_eq]; rfl, fun syn h => ?_⟩
    cases h
    exact ⟨_, by simp [hg'], fun ty h => (sem_syn_of_ty _ ty).1 h⟩

/-- The fields of the definitions so far all have type `fty`. -/
def FieldsOK (P : program.Program S) (f : Usize) (ds : List Usize) (fty : program.Ty) : Prop :=
  ∀ d ∈ ds, ∃ dd fld fty', P.defs.val[d.val]? = some dd ∧
    check.field_of dd f = ok (some fld) ∧ FieldIs dd f (some fld) ∧
    fieldTyOf dd fld = some fty' ∧ absTy fty' = absTy fty

theorem project_step_ok (found : Option program.Ty) (P : program.Program S) (d f t : Usize) :
    ∃ r, check.project_step (.Ok found) P d f t = ok r ∧ ∀ o, r = .Ok o →
      ∃ ty, o = some ty ∧ (∀ ty0, found = some ty0 → absTy ty = absTy ty0) ∧
        FieldsOK P f [d] ty := by
  unfold check.project_step
  by_cases hd : P.defs.val.length ≤ d.val
  · exact ⟨_, by simp [hd]; rfl, fun o h => by simp at h⟩
  · have hd' : d.val < P.defs.val.length := by omega
    obtain ⟨r, hr, hi⟩ := field_ty_spec P.defs.val[d.val] f
    cases r with
    | none => exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr]; rfl, fun o h => by simp at h⟩
    | some ty =>
      obtain ⟨fld, hfo, hfi, hft⟩ := hi ty rfl
      have hfd : FieldsOK P f [d] ty := by
        intro d' hd2
        simp only [List.mem_singleton] at hd2
        subst hd2
        exact ⟨_, fld, ty, by simp [hd'], hfo, hfi, hft, rfl⟩
      cases found with
      | none =>
        exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr]; rfl, fun o h => by
          cases h; exact ⟨ty, rfl, fun ty0 h => (by cases h), hfd⟩⟩
      | some prev =>
        obtain ⟨b, hb, hbi⟩ := ty_eq_spec prev ty
        cases b with
        | false => exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr, hb]; rfl, fun o h => by simp at h⟩
        | true =>
          refine ⟨_, by simp [hd, vec_index_usize _ _ hd', hr, hb]; rfl, fun o h => ?_⟩
          cases h
          refine ⟨prev, rfl, fun ty0 h => by cases h; rfl, fun d' hd2 => ?_⟩
          obtain ⟨dd, fld', fty', h1, h2, h3, h4, h5⟩ := hfd d' hd2
          exact ⟨dd, fld', fty', h1, h2, h3, h4, by rw [h5, hbi rfl]⟩

@[simp] theorem project_step_err (e : check.Rejection) (P : program.Program S) (d f t : Usize) :
    check.project_step (.Err e) P d f t = ok (.Err e) := by
  simp [check.project_step]

theorem project_ty_spec (P : program.Program S) (ds : Slice Usize) (f t : Usize) :
    ∃ r, check.project_ty P ds f t = ok r ∧ ∀ ty, r = .Ok ty → ds.val ≠ [] ∧ FieldsOK P f ds.val ty := by
  unfold check.project_ty check.project_ty_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.project_ty_loop.body P f t p.1 p.2) ds id
    (fun i o => (o = none ↔ i = 0) ∧ ∀ ty, o = some ty → FieldsOK P f (ds.val.take i) ty)
    (by
      intro i o hi ⟨h0, h1⟩
      obtain ⟨r, hr, hv⟩ := project_step_ok o P ds.val[i] f t
      refine ⟨r, by simp [check.project_ty_loop.body, next_lt ds i hi, hr], fun o' h => ?_⟩
      obtain ⟨ty, rfl, hprev, hfd⟩ := hv o' h
      refine ⟨by simp, fun ty' h' => ?_⟩
      cases h'
      intro d hd
      rcases (mem_take_succ ds.val i hi d).1 hd with hd | rfl
      · cases ho : o with
        | none => rw [ho] at h0; have := h0.1 rfl; subst this; simp at hd
        | some ty0 =>
          obtain ⟨dd, fld, fty', a1, a2, a3, a4, a5⟩ := h1 ty0 ho d hd
          exact ⟨dd, fld, fty', a1, a2, a3, a4, by rw [a5, hprev ty0 ho]⟩
      · exact hfd _ (List.mem_singleton_self _))
    (by intro i e hi; exact ⟨e, by simp [check.project_ty_loop.body, next_lt ds i hi]⟩)
    (by intro i st hi; simp [check.project_ty_loop.body, next_ge ds i hi])
    none ⟨by simp, fun ty h => by cases h⟩
  cases r with
  | Err e => exact ⟨_, by simp [hl]; rfl, fun ty h => by cases h⟩
  | Ok o =>
    obtain ⟨h0, h1⟩ := hr o rfl
    cases o with
    | none => exact ⟨_, by simp [hl]; rfl, fun ty h => by simp at h⟩
    | some ty =>
      refine ⟨_, by simp [hl]; rfl, fun ty' h => ?_⟩
      cases h
      refine ⟨fun he => ?_, by simpa [List.take_of_length_le (Nat.le_refl _)] using h1 ty rfl⟩
      have := h0.2 (by simp [he])
      cases this

theorem type_project_spec (P : program.Program S) (r f t : Usize) (syns : Slice check.Syn)
    (hr : r.val < syns.val.length) :
    ∃ x, check.type_project P r f t syns = ok x ∧ ∀ syn, x = .Ok syn →
      f.val < P.names.val.length ∧ ∃ ds fty,
        check.inst_defs syns.val[r.val]! = ok (some ds) ∧ ds.val ≠ [] ∧
        FieldsOK P f ds.val fty ∧ ∀ ty, Sem syn ty → ty = absTy fty := by
  unfold check.type_project
  by_cases hf : P.names.val.length ≤ f.val
  · exact ⟨_, by simp [hf]; rfl, fun syn h => by simp at h⟩
  · obtain ⟨o, ho, hoi⟩ := inst_defs_spec syns.val[r.val]
    cases o with
    | none => exact ⟨_, by simp [hf, slice_index syns r hr, ho]; rfl, fun syn h => by simp at h⟩
    | some ds =>
      obtain ⟨x, hx, hxi⟩ := project_ty_spec P (alloc.vec.Vec.deref ds) f t
      cases x with
      | Err e => exact ⟨_, by simp [hf, slice_index syns r hr, ho, hx]; rfl, fun syn h => by cases h⟩
      | Ok fty =>
        refine ⟨_, by simp [hf, slice_index syns r hr, ho, hx, syn_of_ty_eq]; rfl, fun syn h => ?_⟩
        cases h
        obtain ⟨hne, hfd⟩ := hxi fty rfl
        exact ⟨by omega, ds, fty, by rw [get!_eq _ _ hr]; exact ho, by simpa using hne,
          by simpa using hfd, fun ty h => (sem_syn_of_ty _ ty).1 h⟩

theorem type_args_spec (params : Slice program.ParamDecl) (args : Slice (Usize × Usize)) (t : Usize)
    (syns : Slice check.Syn) (hs : ∀ a ∈ args.val, a.2.val < syns.val.length) :
    ∃ r, check.type_args params args t syns = ok r ∧ (r = .Ok () →
      ∀ a ∈ args.val, ∃ pd, params.val[a.1.val]? = some pd ∧ Sem syns.val[a.2.val]! (absTy pd.ty)) := by
  unfold check.type_args check.type_args_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_args_loop.body params t syns p.1 p.2) args id
    (fun i _ => ∀ a ∈ args.val.take i, ∃ pd, params.val[a.1.val]? = some pd ∧
      Sem syns.val[a.2.val]! (absTy pd.ty))
    (by
      intro i u hi h1
      rcases ha : args.val[i] with ⟨j, a⟩
      have hal : a.val < syns.val.length := by
        have := hs args.val[i] (List.getElem_mem hi); rw [ha] at this; exact this
      have step : ∃ r, check.arg_step (.Ok u) params (j, a) t syns = ok r ∧
          (r = .Ok () → ∃ pd, params.val[j.val]? = some pd ∧ Sem syns.val[a.val]! (absTy pd.ty)) := by
        unfold check.arg_step
        by_cases hj : params.val.length ≤ j.val
        · exact ⟨_, by simp [hj]; rfl, fun h => by simp at h⟩
        · have hj' : j.val < params.val.length := by omega
          obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[a.val] params.val[j.val].ty
          cases b with
          | false => exact ⟨_, by simp [hj, slice_index syns a hal, slice_index params j hj', hb]; rfl,
              fun h => by simp at h⟩
          | true => exact ⟨_, by simp [hj, slice_index syns a hal, slice_index params j hj', hb]; rfl,
              fun _ => ⟨params.val[j.val], by simp [hj'], by rw [get!_eq _ _ hal]; exact hbi rfl⟩⟩
      obtain ⟨r, hr, hri⟩ := step
      refine ⟨r, by simp [check.type_args_loop.body, next_lt args i hi, ha, hr], fun u' h => ?_⟩
      subst h
      intro x hx
      rcases (mem_take_succ args.val i hi x).1 hx with hx | rfl
      · exact h1 x hx
      · rw [ha]; exact hri rfl)
    (by intro i e hi; exact ⟨e, by simp [check.type_args_loop.body, next_lt args i hi, check.arg_step]⟩)
    (by intro i st hi; simp [check.type_args_loop.body, next_ge args i hi])
    () (by simp)
  exact ⟨r, hl, fun h => by simpa [List.take_of_length_le (Nat.le_refl _)] using hr () h⟩

theorem type_provides_spec (P : program.Program S) (provides : Slice (Usize × Usize)) (t : Usize)
    (syns : Slice check.Syn) (hs : ∀ a ∈ provides.val, a.2.val < syns.val.length) :
    ∃ r, check.type_provides P provides t syns = ok r ∧ (r = .Ok () →
      ∀ a ∈ provides.val, ∃ ig, P.implicits.val[a.1.val]? = some ig ∧
        Sem syns.val[a.2.val]! (absTy ig.ty)) := by
  unfold check.type_provides check.type_provides_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_provides_loop.body P t syns p.1 p.2) provides id
    (fun i _ => ∀ a ∈ provides.val.take i, ∃ ig, P.implicits.val[a.1.val]? = some ig ∧
      Sem syns.val[a.2.val]! (absTy ig.ty))
    (by
      intro i u hi h1
      rcases ha : provides.val[i] with ⟨g, a⟩
      have hal : a.val < syns.val.length := by
        have := hs provides.val[i] (List.getElem_mem hi); rw [ha] at this; exact this
      have step : ∃ r, check.provide_step (.Ok u) P (g, a) t syns = ok r ∧
          (r = .Ok () → ∃ ig, P.implicits.val[g.val]? = some ig ∧ Sem syns.val[a.val]! (absTy ig.ty)) := by
        unfold check.provide_step
        by_cases hg : P.implicits.val.length ≤ g.val
        · exact ⟨_, by simp [hg]; rfl, fun h => by simp at h⟩
        · have hg' : g.val < P.implicits.val.length := by omega
          obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[a.val] P.implicits.val[g.val].ty
          cases b with
          | false => exact ⟨_, by simp [hg, slice_index syns a hal, vec_index_usize _ _ hg', hb]; rfl,
              fun h => by simp at h⟩
          | true => exact ⟨_, by simp [hg, slice_index syns a hal, vec_index_usize _ _ hg', hb]; rfl,
              fun _ => ⟨P.implicits.val[g.val], by simp [hg'], by rw [get!_eq _ _ hal]; exact hbi rfl⟩⟩
      obtain ⟨r, hr, hri⟩ := step
      refine ⟨r, by simp [check.type_provides_loop.body, next_lt provides i hi, ha, hr], fun u' h => ?_⟩
      subst h
      intro x hx
      rcases (mem_take_succ provides.val i hi x).1 hx with hx | rfl
      · exact h1 x hx
      · rw [ha]; exact hri rfl)
    (by intro i e hi; exact ⟨e, by simp [check.type_provides_loop.body, next_lt provides i hi,
      check.provide_step]⟩)
    (by intro i st hi; simp [check.type_provides_loop.body, next_ge provides i hi])
    () (by simp)
  exact ⟨r, hl, fun h => by simpa [List.take_of_length_le (Nat.le_refl _)] using hr () h⟩

/-! ## Measures -/

theorem callee_step_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (d : Usize)
    (hd : d.val < P.defs.val.length) (c : program.CalleeLit S) (t : Usize) :
    ∃ r, check.callee_step inst (.Ok ()) P d c t = ok r ∧
      (r = .Ok () → CalleeOK inst P P.defs.val[d.val] d c) := by
  unfold check.callee_step
  simp only [branch_ok, bind_ok, vec_index _ _ hd]
  generalize hps : alloc.vec.Vec.deref P.defs.val[d.val].params = ps
  have hpsv : ps.val = P.defs.val[d.val].params.val := by rw [← hps]; simp
  by_cases hp : ps.val.length ≤ c.param.val
  · exact ⟨_, by simp [hp]; rfl, fun h => by cases h⟩
  · have hp' : c.param.val < ps.val.length := by omega
    obtain ⟨r1, hr1, hi1⟩ := unit_of_spec P c.family c.unit t
    cases r1 with
    | Err e => exact ⟨_, by simp [hp, hr1]; rfl, fun h => by cases h⟩
    | Ok fam =>
      obtain ⟨r2, hr2, hi2⟩ := require_number_spec inst hl.kind c.n t
      cases r2 with
      | Err e => exact ⟨_, by simp [hp, hr1, hr2]; rfl, fun h => by cases h⟩
      | Ok u =>
        by_cases ho : fam.owner = d
        · have ho' : fam.owner.val = d.val := by rw [ho]
          cases hm : measOfP ps.val[c.param.val].ty with
          | none =>
            exact ⟨_, by simp [hp, hr1, hr2, slice_index ps _ hp', measure_of_eq, hm]; rfl,
              fun h => by cases h⟩
          | some x =>
            obtain ⟨f, sz⟩ := x
            by_cases hf : f = c.family
            · subst hf
              refine ⟨_, by simp [hp, hr1, hr2, ho', slice_index ps _ hp', measure_of_eq, hm]; rfl, fun _ => ?_⟩
              refine ⟨fam, ps.val[c.param.val], sz, hi1 fam rfl, hi2 (by cases u; rfl), ho, ?_,
                measOfP_abs hm⟩
              rw [← hpsv]; exact List.getElem?_eq_getElem hp'
            · exact ⟨_, by simp [hp, hr1, hr2, slice_index ps _ hp', measure_of_eq, hm, hf]; rfl,
                fun h => by cases h⟩
        · have ho' : ¬ fam.owner.val = d.val := fun e => ho ((usize_eq_iff _ _).2 e)
          exact ⟨_, by simp [hp, hr1, hr2, ho']; rfl, fun h => by cases h⟩

@[simp] theorem callee_step_err (inst : program.Scalar S) (e : check.Rejection) (P : program.Program S)
    (d : Usize) (c : program.CalleeLit S) (t : Usize) :
    check.callee_step inst (.Err e) P d c t = ok (.Err e) := by
  simp [check.callee_step]

theorem type_callees_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (d : Usize) (hd : d.val < P.defs.val.length) (callees : Slice (program.CalleeLit S)) (t : Usize) :
    ∃ r, check.type_callees inst P d callees t = ok r ∧
      (r = .Ok () → ∀ c ∈ callees.val, CalleeOK inst P P.defs.val[d.val] d c) := by
  unfold check.type_callees check.type_callees_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl', hr⟩ := slice_result (fun p => check.type_callees_loop.body inst P d t p.1 p.2) callees id
    (fun i _ => ∀ c ∈ callees.val.take i, CalleeOK inst P P.defs.val[d.val] d c)
    (by
      intro i u hi h1
      obtain ⟨r, hr, hri⟩ := callee_step_spec inst hl P d hd callees.val[i] t
      cases u
      refine ⟨r, by simp [check.type_callees_loop.body, next_lt callees i hi, hr], fun u' h => ?_⟩
      intro c hc
      rcases (mem_take_succ callees.val i hi c).1 hc with hc | rfl
      · exact h1 c hc
      · exact hri (by cases u'; exact h))
    (by intro i e hi; exact ⟨e, by simp [check.type_callees_loop.body, next_lt callees i hi]⟩)
    (by intro i st hi; simp [check.type_callees_loop.body, next_ge callees i hi])
    () (by simp)
  exact ⟨r, hl', fun h => by simpa [List.take_of_length_le (Nat.le_refl _)] using hr () h⟩

theorem type_conv_spec (P : program.Program S) (e f u : Usize) (b : Bool) (t : Usize) (syns : Slice check.Syn)
    (he : e.val < syns.val.length) :
    ∃ r, check.type_conv P e f u b t syns = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ fam s, UnitOf P f u fam ∧ Sem syns.val[e.val]! (.measure f.val s) ∧
        (∀ a, fam.units.val[u.val]? = some (.Term a) → s = true) ∧
        ∀ ty, Sem syn ty → ty = if b then .scalar .Number else .measure f.val s := by
  unfold check.type_conv
  obtain ⟨o, ho, hoi⟩ := measure_in_spec syns.val[e.val] f
  cases o with
  | none => exact ⟨_, by simp [slice_index syns e he, ho]; rfl, fun syn h => by cases h⟩
  | some sz =>
    obtain ⟨r1, hr1, hi1⟩ := unit_of_spec P f u t
    cases r1 with
    | Err er => exact ⟨_, by simp [slice_index syns e he, ho, hr1]; rfl, fun syn h => by cases h⟩
    | Ok fam =>
      have hu := hi1 fam rfl
      have hsem : Sem syns.val[e.val]! (.measure f.val sz) := by rw [get!_eq _ _ he]; exact hoi sz rfl
      have hnum : ∀ ty, Sem ⟨0#usize, .Exact (.Scalar .Number)⟩ ty → ty = .scalar .Number := by
        intro ty hty; simpa [Sem, wrap, absBase] using hty
      have hsz : sz = false → isTermL (fam.units.val[u.val]'hu.2) = false →
          ∀ a, fam.units.val[u.val]? = some (.Term a) → sz = true := by
        intro _ hd a ha
        rw [List.getElem?_eq_getElem hu.2] at ha
        rw [Option.some.inj ha] at hd
        simp [isTermL] at hd
      cases sz with
      | true =>
        cases b with
        | true =>
          refine ⟨_, by simp [slice_index syns e he, ho, hr1, syn_of_ty_eq, numberTy]; rfl,
            fun syn h => ⟨fam, true, hu, hsem, fun _ _ => rfl, fun ty hty => ?_⟩⟩
          cases h; simpa using hnum ty hty
        | false =>
          refine ⟨_, by simp [slice_index syns e he, ho, hr1, check.measure_syn]; rfl,
            fun syn h => ⟨fam, true, hu, hsem, fun _ _ => rfl, fun ty hty => ?_⟩⟩
          cases h; simpa using (sem_measure f true ty).1 hty
      | false =>
        cases hd : isTermL (fam.units.val[u.val]'hu.2) with
        | true =>
          exact ⟨_, by simp [slice_index syns e he, ho, hr1, dynamic_unit_eq fam u hu.2, hd]; rfl,
            fun syn h => by cases h⟩
        | false =>
          cases b with
          | true =>
            have hx : check.type_conv P e f u true t syns = ok (.Ok ⟨0#usize, .Exact (.Scalar .Number)⟩) := by
              simp [check.type_conv, slice_index syns e he, ho, hr1, dynamic_unit_eq fam u hu.2, hd, syn_of_ty_eq, numberTy]
            refine ⟨_, by unfold check.type_conv at hx; exact hx, fun syn h => ⟨fam, false, hu, hsem, hsz rfl hd, fun ty hty => ?_⟩⟩
            cases h; simpa using hnum ty hty
          | false =>
            have hx : check.type_conv P e f u false t syns = ok (.Ok ⟨0#usize, .Exact (.Measure f false)⟩) := by
              simp [check.type_conv, slice_index syns e he, ho, hr1, dynamic_unit_eq fam u hu.2, hd, check.measure_syn]
            refine ⟨_, by unfold check.type_conv at hx; exact hx, fun syn h => ⟨fam, false, hu, hsem, hsz rfl hd, fun ty hty => ?_⟩⟩
            cases h; simpa using (sem_measure f false ty).1 hty

theorem number_result_spec (r : program.Ty) (w : Option Usize) (t : Usize) :
    ∃ x, check.number_result r w t = ok x ∧ (x = .Ok () → absTy r = .scalar .Number ∧ w = none) := by
  unfold check.number_result
  obtain ⟨b, hb, hbi⟩ := ty_eq_spec r numberTy
  cases b with
  | false => exact ⟨_, by simp [hb]; rfl, fun h => by cases h⟩
  | true =>
    cases w with
    | some c => exact ⟨_, by simp [hb]; rfl, fun h => by cases h⟩
    | none => exact ⟨_, by simp [hb]; rfl, fun _ => ⟨by rw [hbi rfl]; rfl, rfl⟩⟩

theorem keep_result_spec (args : Slice program.Ty) (k t : Usize) :
    ∃ x, check.keep_result args k t = ok x ∧ ∀ syn, x = .Ok syn → ∃ F s,
      (args.val.map absTy)[k.val]? = some (.measure F s) ∧ ∀ ty, Sem syn ty → ty = .measure F s := by
  unfold check.keep_result
  by_cases hk : args.val.length ≤ k.val
  · exact ⟨_, by simp [hk]; rfl, fun syn h => by cases h⟩
  · have hk' : k.val < args.val.length := by omega
    cases hm : measOfP args.val[k.val] with
    | none => exact ⟨_, by simp [hk, slice_index args k hk', measure_of_eq, hm]; rfl, fun syn h => by cases h⟩
    | some x =>
      obtain ⟨f, sz⟩ := x
      refine ⟨_, by simp [hk, slice_index args k hk', measure_of_eq, hm, check.measure_syn]; rfl,
        fun syn h => ⟨f.val, sz, ?_, fun ty hty => ?_⟩⟩
      · simp [List.getElem?_eq_getElem hk', measOfP_abs hm]
      · cases h; exact (sem_measure f sz ty).1 hty

theorem loose_result_spec (P : program.Program S) (args : Slice program.Ty) (u t : Usize) :
    ∃ x, check.loose_result P args u t = ok x ∧ ∀ syn, x = .Ok syn → ∃ f fam,
      LemmaCore.measFamTy (args.val.map absTy) = some f.val ∧ (UnitOf P f u fam ∧ LitUnit fam u) ∧
      ∀ ty, Sem syn ty → ty = .measure f.val false := by
  unfold check.loose_result
  cases hf : firstFamP args.val with
  | none => exact ⟨_, by simp [first_family_eq, hf]; rfl, fun syn h => by cases h⟩
  | some f =>
    obtain ⟨r, hr, hri⟩ := unit_of_spec P f u t
    cases r with
    | Err e => exact ⟨_, by simp [first_family_eq, hf, hr]; rfl, fun syn h => by cases h⟩
    | Ok fam =>
      have hu := hri fam rfl
      cases hd : isTermL (fam.units.val[u.val]'hu.2) with
      | true =>
        exact ⟨_, by simp [first_family_eq, hf, hr, dynamic_unit_eq fam u hu.2, hd]; rfl,
          fun syn h => by cases h⟩
      | false =>
        refine ⟨_, by simp [first_family_eq, hf, hr, dynamic_unit_eq fam u hu.2, hd, check.measure_syn]; rfl,
          fun syn h => ⟨f, fam, ?_, ⟨hu, litUnit_of hu.2 hd⟩, fun ty hty => ?_⟩⟩
        · have := firstFamP_abs args.val
          rw [hf] at this
          exact this.symm
        · cases h; exact (sem_measure f false ty).1 hty

theorem to_vec_single (d : Usize) :
    ∃ v, alloc.slice.Slice.to_vec core.clone.CloneUsize (Array.to_slice (Array.make 1#usize [d])) = ok v ∧
      v.val = [d] := by
  refine ⟨_, by simp [alloc.slice.Slice.to_vec, Slice.clone, list_clone_eq clone_usize_lawful]; rfl, ?_⟩
  simp [alloc.vec.Vec.val]

theorem type_apply_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (d : Usize)
    (args provides : Slice (Usize × Usize)) (callees : Slice (program.CalleeLit S))
    (t : Usize) (syns : Slice check.Syn) (ha : ∀ a ∈ args.val, a.2.val < syns.val.length)
    (hp : ∀ a ∈ provides.val, a.2.val < syns.val.length) :
    ∃ r, check.type_apply inst P d args provides callees t syns = ok r ∧ ∀ syn, r = .Ok syn →
      ∃ dd, P.defs.val[d.val]? = some dd ∧
      (∀ a ∈ args.val, ∃ pd, dd.params.val[a.1.val]? = some pd ∧ Sem syns.val[a.2.val]! (absTy pd.ty)) ∧
      (∀ a ∈ provides.val, ∃ ig, P.implicits.val[a.1.val]? = some ig ∧
        Sem syns.val[a.2.val]! (absTy ig.ty)) ∧
      (∀ ty, Sem syn ty → ∃ es, ty = .inst es ∧ d.val ∈ es) ∧
      ∀ c ∈ callees.val, CalleeOK inst P dd d c := by
  unfold check.type_apply
  by_cases hd : P.defs.val.length ≤ d.val
  · exact ⟨_, by simp [hd]; rfl, fun syn h => by simp at h⟩
  · have hd' : d.val < P.defs.val.length := by omega
    obtain ⟨r1, hr1, hi1⟩ := type_args_spec (alloc.vec.Vec.deref P.defs.val[d.val].params) args t syns ha
    cases r1 with
    | Err e => exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr1]; rfl, fun syn h => by cases h⟩
    | Ok u =>
      obtain ⟨r2, hr2, hi2⟩ := type_provides_spec P provides t syns hp
      cases r2 with
      | Err e => exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr1, hr2]; rfl, fun syn h => by cases h⟩
      | Ok u2 =>
        obtain ⟨r3, hr3, hi3⟩ := type_callees_spec inst hl P d hd' callees t
        cases r3 with
        | Err e => exact ⟨_, by simp [hd, vec_index_usize _ _ hd', hr1, hr2, hr3]; rfl, fun syn h => by cases h⟩
        | Ok u3 =>
          obtain ⟨v, hv, hvv⟩ := to_vec_single d
          refine ⟨_, by simp [hd, vec_index_usize _ _ hd', hr1, hr2, hr3, lift, hv]; rfl, fun syn h => ?_⟩
          cases h
          refine ⟨P.defs.val[d.val], by simp [hd'], by simpa using hi1 rfl, hi2 rfl, fun ty hty => ?_,
            hi3 (by cases u3; rfl)⟩
          obtain ⟨es, hes, hsub⟩ := hty
          exact ⟨es, by simpa [wrap] using hes, hsub _ (by simp [ids, hvv])⟩

theorem type_candidates_spec (cands : Slice (Option S × Usize)) (t : Usize) (syns : Slice check.Syn)
    (hs : ∀ c ∈ cands.val, c.2.val < syns.val.length) :
    ∃ r, check.type_candidates cands t syns = ok r ∧ ∀ syn, r = .Ok syn →
      ∀ ty, Sem syn ty → ∀ c ∈ cands.val, Sem syns.val[c.2.val]! ty := by
  unfold check.type_candidates check.type_candidates_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok, check.any_syn]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_candidates_loop.body t syns p.1 p.2) cands id
    (fun i acc => ∀ ty, Sem acc ty → ∀ c ∈ cands.val.take i, Sem syns.val[c.2.val]! ty)
    (by
      intro i acc hi h1
      rcases ha : cands.val[i] with ⟨o, c⟩
      have hcl : c.val < syns.val.length := by
        have := hs cands.val[i] (List.getElem_mem hi); rw [ha] at this; exact this
      obtain ⟨r, hr, hri⟩ := join_step_ok acc c t syns hcl
      refine ⟨r, by simp [check.type_candidates_loop.body, next_lt cands i hi, ha, hr], fun acc' h ty hty => ?_⟩
      obtain ⟨h2, h3⟩ := hri acc' h ty hty
      intro x hx
      rcases (mem_take_succ cands.val i hi x).1 hx with hx | rfl
      · exact h1 ty h2 x hx
      · rw [ha]; exact h3)
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.type_candidates_loop.body, next_lt cands i hi, bind_ok]
      rcases cands.val[i] with ⟨o, c⟩
      simp)
    (by intro i st hi; simp [check.type_candidates_loop.body, next_ge cands i hi])
    _ (by simp)
  exact ⟨r, hl, fun syn h ty hty c hc => hr syn h ty hty c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem type_select_spec (key : Usize) (cands : Slice (Option S × Usize)) (t : Usize) (syns : Slice check.Syn)
    (hk : key.val < syns.val.length) (hs : ∀ c ∈ cands.val, c.2.val < syns.val.length) :
    ∃ r, check.type_select key cands t syns = ok r ∧ ∀ syn, r = .Ok syn →
      (∃ k, Sem syns.val[key.val]! (.scalar k)) ∧ ∀ ty, Sem syn ty → ∀ c ∈ cands.val, Sem syns.val[c.2.val]! ty := by
  unfold check.type_select
  obtain ⟨b, hb, hbi⟩ := is_scalar_spec syns.val[key.val]
  cases b with
  | false => exact ⟨_, by simp [slice_index syns key hk, hb]; rfl, fun syn h => by simp at h⟩
  | true =>
    obtain ⟨r, hr, hri⟩ := type_candidates_spec cands t syns hs
    exact ⟨r, by simp [slice_index syns key hk, hb, hr], fun syn h =>
      ⟨by rw [get!_eq _ _ hk]; exact hbi rfl, hri syn h⟩⟩

theorem is_free_spec (s : check.Syn) :
    ∃ b, check.is_free s = ok b ∧ (b = true → s.lists.val = 0 ∧ s.flex = .Any) := by
  unfold check.is_free
  by_cases h0 : s.lists = 0#usize
  · cases hf : s.flex with
    | Any => exact ⟨true, by simp [h0, is_any_eq], fun _ => ⟨by rw [h0]; rfl, rfl⟩⟩
    | Exact b => exact ⟨false, by simp [h0, is_any_eq], fun h => by cases h⟩
    | AtLeast ds => exact ⟨false, by simp [h0, is_any_eq], fun h => by cases h⟩
  · exact ⟨false, by simp [h0], fun h => by cases h⟩

theorem sem_free (s : check.Syn) (h0 : s.lists.val = 0) (hf : s.flex = .Any) (ty : LTy) : Sem s ty := by
  simp only [Sem, hf, h0, wrap]
  exact ⟨ty, rfl⟩

/-- The fallback type of an operator's operands: none only when every operand has
every type. -/
theorem op_fallback_spec (ts : Slice Usize) (syns : Slice check.Syn)
    (hs : ∀ c ∈ ts.val, c.val < syns.val.length) :
    ∃ r, check.op_fallback ts syns = ok r ∧
      (r = none → ∀ c ∈ ts.val, syns.val[c.val]!.lists.val = 0 ∧ syns.val[c.val]!.flex = .Any) := by
  unfold check.op_fallback check.op_fallback_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hinv⟩ := slice_inv (fun p => check.op_fallback_loop.body syns p.1 p.2) ts id
    (fun i st => st = none → ∀ c ∈ ts.val.take i,
      syns.val[c.val]!.lists.val = 0 ∧ syns.val[c.val]!.flex = .Any)
    (by
      intro i st hi hinv
      have hc : ts.val[i].val < syns.val.length := hs _ (List.getElem_mem hi)
      have hf : ∃ r, check.fallback_step st syns.val[ts.val[i].val] = ok r ∧
          (r = none → st = none ∧ syns.val[ts.val[i].val].lists.val = 0 ∧
            syns.val[ts.val[i].val].flex = .Any) := by
        unfold check.fallback_step
        cases st with
        | some ty => exact ⟨_, rfl, fun h => by cases h⟩
        | none =>
          obtain ⟨b, hb, hbi⟩ := is_free_spec syns.val[ts.val[i].val]
          cases b with
          | true => exact ⟨none, by simp [hb], fun _ => ⟨rfl, hbi rfl⟩⟩
          | false => exact ⟨_, by simp [hb, pick_eq]; rfl, fun h => by cases h⟩
      obtain ⟨r, hr, hri⟩ := hf
      refine ⟨r, by simp [check.op_fallback_loop.body, next_lt ts i hi, slice_index syns _ hc, hr], ?_⟩
      intro hn c hcm
      obtain ⟨hst, h0, hf0⟩ := hri hn
      rcases (mem_take_succ ts.val i hi c).1 hcm with hcm | rfl
      · exact hinv hst c hcm
      · rw [get!_eq _ _ hc]; exact ⟨h0, hf0⟩)
    (by intro i st hi; simp [check.op_fallback_loop.body, next_ge ts i hi])
    0 none (fun _ c hc => by simp at hc) (Nat.zero_le _)
  exact ⟨st, hl, fun hn c hc => hinv hn c (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem op_args_spec (ts : Slice Usize) (syns : Slice check.Syn) (fallback : Option program.Ty) (t : Usize)
    (hs : ∀ c ∈ ts.val, c.val < syns.val.length) (hfb : fallback.isSome ∨ ts.val = []) :
    ∃ r, check.op_args ts syns fallback t = ok r ∧ ∀ args, r = .Ok args →
      args.val.length = ts.val.length ∧
      ∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns.val[(ts.val[k]).val]! (absTy args.val[k]) := by
  unfold check.op_args check.op_args_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.op_args_loop.body syns fallback t p.1 p.2) ts id
    (fun i (args : alloc.vec.Vec program.Ty) => args.val.length = i ∧
      ∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns.val[(ts.val[k]).val]! (absTy args.val[k]))
    (by
      intro i args hi ⟨hlen, h1⟩
      have hc : ts.val[i].val < syns.val.length := hs _ (List.getElem_mem hi)
      have step : ∃ r, check.op_arg_step (.Ok args) syns.val[ts.val[i].val] fallback t = ok r ∧
          ∀ args', r = .Ok args' → ∃ ty, args'.val = args.val ++ [ty] ∧
            Sem syns.val[ts.val[i].val] (absTy ty) := by
        unfold check.op_arg_step
        obtain ⟨b, hb, hbi⟩ := is_free_spec syns.val[ts.val[i].val]
        cases b with
        | true =>
          obtain ⟨h0, hf⟩ := hbi rfl
          cases fallback with
          | none =>
            exfalso
            rcases hfb with h | h
            · simp at h
            · simp [h] at hi
          | some ty =>
            obtain ⟨r, hr, hv⟩ := push_checked_spec args ty t
            exact ⟨r, by simp [hb, hr], fun a h => ⟨ty, hv a h, sem_free _ h0 hf _⟩⟩
        | false =>
          obtain ⟨r, hr, hv⟩ := push_checked_spec args (pickP syns.val[ts.val[i].val]) t
          exact ⟨r, by simp [hb, pick_eq, hr], fun a h => ⟨_, hv a h, sem_pick _⟩⟩
      obtain ⟨r, hr, hri⟩ := step
      refine ⟨r, by simp [check.op_args_loop.body, next_lt ts i hi, slice_index syns _ hc, hr], fun a' h => ?_⟩
      obtain ⟨ty, hv, hsem⟩ := hri a' h
      refine ⟨by simp [hv, hlen], fun k hk1 hk2 => ?_⟩
      have hk2' : k < args.val.length + 1 := by simpa [hv] using hk2
      by_cases hk : k < args.val.length
      · have := h1 k hk1 hk
        simp only [hv, List.getElem_append_left hk]
        exact this
      · have hke : k = i := by omega
        subst hke
        simp only [hv, List.getElem_append_right (Nat.le_of_not_lt hk)]
        simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
        rw [get!_eq _ _ hc]
        exact hsem)
    (by
      intro i e hi
      have hc : ts.val[i].val < syns.val.length := hs _ (List.getElem_mem hi)
      exact ⟨e, by simp [check.op_args_loop.body, next_lt ts i hi, slice_index syns _ hc, check.op_arg_step]⟩)
    (by intro i st hi; simp [check.op_args_loop.body, next_ge ts i hi])
    (alloc.vec.Vec.new _) ⟨by simp, fun k h1 h2 => by simp at h2⟩
  exact ⟨r, hl, fun args h => hr args h⟩

theorem type_op_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (o : program.Op) (ts : Slice Usize)
    (t : Usize) (syns : Slice check.Syn) (hs : ∀ c ∈ ts.val, c.val < syns.val.length) :
    ∃ r, check.type_op inst o ts t syns = ok r ∧ ∀ syn, r = .Ok syn →
      (∃ (args : alloc.vec.Vec program.Ty) (rt : program.Ty), args.val.length = ts.val.length ∧
      (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns.val[(ts.val[k]).val]! (absTy args.val[k])) ∧
      inst.op_type o (alloc.vec.Vec.deref args) = ok (some rt) ∧ ∀ ty, Sem syn ty → ty = absTy rt) ∨
      (ts.val ≠ [] ∧ ∀ c ∈ ts.val, ∀ ty, Sem syns.val[c.val]! ty) := by
  unfold check.type_op
  obtain ⟨fb, hfb, hfbn⟩ := op_fallback_spec ts syns hs
  /- The path through the operand types, when the fallback exists or there are no operands. -/
  have args_path : fb.isSome ∨ ts.val = [] →
      ∃ r, (do
        let r ← check.op_args ts syns fb t
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let o1 ← inst.op_type o s
          match o1 with
          | none => check.reject check.Syn (check.Site.Term t) check.Reason.OperatorType
          | some ty =>
            let s1 ← check.syn_of_ty ty
            ok (core.result.Result.Ok s1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            check.Syn (core.convert.FromSame check.Rejection) residual) = ok r ∧
        ∀ syn, r = .Ok syn →
          ∃ (args : alloc.vec.Vec program.Ty) (rt : program.Ty), args.val.length = ts.val.length ∧
          (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
            Sem syns.val[(ts.val[k]).val]! (absTy args.val[k])) ∧
          inst.op_type o (alloc.vec.Vec.deref args) = ok (some rt) ∧
          ∀ ty, Sem syn ty → ty = absTy rt := by
    intro hp
    obtain ⟨r, hr, hri⟩ := op_args_spec ts syns fb t hs hp
    cases r with
    | Err e => exact ⟨_, by simp [hr]; rfl, fun syn h => by cases h⟩
    | Ok args =>
      obtain ⟨hlen, hsem⟩ := hri args rfl
      obtain ⟨ro, hro⟩ := hl.op_type o (alloc.vec.Vec.deref args)
      cases ro with
      | none => exact ⟨_, by simp [hr, hro]; rfl, fun syn h => by simp at h⟩
      | some rt =>
        refine ⟨_, by simp [hr, hro, syn_of_ty_eq]; rfl, fun syn h => ?_⟩
        cases h
        exact ⟨args, rt, hlen, hsem, hro, fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  cases fb with
  | some ty =>
    obtain ⟨r, hr, hri⟩ := args_path (Or.inl rfl)
    refine ⟨r, ?_, fun syn h => Or.inl (hri syn h)⟩
    simp only [hfb, bind_ok, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
      ite_false]
    exact hr
  | none =>
    by_cases he : ts.val = []
    · obtain ⟨r, hr, hri⟩ := args_path (Or.inr he)
      have hlen : ts.length = 0 := by simp [Slice.length, he]
      refine ⟨r, ?_, fun syn h => Or.inl (hri syn h)⟩
      simp only [hfb, bind_ok, core.option.Option.is_none, Option.isNone_none, ite_true,
        core.slice.Slice.is_empty, hlen, decide_true]
      exact hr
    · have hlen : ¬ ts.length = 0 := by simpa [Slice.length] using he
      refine ⟨_, by simp [hfb, core.slice.Slice.is_empty, hlen, check.any_syn]; rfl, fun syn h => ?_⟩
      cases h
      refine Or.inr ⟨he, fun c hc ty => ?_⟩
      obtain ⟨h0, hf0⟩ := hfbn rfl c hc
      exact sem_free _ h0 hf0 ty

theorem type_junction_spec (ts : Slice Usize) (syns : Slice check.Syn)
    (hs : ∀ c ∈ ts.val, c.val < syns.val.length) :
    ∃ r, check.type_junction ts syns = ok r ∧ ∀ syn, r = .Ok syn →
      (∀ c ∈ ts.val, Sem syns.val[c.val]! .bool) ∧ ∀ ty, Sem syn ty → ty = .bool := by
  unfold check.type_junction check.type_junction_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_junction_loop.body syns p.1 p.2) ts id
    (fun i _ => ∀ c ∈ ts.val.take i, Sem syns.val[c.val]! .bool)
    (by
      intro i u hi h1
      have hc : ts.val[i].val < syns.val.length := hs _ (List.getElem_mem hi)
      obtain ⟨r, hr, hri⟩ := require_bool_spec ts.val[i] syns hc
      refine ⟨r, by simp [check.type_junction_loop.body, next_lt ts i hi, check.bool_step, hr], fun u' h => ?_⟩
      subst h
      intro x hx
      rcases (mem_take_succ ts.val i hi x).1 hx with hx | rfl
      · exact h1 x hx
      · exact hri rfl)
    (by intro i e hi; exact ⟨e, by simp [check.type_junction_loop.body, next_lt ts i hi, check.bool_step]⟩)
    (by intro i st hi; simp [check.type_junction_loop.body, next_ge ts i hi])
    () (by simp)
  cases r with
  | Err e => exact ⟨_, by simp [hl]; rfl, fun syn h => by cases h⟩
  | Ok u =>
    refine ⟨_, by simp [hl, check.bool_syn]; rfl, fun syn h => ?_⟩
    cases h
    exact ⟨by simpa [List.take_of_length_le (Nat.le_refl _)] using hr u rfl, fun ty h => (bool_sem ty).1 h⟩

theorem type_choose_spec (d : Usize) (bs : Slice (Usize × Usize)) (t : Usize) (syns : Slice check.Syn)
    (hd : d.val < syns.val.length)
    (hs : ∀ b ∈ bs.val, b.1.val < syns.val.length ∧ b.2.val < syns.val.length) :
    ∃ r, check.type_choose d bs t syns = ok r ∧ ∀ syn, r = .Ok syn →
      (∀ b ∈ bs.val, Sem syns.val[b.1.val]! .bool) ∧
      ∀ ty, Sem syn ty → Sem syns.val[d.val]! ty ∧ ∀ b ∈ bs.val, Sem syns.val[b.2.val]! ty := by
  unfold check.type_choose check.type_choose_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok,
    slice_index syns d hd, clone_syn]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_choose_loop.body t syns p.1 p.2) bs id
    (fun i acc => (∀ b ∈ bs.val.take i, Sem syns.val[b.1.val]! .bool) ∧
      ∀ ty, Sem acc ty → Sem syns.val[d.val]! ty ∧ ∀ b ∈ bs.val.take i, Sem syns.val[b.2.val]! ty)
    (by
      intro i acc hi ⟨h1, h2⟩
      rcases ha : bs.val[i] with ⟨c, b⟩
      have hcb := hs bs.val[i] (List.getElem_mem hi)
      rw [ha] at hcb
      obtain ⟨rb, hrb, hrbi⟩ := require_bool_spec c syns hcb.1
      cases rb with
      | Err e => exact ⟨_, by simp [check.type_choose_loop.body, next_lt bs i hi, ha, check.branch_step, hrb]; rfl,
          fun a h => by cases h⟩
      | Ok u =>
        obtain ⟨r, hr, hri⟩ := join_step_ok acc b t syns hcb.2
        refine ⟨r, by simp [check.type_choose_loop.body, next_lt bs i hi, ha, check.branch_step, hrb, hr],
          fun acc' h => ⟨fun x hx => ?_, fun ty hty => ?_⟩⟩
        · rcases (mem_take_succ bs.val i hi x).1 hx with hx | rfl
          · exact h1 x hx
          · rw [ha]; exact hrbi rfl
        · obtain ⟨h3, h4⟩ := hri acc' h ty hty
          obtain ⟨h5, h6⟩ := h2 ty h3
          refine ⟨h5, fun x hx => ?_⟩
          rcases (mem_take_succ bs.val i hi x).1 hx with hx | rfl
          · exact h6 x hx
          · rw [ha]; exact h4)
    (by
      intro i e hi
      refine ⟨e, ?_⟩
      simp only [check.type_choose_loop.body, next_lt bs i hi, bind_ok]
      rcases bs.val[i] with ⟨c, b⟩
      simp [check.branch_step])
    (by intro i st hi; simp [check.type_choose_loop.body, next_ge bs i hi])
    _ ⟨by simp, fun ty h => ⟨by rw [get!_eq _ _ hd]; exact h, by simp⟩⟩
  refine ⟨r, hl, fun syn h => ?_⟩
  obtain ⟨h1, h2⟩ := hr syn h
  simp only [List.take_of_length_le (Nat.le_refl _)] at h1 h2
  exact ⟨h1, h2⟩

theorem type_list_lit_spec (ts : Slice Usize) (t : Usize) (syns : Slice check.Syn)
    (hs : ∀ c ∈ ts.val, c.val < syns.val.length) :
    ∃ r, check.type_list_lit ts t syns = ok r ∧ ∀ syn, r = .Ok syn →
      ∀ ty, Sem syn ty → ∃ te, ty = .list te ∧ ∀ c ∈ ts.val, Sem syns.val[c.val]! te := by
  unfold check.type_list_lit check.type_list_lit_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok, check.any_syn]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.type_list_lit_loop.body t syns p.1 p.2) ts id
    (fun i acc => ∀ ty, Sem acc ty → ∀ c ∈ ts.val.take i, Sem syns.val[c.val]! ty)
    (by
      intro i acc hi h1
      have hc : ts.val[i].val < syns.val.length := hs _ (List.getElem_mem hi)
      obtain ⟨r, hr, hri⟩ := join_step_ok acc ts.val[i] t syns hc
      refine ⟨r, by simp [check.type_list_lit_loop.body, next_lt ts i hi, hr], fun acc' h ty hty => ?_⟩
      obtain ⟨h2, h3⟩ := hri acc' h ty hty
      intro x hx
      rcases (mem_take_succ ts.val i hi x).1 hx with hx | rfl
      · exact h1 ty h2 x hx
      · exact h3)
    (by intro i e hi; exact ⟨e, by simp [check.type_list_lit_loop.body, next_lt ts i hi]⟩)
    (by intro i st hi; simp [check.type_list_lit_loop.body, next_ge ts i hi])
    ⟨0#usize, .Any⟩ (by simp)
  cases r with
  | Err e => exact ⟨_, by simp [hl]; rfl, fun syn h => by cases h⟩
  | Ok acc =>
    obtain ⟨n, hn, hni⟩ := succ_spec acc.lists t
    cases n with
    | Err e => exact ⟨_, by simp [hl, hn]; rfl, fun syn h => by cases h⟩
    | Ok m =>
      refine ⟨_, by simp [hl, hn]; rfl, fun syn h ty hty => ?_⟩
      cases h
      have hm := hni m rfl
      obtain ⟨u, hu⟩ := sem_lists hty
      simp only at hu
      rw [hm, wrap] at hu
      refine ⟨wrap acc.lists.val u, hu, fun c hc => ?_⟩
      have hacc : Sem acc (wrap acc.lists.val u) := by
        unfold Sem at hty ⊢
        simp only at hty
        rcases hf : acc.flex with _ | b | ds <;> simp only [hf] at hty ⊢
        · exact ⟨u, rfl⟩
        · rw [hm, wrap] at hty
          exact (LemmaCore.Ty.list.inj (hu.symm.trans hty))
        · obtain ⟨es, hes, hsub⟩ := hty
          rw [hm, wrap] at hes
          exact ⟨es, LemmaCore.Ty.list.inj (hu.symm.trans hes), hsub⟩
      exact hr acc rfl _ hacc c (by rwa [List.take_of_length_le (Nat.le_refl _)])

theorem list_elem_spec (l b t : Usize) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (hl : l.val < syns.val.length) :
    ∃ r, check.list_elem l b t syns lists = ok r ∧ ∀ te, r = .Ok te → ListOp syns.val lists.val l b te := by
  unfold check.list_elem
  by_cases hb : lists.val.length ≤ b.val
  · exact ⟨_, by simp [hb]; rfl, fun te h => by simp at h⟩
  · have hb' : b.val < lists.val.length := by omega
    have hof : ∃ x, check.is_list_of lists.val[b.val] l = ok x ∧ (x = true → lists.val[b.val] = some l) := by
      unfold check.is_list_of
      rcases lists.val[b.val] with _ | l'
      · exact ⟨false, rfl, fun h => by cases h⟩
      · by_cases he : l' = l
        · subst he; exact ⟨true, by simp, fun _ => rfl⟩
        · exact ⟨false, by simp [he], fun h => by cases h⟩
    obtain ⟨x, hx, hxi⟩ := hof
    cases x with
    | false => exact ⟨_, by simp [hb, slice_index lists b hb', hx]; rfl, fun te h => by simp at h⟩
    | true =>
      obtain ⟨r, hr, hri⟩ := binder_ty_spec syns.val[l.val]
      cases r with
      | none => exact ⟨_, by simp [hb, slice_index lists b hb', hx, slice_index syns l hl, hr]; rfl,
          fun te h => by simp at h⟩
      | some te =>
        refine ⟨_, by simp [hb, slice_index lists b hb', hx, slice_index syns l hl, hr]; rfl, fun te' h => ?_⟩
        cases h
        obtain ⟨h1, h2⟩ := hri te rfl
        exact ⟨hb', by simp [hb', hxi rfl], by rw [get!_eq _ _ hl]; exact h1, by rw [get!_eq _ _ hl]; exact h2⟩

theorem list_syn_spec (ty : program.Ty) (t : Usize) :
    ∃ r, check.list_syn ty t = ok r ∧ ∀ syn, r = .Ok syn → ∀ u, Sem syn u → u = .list (absTy ty) := by
  unfold check.list_syn
  obtain ⟨n, hn, hni⟩ := succ_spec ty.lists t
  cases n with
  | Err e => exact ⟨_, by simp [hn]; rfl, fun syn h => by cases h⟩
  | Ok m =>
    refine ⟨_, by simp [hn]; rfl, fun syn h u hu => ?_⟩
    cases h
    simp only [Sem] at hu
    rw [hu, hni m rfl]
    rfl

theorem op_is_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (o : program.Op)
    (args : Slice program.Ty) (ty : program.Ty) :
    ∃ b, check.op_is inst o args ty = ok b ∧ (b = true → OpIs inst o args.val ty) := by
  unfold check.op_is
  obtain ⟨r, hr⟩ := hl.op_type o args
  cases r with
  | none => exact ⟨false, by simp [hr], fun h => by cases h⟩
  | some rt =>
    obtain ⟨b, hb, hbi⟩ := ty_eq_spec rt ty
    exact ⟨b, by simp [hr, hb], fun h => ⟨args, rt, rfl, hr, hbi h⟩⟩

theorem pair_val (a b : program.Ty) : (Array.to_slice (Array.make 2#usize [a, b])).val = [a, b] := by
  simp [Array.to_slice, Array.make]

theorem fold_ok_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (k : program.FoldKind)
    (ty : program.Ty) (zero : Option S) :
    ∃ b, check.fold_ok inst k ty zero = ok b ∧ (b = true →
      match k with
      | .Sum => OpIs inst .Add [ty, ty] ty ∧ ∃ z kd, zero = some z ∧ absTy ty = .scalar kd ∧ inst.kind z = ok kd
      | .Avg => OpIs inst .Add [ty, ty] ty ∧ OpIs inst .Div [ty, numberTy] ty
      | .Product => OpIs inst .Mul [ty, ty] ty
      | _ => True) := by
  unfold check.fold_ok
  cases k with
  | Sum =>
    obtain ⟨b, hb, hbi⟩ := op_is_spec inst hl .Add (Array.to_slice (Array.make 2#usize [ty, ty])) ty
    cases b with
    | false => exact ⟨false, by simp [lift, hb], fun h => by cases h⟩
    | true =>
      have hz : ∃ c, check.zero_fits inst zero ty = ok c ∧
          (c = true → ∃ z kd, zero = some z ∧ absTy ty = .scalar kd ∧ inst.kind z = ok kd) := by
        unfold check.zero_fits
        cases zero with
        | none => exact ⟨false, rfl, fun h => by cases h⟩
        | some z =>
          rcases ty with ⟨n, base⟩
          by_cases h0 : n = 0#usize
          · subst h0
            cases base with
            | Bool => exact ⟨false, by simp, fun h => by cases h⟩
            | Inst es => exact ⟨false, by simp, fun h => by cases h⟩
            | Measure f sz => exact ⟨false, by simp, fun h => by cases h⟩
            | Scalar kd =>
              obtain ⟨kz, hkz⟩ := hl.kind z
              obtain ⟨c, hc, hci⟩ := same_eq kd kz
              exact ⟨c, by simp [hkz, hc], fun h => ⟨z, kd, rfl, by simp [absTy, wrap, absBase],
                by rw [hkz, hci.1 h]⟩⟩
          · exact ⟨false, by simp [h0], fun h => by cases h⟩
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨c, by simp [lift, hb, hc], fun h => ⟨?_, hci h⟩⟩
      have := hbi rfl
      rwa [pair_val] at this
  | Avg =>
    obtain ⟨b, hb, hbi⟩ := op_is_spec inst hl .Add (Array.to_slice (Array.make 2#usize [ty, ty])) ty
    cases b with
    | false => exact ⟨false, by simp [lift, hb], fun h => by cases h⟩
    | true =>
      obtain ⟨c, hc, hci⟩ := op_is_spec inst hl .Div
        (Array.to_slice (Array.make 2#usize [ty, ⟨0#usize, .Scalar .Number⟩])) ty
      refine ⟨c, by simp [lift, hb, check.scalar_ty, hc], fun h => ⟨?_, ?_⟩⟩
      · have := hbi rfl; rwa [pair_val] at this
      · have := hci h; rwa [pair_val] at this
  | Product =>
    obtain ⟨b, hb, hbi⟩ := op_is_spec inst hl .Mul (Array.to_slice (Array.make 2#usize [ty, ty])) ty
    refine ⟨b, by simp [lift, hb], fun h => ?_⟩
    have := hbi h; rwa [pair_val] at this
  | Min => exact ⟨true, by simp, fun _ => trivial⟩
  | Max => exact ⟨true, by simp, fun _ => trivial⟩
  | Count => exact ⟨true, by simp, fun _ => trivial⟩
  | Any => exact ⟨true, by simp, fun _ => trivial⟩
  | All => exact ⟨true, by simp, fun _ => trivial⟩

theorem type_fold_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (k : program.FoldKind)
    (body : Usize) (zero : Option S) (t : Usize) (syns : Slice check.Syn) (hb : body.val < syns.val.length) :
    ∃ r, check.type_fold inst k body zero t syns = ok r ∧ ∀ syn, r = .Ok syn →
      FoldLocal inst syns.val syn body zero k := by
  have hsum : ∀ k', (k' = .Sum ∨ k' = .Avg ∨ k' = .Product) →
      ∃ b, check.fold_ok inst k' (pickP syns.val[body.val]) zero = ok b ∧ (b = true →
        match k' with
        | .Sum => OpIs inst .Add [pickP syns.val[body.val], pickP syns.val[body.val]] (pickP syns.val[body.val]) ∧
            ∃ z kd, zero = some z ∧ absTy (pickP syns.val[body.val]) = .scalar kd ∧ inst.kind z = ok kd
        | .Avg => OpIs inst .Add [pickP syns.val[body.val], pickP syns.val[body.val]] (pickP syns.val[body.val]) ∧
            OpIs inst .Div [pickP syns.val[body.val], numberTy] (pickP syns.val[body.val])
        | .Product => OpIs inst .Mul [pickP syns.val[body.val], pickP syns.val[body.val]] (pickP syns.val[body.val])
        | _ => True) := fun k' _ => fold_ok_spec inst hl k' _ zero
  unfold check.type_fold
  cases k with
  | Count =>
    refine ⟨_, by simp [check.scalar_ty, syn_of_ty_eq]; rfl, fun syn h => ?_⟩
    cases h
    intro ty hty
    simpa [Sem, wrap, absBase] using hty
  | Any =>
    obtain ⟨b, hb', hbi⟩ := fits_spec syns.val[body.val] ⟨0#usize, .Bool⟩
    cases b with
    | false => exact ⟨_, by simp [slice_index syns body hb, check.bool_ty, hb']; rfl, fun syn h => by simp at h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, check.bool_ty, hb', check.bool_syn]; rfl, fun syn h => ?_⟩
      cases h
      exact ⟨by rw [get!_eq _ _ hb]; simpa [absTy, wrap, absBase] using hbi rfl, fun ty h => (bool_sem ty).1 h⟩
  | All =>
    obtain ⟨b, hb', hbi⟩ := fits_spec syns.val[body.val] ⟨0#usize, .Bool⟩
    cases b with
    | false => exact ⟨_, by simp [slice_index syns body hb, check.bool_ty, hb']; rfl, fun syn h => by simp at h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, check.bool_ty, hb', check.bool_syn]; rfl, fun syn h => ?_⟩
      cases h
      exact ⟨by rw [get!_eq _ _ hb]; simpa [absTy, wrap, absBase] using hbi rfl, fun ty h => (bool_sem ty).1 h⟩
  | Min =>
    cases ho : ordTyP (pickP syns.val[body.val]) with
    | false => exact ⟨_, by simp [slice_index syns body hb, pick_eq, ordered_ty_eq, ho]; rfl,
        fun syn h => by cases h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, pick_eq, ordered_ty_eq, ho, syn_of_ty_eq]; rfl,
        fun syn h => ?_⟩
      cases h
      exact ⟨_, by rw [get!_eq _ _ hb]; exact sem_pick _, ordTyP_abs ho,
        fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  | Max =>
    cases ho : ordTyP (pickP syns.val[body.val]) with
    | false => exact ⟨_, by simp [slice_index syns body hb, pick_eq, ordered_ty_eq, ho]; rfl,
        fun syn h => by cases h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, pick_eq, ordered_ty_eq, ho, syn_of_ty_eq]; rfl,
        fun syn h => ?_⟩
      cases h
      exact ⟨_, by rw [get!_eq _ _ hb]; exact sem_pick _, ordTyP_abs ho,
        fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  | Sum =>
    obtain ⟨b, hb', hbi⟩ := hsum .Sum (Or.inl rfl)
    cases b with
    | false => exact ⟨_, by simp [slice_index syns body hb, pick_eq, hb']; rfl, fun syn h => by simp at h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, pick_eq, hb', syn_of_ty_eq]; rfl, fun syn h => ?_⟩
      cases h
      obtain ⟨h1, h2⟩ := hbi rfl
      exact ⟨_, by rw [get!_eq _ _ hb]; exact sem_pick _, h1, h2, fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  | Avg =>
    obtain ⟨b, hb', hbi⟩ := hsum .Avg (Or.inr (Or.inl rfl))
    cases b with
    | false => exact ⟨_, by simp [slice_index syns body hb, pick_eq, hb']; rfl, fun syn h => by simp at h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, pick_eq, hb', syn_of_ty_eq]; rfl, fun syn h => ?_⟩
      cases h
      obtain ⟨h1, h2⟩ := hbi rfl
      exact ⟨_, by rw [get!_eq _ _ hb]; exact sem_pick _, h1, h2, fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  | Product =>
    obtain ⟨b, hb', hbi⟩ := hsum .Product (Or.inr (Or.inr rfl))
    cases b with
    | false => exact ⟨_, by simp [slice_index syns body hb, pick_eq, hb']; rfl, fun syn h => by simp at h⟩
    | true =>
      refine ⟨_, by simp [slice_index syns body hb, pick_eq, hb', syn_of_ty_eq]; rfl, fun syn h => ?_⟩
      cases h
      exact ⟨_, by rw [get!_eq _ _ hb]; exact sem_pick _, hbi rfl, fun ty h => (sem_syn_of_ty _ ty).1 h⟩

theorem type_mop_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (o : program.Op)
    (ts : Slice Usize) (r : program.MRes) (w : Option Usize) (t : Usize) (syns : Slice check.Syn)
    (hs : ∀ c ∈ ts.val, c.val < syns.val.length) (hw : ∀ c, w = some c → c.val < syns.val.length) :
    ∃ x, check.type_mop inst P o ts r w t syns = ok x ∧ ∀ syn, x = .Ok syn →
      ∃ (args bases : alloc.vec.Vec program.Ty) (rt : program.Ty), args.val.length = ts.val.length ∧
      (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
        Sem syns.val[(ts.val[k]).val]! (absTy args.val[k])) ∧
      LemmaCore.OneFam (absOp o) (args.val.map absTy) ∧ bases.val = args.val.map baseTyP ∧
      inst.op_type o (alloc.vec.Vec.deref bases) = ok (some rt) ∧ MopLocal P syns.val syn args.val rt r w := by
  unfold check.type_mop
  obtain ⟨fb, hfb, -⟩ := op_fallback_spec ts syns hs
  obtain ⟨t1, ht1⟩ : ∃ t1, check.mop_fallback ts syns = ok t1 := by
    cases fb <;> simp [check.mop_fallback, hfb]
  obtain ⟨ra, hra, hrai⟩ := op_args_spec ts syns (some t1) t hs (Or.inl rfl)
  cases ra with
  | Err e => exact ⟨_, by simp [ht1, hra]; rfl, fun syn h => by cases h⟩
  | Ok args =>
    obtain ⟨hlen, hsem⟩ := hrai args rfl
    cases hof : oneFamP o args.val with
    | false => exact ⟨_, by simp [ht1, hra, one_family_eq, hof]; rfl, fun syn h => by cases h⟩
    | true =>
      obtain ⟨rb, hrb, hrbi⟩ := base_tys_spec (alloc.vec.Vec.deref args) t
      cases rb with
      | Err e => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb]; rfl, fun syn h => by cases h⟩
      | Ok bases =>
        have hbv : bases.val = args.val.map baseTyP := by simpa using hrbi bases rfl
        obtain ⟨ro, hro⟩ := hl.op_type o (alloc.vec.Vec.deref bases)
        cases ro with
        | none => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro]; rfl, fun syn h => by cases h⟩
        | some rt =>
          have common := fun (syn : check.Syn) (hm : MopLocal P syns.val syn args.val rt r w) =>
            (⟨args, bases, rt, hlen, hsem, oneFamP_abs hof, hbv, hro, hm⟩ :
              ∃ (args bases : alloc.vec.Vec program.Ty) (rt : program.Ty), args.val.length = ts.val.length ∧
              (∀ k (h1 : k < ts.val.length) (h2 : k < args.val.length),
                Sem syns.val[(ts.val[k]).val]! (absTy args.val[k])) ∧
              LemmaCore.OneFam (absOp o) (args.val.map absTy) ∧ bases.val = args.val.map baseTyP ∧
              inst.op_type o (alloc.vec.Vec.deref bases) = ok (some rt) ∧ MopLocal P syns.val syn args.val rt r w)
          cases r with
          | Plain =>
            cases w with
            | some c => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro]; rfl, fun syn h => by cases h⟩
            | none =>
              refine ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, syn_of_ty_eq]; rfl,
                fun syn h => common syn ⟨rfl, fun ty hty => ?_⟩⟩
              cases h; exact (sem_syn_of_ty _ ty).1 hty
          | Keep k =>
            obtain ⟨rn, hrn, hrni⟩ := number_result_spec rt w t
            cases rn with
            | Err e => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hrn]; rfl, fun syn h => by cases h⟩
            | Ok u =>
              obtain ⟨h1, h2⟩ := hrni (by cases u; rfl)
              obtain ⟨rk, hrk, hrki⟩ := keep_result_spec (alloc.vec.Vec.deref args) k t
              refine ⟨rk, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hrn, hrk], fun syn h => common syn ?_⟩
              obtain ⟨F, s, hF, hty⟩ := hrki syn h
              exact ⟨h2, h1, F, s, by simpa using hF, hty⟩
          | Loose u =>
            obtain ⟨rn, hrn, hrni⟩ := number_result_spec rt w t
            cases rn with
            | Err e => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hrn]; rfl, fun syn h => by cases h⟩
            | Ok uu =>
              obtain ⟨h1, h2⟩ := hrni (by cases uu; rfl)
              obtain ⟨rk, hrk, hrki⟩ := loose_result_spec P (alloc.vec.Vec.deref args) u t
              refine ⟨rk, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hrn, hrk], fun syn h => common syn ?_⟩
              obtain ⟨f, fam, hF, hu, hty⟩ := hrki syn h
              exact ⟨h2, h1, f, fam, by simpa using hF, hu, hty⟩
          | Fresh g u own =>
            obtain ⟨be, hbe, hbei⟩ := ty_eq_spec rt numberTy
            cases be with
            | false => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hbe]; rfl, fun syn h => by cases h⟩
            | true =>
              obtain ⟨ru, hru, hrui⟩ := unit_of_spec P g u t
              cases ru with
              | Err e => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hbe, hru]; rfl,
                  fun syn h => by cases h⟩
              | Ok fam =>
                obtain ⟨rw', hrw, hrwi⟩ := owner_ok_spec fam own w t syns hw
                cases rw' with
                | Err e => exact ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hbe, hru, hrw]; rfl,
                    fun syn h => by cases h⟩
                | Ok uu =>
                  refine ⟨_, by simp [ht1, hra, one_family_eq, hof, hrb, hro, hbe, hru, hrw, check.measure_syn]; rfl,
                    fun syn h => common syn ⟨by rw [hbei rfl]; rfl, fam, hrui fam rfl, hrwi (by cases uu; rfl),
                      fun ty hty => ?_⟩⟩
                  cases h; exact (sem_measure g true ty).1 hty

@[simp] theorem is_keep_res_eq (r : program.MRes) : check.is_keep_res r = ok (isKeepB r) := by
  cases r <;> rfl

theorem sum_result_spec (P : program.Program S) (f : Usize) (sz : Bool) (r : program.MRes) (t : Usize) :
    ∃ x, check.sum_result P f sz r t = ok x ∧ ∀ syn, x = .Ok syn → SumLocal P syn f sz r := by
  unfold check.sum_result
  cases r with
  | Plain => exact ⟨_, by simp; rfl, fun syn h => by cases h⟩
  | Fresh g u o => exact ⟨_, by simp; rfl, fun syn h => by cases h⟩
  | Keep k =>
    exact ⟨_, by simp [check.measure_syn]; rfl, fun syn h ty hty => by cases h; exact (sem_measure f sz ty).1 hty⟩
  | Loose u =>
    obtain ⟨ru, hru, hrui⟩ := unit_of_spec P f u t
    cases ru with
    | Err e => exact ⟨_, by simp [hru]; rfl, fun syn h => by cases h⟩
    | Ok fam =>
      have hu := hrui fam rfl
      cases hd : isTermL (fam.units.val[u.val]'hu.2) with
      | true => exact ⟨_, by simp [hru, dynamic_unit_eq fam u hu.2, hd]; rfl, fun syn h => by cases h⟩
      | false =>
        exact ⟨_, by simp [hru, dynamic_unit_eq fam u hu.2, hd, check.measure_syn]; rfl,
          fun syn h => ⟨⟨fam, hu, litUnit_of hu.2 hd⟩, fun ty hty => by cases h; exact (sem_measure f false ty).1 hty⟩⟩

/-! ## The fallback unit of a family -/

/-- `r` is the first index below `n` where `p` holds. -/
def FirstBy (p : Nat → Prop) (n : Nat) : Option Usize → Prop
  | some j => j.val < n ∧ p j.val ∧ ∀ k < j.val, ¬ p k
  | none => ∀ k < n, ¬ p k

theorem first_index_by {p : Nat → Prop} (i : Usize) (found : Option Usize) (h : FirstBy p i.val found)
    (b : Bool) (hb : b = true ↔ p i.val) :
    ∃ r, check.first_index found i b = ok r ∧ FirstBy p (i.val + 1) r := by
  cases found with
  | some j =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨some j, rfl, by omega, h2, h3⟩
  | none =>
    cases b with
    | true => exact ⟨some i, rfl, by omega, hb.1 rfl, fun k hk => h k hk⟩
    | false =>
      refine ⟨none, rfl, fun k hk hp => ?_⟩
      by_cases hk' : k = i.val
      · subst hk'
        exact absurd (hb.2 hp) (by simp)
      · exact h k (by omega) hp

/-- Unit `k` has the literal scale 1, by the instance's `is_one`. -/
def OneAt (inst : program.Scalar S) (units : List (program.Scale S)) (k : Nat) : Prop :=
  ∃ sc, units[k]? = some sc ∧ check.is_one_scale inst sc = ok true

/-- Unit `k` has a literal scale. -/
def LitAt (units : List (program.Scale S)) (k : Nat) : Prop :=
  ∃ sc, units[k]? = some sc ∧ isTermL sc = false

theorem is_one_scale_ok (inst : program.Scalar S) (hl : LawfulScalar inst) (sc : program.Scale S) :
    ∃ b, check.is_one_scale inst sc = ok b := by
  cases sc with
  | Lit s => exact hl.is_one s
  | Term t => exact ⟨false, rfl⟩

theorem first_one_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (units : Slice (program.Scale S)) :
    ∃ r, check.first_one inst units = ok r ∧ FirstBy (OneAt inst units.val) units.val.length r := by
  unfold check.first_one check.first_one_loop
  obtain ⟨st, hlp, hi⟩ := index_inv (fun p => check.first_one_loop.body inst units p.1 p.2) units.val.length id
    (fun i found => FirstBy (OneAt inst units.val) i found)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len units := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i units.val.length hi (by scalar_tac)
      obtain ⟨b, hb⟩ := is_one_scale_ok inst hl (units.val[i.val]'hi)
      obtain ⟨r, hr, hr'⟩ := first_index_by i st hinv b (by
        constructor
        · intro h
          subst h
          exact ⟨_, List.getElem?_eq_getElem hi, hb⟩
        · intro ⟨sc, hsc, h⟩
          rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hsc
          subst hsc
          rw [hb] at h
          simpa using h)
      refine ⟨r, j, ?_, hjv, hr'⟩
      simp only [check.first_one_loop.body, hi', ite_true, slice_index units i hi, bind_ok]
      rw [hb, bind_ok, hr, bind_ok, hj, bind_ok])
    (by
      intro i st hi
      have : ¬ (i < Slice.len units) := by simp; omega
      simp [check.first_one_loop.body, this])
    0#usize none (fun k hk => by simp at hk) (by simp)
  exact ⟨st, hlp, hi⟩

theorem first_literal_spec (units : Slice (program.Scale S)) :
    ∃ r, check.first_literal units = ok r ∧ FirstBy (LitAt units.val) units.val.length r := by
  unfold check.first_literal check.first_literal_loop
  obtain ⟨st, hlp, hi⟩ := index_inv (fun p => check.first_literal_loop.body units p.1 p.2) units.val.length id
    (fun i found => FirstBy (LitAt units.val) i found)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len units := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i units.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hr'⟩ := first_index_by i st hinv (decide ¬ isTermL (units.val[i.val]'hi) = true) (by
        constructor
        · intro h
          exact ⟨_, List.getElem?_eq_getElem hi, by simpa using h⟩
        · intro ⟨sc, hsc, h⟩
          rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hsc
          subst hsc
          simp [h])
      refine ⟨r, j, ?_, hjv, hr'⟩
      simp only [check.first_literal_loop.body, hi', ite_true, slice_index units i hi, bind_ok, is_term_scale_eq]
      rw [hr, bind_ok, hj, bind_ok])
    (by
      intro i st hi
      have : ¬ (i < Slice.len units) := by simp; omega
      simp [check.first_literal_loop.body, this])
    0#usize none (fun k hk => by simp at hk) (by simp)
  exact ⟨st, hlp, hi⟩
/-- The instance's `is_one` decides the literal 1 of `pr` (`LemmaCore.Scale.isOne`). -/
def OneOK (inst : program.Scalar S) (pr : LemmaCore.Prim S program.ScalarKind) : Prop :=
  ∀ s b, inst.is_one s = ok b → b = (LemmaCore.Scale.lit s).isOne pr

theorem findIdx_firstBy {α : Type} (l : List α) (q : α → Bool) (p : Nat → Prop)
    (hpq : ∀ k (h : k < l.length), p k ↔ q l[k] = true) (r : Option Usize) (h : FirstBy p l.length r) :
    l.findIdx? q = r.map (·.val) := by
  cases r with
  | some j =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [Option.map_some, List.findIdx?_eq_some_iff_getElem]
    exact ⟨h1, (hpq _ h1).1 h2, fun k hk hq => h3 k hk ((hpq k (by omega)).2 hq)⟩
  | none =>
    rw [Option.map_none, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    cases hq : q l[k]
    · rfl
    · exact absurd ((hpq k hk).2 hq) (h k hk)

/-- What `check.fallback_unit` gives (`LemmaCore.Family.fallback`): the first unit of scale 1,
else the first unit with a literal scale, else the first unit. -/
def FallbackL (inst : program.Scalar S) (units : List (program.Scale S)) (u : Usize) : Prop :=
  FirstBy (OneAt inst units) units.length (some u) ∨
  (FirstBy (OneAt inst units) units.length none ∧ FirstBy (LitAt units) units.length (some u)) ∨
  (FirstBy (OneAt inst units) units.length none ∧ FirstBy (LitAt units) units.length none ∧ u.val = 0)

theorem fallback_unit_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (fam : program.Family S) :
    ∃ u, check.fallback_unit inst fam = ok u ∧ FallbackL inst fam.units.val u := by
  obtain ⟨r1, h1, hr1⟩ := first_one_spec inst hl (alloc.vec.Vec.deref fam.units)
  obtain ⟨r2, h2, hr2⟩ := first_literal_spec (alloc.vec.Vec.deref fam.units)
  simp only [deref_val] at hr1 hr2
  unfold check.fallback_unit
  cases r1 with
  | some u => exact ⟨u, by simp only [h1, bind_ok], Or.inl hr1⟩
  | none =>
    cases r2 with
    | some u => exact ⟨u, by simp only [h1, h2, bind_ok, core.option.Option.unwrap_or_some], Or.inr (Or.inl ⟨hr1, hr2⟩)⟩
    | none => exact ⟨0#usize, by simp only [h1, h2, bind_ok, core.option.Option.unwrap_or_none], Or.inr (Or.inr ⟨hr1, hr2, rfl⟩)⟩

theorem zero_unit_ok_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (z f : Usize) (hz : z.val < P.terms.val.length) :
    ∃ x, check.zero_unit_ok inst P z f = ok x ∧ (x = .Ok () → ZeroIn inst P f z) := by
  unfold check.zero_unit_ok
  obtain ⟨r, hr, hri⟩ := family_of_spec P f z
  cases r with
  | Err e => exact ⟨_, by simp [hr]; rfl, fun h => by cases h⟩
  | Ok fam =>
    have hfam := hri fam rfl
    obtain ⟨u, hu, -⟩ := fallback_unit_spec inst hl fam
    have hin : ∃ b, check.in_fallback_unit inst P fam z f = ok b ∧
        (b = true → ∃ n own w, P.terms.val[z.val]? = some (.MeasLit n f u own w)) := by
      unfold check.in_fallback_unit
      rw [vec_index _ _ hz]
      simp only [bind_ok]
      cases ht : P.terms.val[z.val]
      case MeasLit n f' u' own w =>
        by_cases hf : f' = f
        · subst hf
          refine ⟨decide (u' = u), by simp [hu], fun h => ?_⟩
          have hu' : u' = u := by simpa using h
          subst hu'
          exact ⟨n, own, w, by rw [List.getElem?_eq_getElem hz, ht]⟩
        · exact ⟨false, by simp [hf], fun h => by cases h⟩
      all_goals exact ⟨false, rfl, fun h => by cases h⟩
    obtain ⟨b, hb, hbi⟩ := hin
    cases b with
    | false => exact ⟨_, by simp [hr, hb]; rfl, fun h => by cases h⟩
    | true =>
      obtain ⟨n, own, w, ht⟩ := hbi rfl
      exact ⟨.Ok (), by simp [hr, hb], fun _ => ⟨fam, u, n, own, w, hfam, hu, ht⟩⟩

theorem zero_ok_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (z : Option Usize)
    (f : Usize) (sized : Bool) (t : Usize) (syns : Slice check.Syn)
    (hz : ∀ c, z = some c → c.val < syns.val.length) (hzP : ∀ c, z = some c → c.val < P.terms.val.length) :
    ∃ x, check.zero_ok inst P z f sized t syns = ok x ∧ (x = .Ok () → ∃ zc, z = some zc ∧
      (∃ zt, P.terms.val[zc.val]? = some zt ∧ isMeasLitP zt = true) ∧
      (∃ sz, Sem syns.val[zc.val]! (.measure f.val sz) ∧ (sized = true → sz = true)) ∧ ZeroIn inst P f zc) := by
  unfold check.zero_ok
  cases z with
  | none => exact ⟨_, by simp; rfl, fun h => by cases h⟩
  | some zc =>
    have hc := hz zc rfl
    have hcP := hzP zc rfl
    obtain ⟨y, hy, hyi⟩ := zero_unit_ok_spec inst hl P zc f hcP
    cases hm : isMeasLitP P.terms.val[zc.val] with
    | false => exact ⟨_, by simp [vec_index _ _ hcP, is_meas_lit_eq, hm]; rfl, fun h => by cases h⟩
    | true =>
      obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[zc.val] ⟨0#usize, .Measure f true⟩
      cases b with
      | false =>
        cases sized with
        | true =>
          exact ⟨_, by simp [vec_index _ _ hcP, is_meas_lit_eq, hm, slice_index syns zc hc, check.measure_ty, hb]; rfl,
            fun h => by cases h⟩
        | false =>
          obtain ⟨b2, hb2, hbi2⟩ := fits_spec syns.val[zc.val] ⟨0#usize, .Measure f false⟩
          cases b2 with
          | false =>
            refine ⟨.Err ⟨.Term zc, .TypeMismatch⟩, ?_, fun h => by cases h⟩
            simp [vec_index _ _ hcP, is_meas_lit_eq, hm, slice_index syns zc hc, check.measure_ty, hb, hb2]
          | true =>
            refine ⟨y, ?_, fun h => ⟨zc, rfl, ⟨_, List.getElem?_eq_getElem hcP, hm⟩, ⟨false, ?_, fun h => by cases h⟩,
              hyi h⟩⟩
            · simp [vec_index _ _ hcP, is_meas_lit_eq, hm, slice_index syns zc hc, check.measure_ty, hb, hb2, hy]
            rw [get!_eq _ _ hc]
            simpa [absTy, wrap, absBase] using hbi2 rfl
      | true =>
        refine ⟨y, by simp [vec_index _ _ hcP, is_meas_lit_eq, hm, slice_index syns zc hc, check.measure_ty, hb, hy],
          fun h => ⟨zc, rfl, ⟨_, List.getElem?_eq_getElem hcP, hm⟩, ⟨true, ?_, fun _ => rfl⟩, hyi h⟩⟩
        rw [get!_eq _ _ hc]
        simpa [absTy, wrap, absBase] using hbi rfl

theorem fold_family_spec (k : program.FoldKind) (body : Usize) (z : Option Usize) (syns : Slice check.Syn)
    (hb : body.val < syns.val.length) (hz : ∀ c, z = some c → c.val < syns.val.length) :
    ∃ r, check.fold_family k body z syns = ok r ∧ ∀ f b, r = some (f, b) →
      Sem syns.val[body.val]! (.measure f.val b) := by
  unfold check.fold_family
  obtain ⟨o, ho, hoi⟩ := measure_syn_of_spec syns.val[body.val]
  cases o with
  | some x =>
    exact ⟨some x, by simp [slice_index syns body hb, ho], fun f b h => by rw [get!_eq _ _ hb]; exact hoi f b h⟩
  | none =>
    obtain ⟨e, he, hei⟩ := is_free_spec syns.val[body.val]
    cases e with
    | false => exact ⟨none, by simp [slice_index syns body hb, ho, he], fun f b h => by cases h⟩
    | true =>
      obtain ⟨h0, hf⟩ := hei rfl
      have hs : ∀ (f : Usize) b, Sem syns.val[body.val]! (.measure f.val b) := fun f b => by
        rw [get!_eq _ _ hb]
        simp only [Sem, hf, h0]
        exact ⟨_, rfl⟩
      have hzf : ∃ r, check.zero_family k z syns = ok r := by
        unfold check.zero_family
        cases k
        case Sum =>
          cases z with
          | none => exact ⟨_, rfl⟩
          | some c =>
            have hc : c.val < syns.val.length := hz c rfl
            obtain ⟨r, hr, -⟩ := measure_syn_of_spec syns.val[c.val]
            exact ⟨r, by simp [slice_index syns c hc, hr]⟩
        all_goals exact ⟨_, rfl⟩
      obtain ⟨r, hr⟩ := hzf
      exact ⟨r, by simp [slice_index syns body hb, ho, he, hr], fun f b _ => hs f b⟩

theorem type_mfold_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) (k : program.FoldKind) (body : Usize) (r : program.MRes)
    (z : Option Usize) (t : Usize) (syns : Slice check.Syn) (hb : body.val < syns.val.length)
    (hz : ∀ c, z = some c → c.val < syns.val.length) (hzP : ∀ c, z = some c → c.val < P.terms.val.length) :
    ∃ x, check.type_mfold inst P k body r z t syns = ok x ∧ ∀ syn, x = .Ok syn →
      ∃ f s, Sem syns.val[body.val]! (.measure f.val s) ∧ MfoldLocal inst P syns.val syn f s k r z := by
  unfold check.type_mfold
  obtain ⟨o, ho, hoi⟩ := fold_family_spec k body z syns hb hz
  cases o with
  | none => exact ⟨_, by simp [ho]; rfl, fun syn h => by cases h⟩
  | some x =>
    obtain ⟨f, sz⟩ := x
    have hs : Sem syns.val[body.val]! (.measure f.val sz) := hoi f sz rfl
    have pick : ∀ syn, z.isNone = true → check.measure_syn f sz = ok syn →
        z = none ∧ ∀ ty, Sem syn ty → ty = .measure f.val sz := by
      intro syn hz0 h
      refine ⟨by cases z <;> simp_all, fun ty hty => ?_⟩
      simp only [check.measure_syn, ok.injEq] at h
      subst h; exact (sem_measure f sz ty).1 hty
    cases k with
    | Min =>
      cases hzn : z.isNone with
      | false => exact ⟨_, by simp [ho, hzn]; rfl, fun syn h => by cases h⟩
      | true =>
        obtain ⟨rs, hrs, hrsi⟩ := sum_result_spec P f sz r t
        exact ⟨rs, by simp [ho, hzn, hrs], fun syn h =>
          ⟨f, sz, hs, by cases z <;> simp_all, hrsi syn h⟩⟩
    | Max =>
      cases hzn : z.isNone with
      | false => exact ⟨_, by simp [ho, hzn]; rfl, fun syn h => by cases h⟩
      | true =>
        obtain ⟨rs, hrs, hrsi⟩ := sum_result_spec P f sz r t
        exact ⟨rs, by simp [ho, hzn, hrs], fun syn h =>
          ⟨f, sz, hs, by cases z <;> simp_all, hrsi syn h⟩⟩
    | Sum =>
      obtain ⟨rz, hrz, hrzi⟩ := zero_ok_spec inst hl P z f (isKeepB r) t syns hz hzP
      cases rz with
      | Err e => exact ⟨_, by simp [ho, hrz]; rfl, fun syn h => by cases h⟩
      | Ok u =>
        obtain ⟨rs, hrs, hrsi⟩ := sum_result_spec P f sz r t
        exact ⟨rs, by simp [ho, is_keep_res_eq, hrz, hrs], fun syn h =>
          ⟨f, sz, hs, hrzi (by cases u; rfl), hrsi syn h⟩⟩
    | Avg =>
      cases hzn : z.isNone with
      | false => exact ⟨_, by simp [ho, hzn]; rfl, fun syn h => by cases h⟩
      | true =>
        obtain ⟨rs, hrs, hrsi⟩ := sum_result_spec P f sz r t
        exact ⟨rs, by simp [ho, hzn, hrs], fun syn h =>
          ⟨f, sz, hs, by cases z <;> simp_all, hrsi syn h⟩⟩
    | Product => exact ⟨_, by simp [ho]; rfl, fun syn h => by cases h⟩
    | Count => exact ⟨_, by simp [ho]; rfl, fun syn h => by cases h⟩
    | Any => exact ⟨_, by simp [ho]; rfl, fun syn h => by cases h⟩
    | All => exact ⟨_, by simp [ho]; rfl, fun syn h => by cases h⟩

theorem type_lit_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (l : program.Lit S) :
    ∃ syn, check.type_lit inst l = ok syn ∧
      match l with
      | .Bool _ => ∀ ty, Sem syn ty → ty = .bool
      | .Scalar s => ∃ k, inst.kind s = ok k ∧ ∀ ty, Sem syn ty → ty = .scalar k := by
  cases l with
  | Bool b => exact ⟨_, by simp [check.type_lit, check.bool_syn], fun ty h => (bool_sem ty).1 h⟩
  | Scalar s =>
    obtain ⟨k, hk⟩ := hl.kind s
    refine ⟨_, by simp [check.type_lit, hk, check.scalar_ty, syn_of_ty_eq]; rfl, k, hk, fun ty h => ?_⟩
    simpa [Sem, wrap, absBase] using h

/-- Typing a term returns `ok`, and on acceptance establishes `TLocal`. -/
theorem type_term_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S)
    (term : program.Term S) (t : Usize) (syns : Slice check.Syn) (lists : Slice (Option Usize))
    (hlen : syns.val.length = t.val) (hk : ∀ k ∈ kidsOf term, k.1.val < t.val)
    (hP : t.val ≤ P.terms.val.length) :
    ∃ r, check.type_term inst P term t syns lists = ok r ∧ ∀ syn, r = .Ok syn →
      TLocal inst P syns.val lists.val t.val syn term := by
  have hk' : ∀ k ∈ kidsOf term, k.1.val < syns.val.length := fun k h => hlen ▸ hk k h
  cases term with
  | Lit l =>
    obtain ⟨syn, hs, hi⟩ := type_lit_spec inst hl l
    refine ⟨_, by simp only [check.type_term, hs, bind_ok]; rfl, fun syn' h => ?_⟩
    cases h
    cases l <;> exact hi
  | Veto m => exact ⟨_, rfl, fun _ _ => trivial⟩
  | Param d i =>
    obtain ⟨r, hr, hi⟩ := type_param_spec P d i t
    exact ⟨r, hr, hi⟩
  | Result d i =>
    obtain ⟨r, hr, hi⟩ := type_result_spec P d i t
    exact ⟨r, hr, hi⟩
  | Rows d i =>
    obtain ⟨r, hr, hi⟩ := type_rows_spec P d i t
    exact ⟨r, hr, hi⟩
  | Bound b =>
    obtain ⟨r, hr, hi⟩ := type_bound_spec b t syns lists hlen
    exact ⟨r, hr, hi⟩
  | Implicit g =>
    obtain ⟨r, hr, hi⟩ := type_implicit_spec P g t
    exact ⟨r, hr, hi⟩
  | Project r f =>
    obtain ⟨x, hx, hi⟩ := type_project_spec P r f t syns (hk' (r, none) (by simp [kidsOf]))
    exact ⟨x, hx, fun syn h => by
      obtain ⟨h1, ds, fty, h2, h3, h4, h5⟩ := hi syn h
      exact ⟨h1, ds, fty, h2, h3, h4, h5⟩⟩
  | Apply d n args provides callees =>
    obtain ⟨x, hx, hi⟩ := type_apply_spec inst hl P d (alloc.vec.Vec.deref args) (alloc.vec.Vec.deref provides)
      (alloc.vec.Vec.deref callees) t syns
      (fun a ha => hk' (a.2, none) (by simp [kidsOf]; exact Or.inl ⟨a.1, by simpa using ha⟩))
      (fun a ha => hk' (a.2, none) (by simp [kidsOf]; exact Or.inr ⟨a.1, by simpa using ha⟩))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | Select key cands =>
    obtain ⟨x, hx, hi⟩ := type_select_spec key (alloc.vec.Vec.deref cands) t syns
      (hk' (key, none) (by simp [kidsOf]))
      (fun c hc => hk' (c.2, none) (by simp [kidsOf]; exact Or.inr ⟨c.1, by simpa using hc⟩))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | Op o ts =>
    obtain ⟨x, hx, hi⟩ := type_op_spec inst hl o (alloc.vec.Vec.deref ts) t syns
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | And ts =>
    obtain ⟨x, hx, hi⟩ := type_junction_spec (alloc.vec.Vec.deref ts) syns
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | Or ts =>
    obtain ⟨x, hx, hi⟩ := type_junction_spec (alloc.vec.Vec.deref ts) syns
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | Choose d bs =>
    obtain ⟨x, hx, hi⟩ := type_choose_spec d (alloc.vec.Vec.deref bs) t syns
      (hk' (d, none) (by simp [kidsOf]))
      (fun b hb => ⟨hk' (b.1, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩),
        hk' (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, b.2, by simpa using hb, by simp⟩)⟩)
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | IsVeto c =>
    exact ⟨_, by simp [check.type_term, check.bool_syn]; rfl, fun syn h => by
      cases h; exact fun ty h => (bool_sem ty).1 h⟩
  | ListLit ts =>
    obtain ⟨x, hx, hi⟩ := type_list_lit_spec (alloc.vec.Vec.deref ts) t syns
      (fun c hc => hk' (c, none) (by simp [kidsOf]; simpa using hc))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | EmptyList =>
    refine ⟨_, rfl, fun syn h => ?_⟩
    cases h
    intro ty hty
    obtain ⟨u, hu⟩ := hty
    exact ⟨u, by simpa [wrap] using hu⟩
  | Map l b body =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨n, hn, hni⟩ := succ_spec syns.val[body.val].lists t
      cases n with
      | Err e => exact ⟨_, by simp [check.type_term, hx, slice_index syns body hbd, hn]; rfl,
          fun syn h => by cases h⟩
      | Ok m =>
        refine ⟨_, by simp [check.type_term, hx, slice_index syns body hbd, hn]; rfl, fun syn h => ?_⟩
        cases h
        refine ⟨te, hi te rfl, fun ty hty => ?_⟩
        rw [get!_eq _ _ hbd]
        have hm := hni m rfl
        unfold Sem at hty ⊢
        simp only at hty ⊢
        rw [hm] at hty
        rcases hf : syns.val[body.val].flex with _ | bs | ds <;> simp only [hf] at hty ⊢
        · obtain ⟨u, rfl⟩ := hty; exact ⟨_, rfl, u, rfl⟩
        · exact ⟨_, hty, rfl⟩
        · obtain ⟨es, rfl, hes⟩ := hty; exact ⟨_, rfl, es, rfl, hes⟩
  | Fold k l b body z =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨r, hr, hri⟩ := type_fold_spec inst hl k body z t syns hbd
      exact ⟨r, by simp [check.type_term, hx, hr], fun syn h => ⟨te, hi te rfl, hri syn h⟩⟩
  | Filter l b body =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨rb, hrb, hrbi⟩ := require_bool_spec body syns hbd
      cases rb with
      | Err e => exact ⟨_, by simp [check.type_term, hx, hrb]; rfl, fun syn h => by cases h⟩
      | Ok u =>
        obtain ⟨r, hr, hri⟩ := list_syn_spec te t
        exact ⟨r, by simp [check.type_term, hx, hrb, hr], fun syn h =>
          ⟨te, hi te rfl, hrbi rfl, hri syn h⟩⟩
  | «Sort» l b body desc =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨rk, hrk, hrki⟩ := require_ordered_key_spec body syns hbd
      cases rk with
      | Err e => exact ⟨_, by simp [check.type_term, hx, hrk]; rfl, fun syn h => by cases h⟩
      | Ok u =>
        obtain ⟨r, hr, hri⟩ := list_syn_spec te t
        exact ⟨r, by simp [check.type_term, hx, hrk, hr], fun syn h =>
          ⟨te, hi te rfl, hrki rfl, hri syn h⟩⟩
  | Find l b body =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨rb, hrb, hrbi⟩ := require_bool_spec body syns hbd
      cases rb with
      | Err e => exact ⟨_, by simp [check.type_term, hx, hrb]; rfl, fun syn h => by cases h⟩
      | Ok u =>
        refine ⟨_, by simp [check.type_term, hx, hrb, syn_of_ty_eq]; rfl, fun syn h => ?_⟩
        cases h
        exact ⟨te, hi te rfl, hrbi rfl, fun ty h => (sem_syn_of_ty _ ty).1 h⟩
  | First c =>
    have hc := hk' (c, none) (by simp [kidsOf])
    obtain ⟨o, ho, hoi⟩ := elem_spec syns.val[c.val]
    cases o with
    | none => exact ⟨_, by simp [check.type_term, slice_index syns c hc, ho]; rfl, fun syn h => by simp at h⟩
    | some e =>
      refine ⟨_, by simp [check.type_term, slice_index syns c hc, ho]; rfl, fun syn h => ?_⟩
      cases h
      intro ty hty; rw [get!_eq _ _ hc]; exact hoi e rfl ty hty
  | Last c =>
    have hc := hk' (c, none) (by simp [kidsOf])
    obtain ⟨o, ho, hoi⟩ := elem_spec syns.val[c.val]
    cases o with
    | none => exact ⟨_, by simp [check.type_term, slice_index syns c hc, ho]; rfl, fun syn h => by simp at h⟩
    | some e =>
      refine ⟨_, by simp [check.type_term, slice_index syns c hc, ho]; rfl, fun syn h => ?_⟩
      cases h
      intro ty hty; rw [get!_eq _ _ hc]; exact hoi e rfl ty hty
  | Top l c =>
    have hl' := hk' (l, none) (by simp [kidsOf])
    have hc := hk' (c, none) (by simp [kidsOf])
    obtain ⟨b, hb, hbi⟩ := fits_spec syns.val[c.val] ⟨0#usize, .Scalar .Number⟩
    cases b with
    | false => exact ⟨_, by simp [check.type_term, slice_index syns c hc, check.scalar_ty, hb]; rfl,
        fun syn h => by simp at h⟩
    | true =>
      obtain ⟨o, ho, hoi⟩ := as_list_spec syns.val[l.val]
      cases o with
      | none => exact ⟨_, by simp [check.type_term, slice_index syns c hc, check.scalar_ty, hb,
          slice_index syns l hl', ho]; rfl, fun syn h => by simp at h⟩
      | some x =>
        refine ⟨_, by simp [check.type_term, slice_index syns c hc, check.scalar_ty, hb,
          slice_index syns l hl', ho]; rfl, fun syn h => ?_⟩
        cases h
        refine ⟨by rw [get!_eq _ _ hc]; simpa [absTy, wrap, absBase] using hbi rfl, fun ty hty => ?_⟩
        rw [get!_eq _ _ hl']
        exact hoi x rfl ty hty
  | Append l r =>
    have hl' := hk' (l, none) (by simp [kidsOf])
    have hr' := hk' (r, none) (by simp [kidsOf])
    obtain ⟨x, hx, hxi⟩ := join_spec syns.val[l.val] syns.val[r.val] t
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, slice_index syns l hl', slice_index syns r hr', hx]; rfl,
        fun syn h => by cases h⟩
    | Ok o =>
      cases o with
      | none => exact ⟨_, by simp [check.type_term, slice_index syns l hl', slice_index syns r hr', hx]; rfl,
          fun syn h => by simp at h⟩
      | some j =>
        obtain ⟨o2, ho2, ho2i⟩ := as_list_spec j
        cases o2 with
        | none =>
          have e : check.type_term inst P (.Append l r) t syns lists =
              ok (.Err ⟨.Term t, .NotAList⟩) := by
            simp [check.type_term, slice_index syns l hl', slice_index syns r hr', hx, ho2]
          exact ⟨_, e, fun syn h => by simp at h⟩
        | some y =>
          refine ⟨_, by simp [check.type_term, slice_index syns l hl', slice_index syns r hr', hx, ho2]; rfl,
            fun syn h => ?_⟩
          cases h
          intro ty hty
          obtain ⟨h1, h2⟩ := ho2i y rfl ty hty
          obtain ⟨h3, h4⟩ := hxi j rfl ty h1
          rw [get!_eq _ _ hl', get!_eq _ _ hr']
          exact ⟨h3, h4, h2⟩
  | MeasLit n f u o w =>
    obtain ⟨r1, hr1, hi1⟩ := unit_of_spec P f u t
    cases r1 with
    | Err e => exact ⟨_, by simp [check.type_term, hr1]; rfl, fun syn h => by cases h⟩
    | Ok fam =>
      obtain ⟨r2, hr2, hi2⟩ := require_number_spec inst hl.kind n t
      cases r2 with
      | Err e => exact ⟨_, by simp [check.type_term, hr1, hr2]; rfl, fun syn h => by cases h⟩
      | Ok u2 =>
        have hu := (hi1 fam rfl).2
        cases hll : looseLitB fam u o w with
        | true =>
          refine ⟨_, by simp [check.type_term, hr1, hr2, is_loose_lit_eq fam u hu, hll, check.measure_syn]; rfl,
            fun syn h => ?_⟩
          cases h
          exact ⟨fam, hi1 fam rfl, hi2 (by cases u2; rfl), Or.inl ⟨hll, fun ty hty => (sem_measure f false ty).1 hty⟩⟩
        | false =>
          obtain ⟨r3, hr3, hi3⟩ := owner_ok_spec fam o w t syns (fun c hc => hk' (c, none) (by
            simp [kidsOf, hc, optKid]))
          cases r3 with
          | Err e => exact ⟨_, by simp [check.type_term, hr1, hr2, is_loose_lit_eq fam u hu, hll, hr3]; rfl,
              fun syn h => by cases h⟩
          | Ok u3 =>
            refine ⟨_, by simp [check.type_term, hr1, hr2, is_loose_lit_eq fam u hu, hll, hr3, check.measure_syn]; rfl,
              fun syn h => ?_⟩
            cases h
            exact ⟨fam, hi1 fam rfl, hi2 (by cases u2; rfl), Or.inr ⟨hi3 (by cases u3; rfl),
              fun ty hty => (sem_measure f true ty).1 hty⟩⟩
  | Conv e f u b =>
    obtain ⟨x, hx, hi⟩ := type_conv_spec P e f u b t syns (hk' (e, none) (by simp [kidsOf]))
    exact ⟨x, by simp only [check.type_term]; exact hx, hi⟩
  | Mop o ts r w =>
    obtain ⟨x, hx, hi⟩ := type_mop_spec inst hl P o (alloc.vec.Vec.deref ts) r w t syns
      (fun c hc => hk' (c, none) (by simp [kidsOf]; exact Or.inl (by simpa using hc)))
      (fun c hc => hk' (c, none) (by simp [kidsOf, hc, optKid]))
    exact ⟨x, by simp only [check.type_term]; exact hx, fun syn h => by have := hi syn h; simp only [deref_val] at this; exact this⟩
  | Mfold k l b body r z =>
    obtain ⟨x, hx, hi⟩ := list_elem_spec l b t syns lists (hk' (l, none) (by simp [kidsOf]))
    have hbd := hk' (body, some b) (by simp [kidsOf])
    have hz : ∀ c, z = some c → c.val < syns.val.length := fun c hc => hk' (c, none) (by simp [kidsOf, hc, optKid])
    cases x with
    | Err e => exact ⟨_, by simp [check.type_term, hx]; rfl, fun syn h => by cases h⟩
    | Ok te =>
      obtain ⟨r1, hr1, hi1⟩ := type_mfold_spec inst hl P k body r z t syns hbd hz
        (fun c hc => by have := hz c hc; omega)
      exact ⟨r1, by simp [check.type_term, hx, hr1], fun syn h => by
        obtain ⟨f, s, h1, h2⟩ := hi1 syn h
        exact ⟨te, f, s, hi te rfl, h1, h2⟩⟩

end LemmaVerified
