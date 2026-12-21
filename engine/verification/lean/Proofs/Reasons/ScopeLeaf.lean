module
public import Proofs.Reasons.ScopeMarks
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.ScopeNames
public import Proofs.Plan.ScopeOk2
public import Proofs.Plan.ScopeLoops
public import Proofs.Plan.Sealed
public import Proofs.CommonRust

/-! The checks of one node of `engine/src/core/plan/scope_reasons.rs`: `unknown_application`,
`open_application`, `duplicate_arguments`, `ungiven_arguments` and `unresolved_name`, as the clauses of
`Program.ScopeFails`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- A node of the table is an application, or neither the node nor the expression it stands for is. -/
theorem exprRep_isApply {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {n : ir.program.Node} (hE : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    (∃ d m args dl ml ars, n = ir.program.Node.Apply d m args ∧ e = .apply dl ml ars ∧
      NatRep d dl ∧ NatRep m ml ∧ ArgsRep nodes args.val ars) ∨
    ((∀ d m args, n ≠ ir.program.Node.Apply d m args) ∧ ∀ dl ml ars, e ≠ .apply dl ml ars) := by
  cases hE <;> simp_all <;> first
    | (intro d m args; subst_vars; simp)
    | (subst_vars; exact ⟨_, _, _, rfl, ‹NatRep _ _›, ‹NatRep _ _›, ‹ArgsRep _ _ _›⟩)


theorem vec_len_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

theorem unknown_application_spec {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {i : Nat} {e : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    plan.scope_reasons.unknown_application rp n ⦃ r =>
      r = true ↔ ∃ f m args, e = .apply f m args ∧ ¬ f < P.definitions.length ⦄ := by
  have hlen := hP.1.length_eq
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · unfold plan.scope_reasons.unknown_application
    simp only [spec_ok, ge_iff_le, decide_eq_true_eq, UScalar.le_equiv, vec_len_val]
    simp only [Expr.apply.injEq]
    have hd1 := hd.1
    constructor
    · intro h
      exact ⟨dl, ml, ars, ⟨rfl, rfl, rfl⟩, by omega⟩
    · rintro ⟨f, m', a', ⟨rfl, rfl, rfl⟩, h⟩
      omega
  · unfold plan.scope_reasons.unknown_application
    cases n <;> first | (exfalso; exact h1 _ _ _ rfl) | simp_all


theorem open_application_spec {rp : ir.program.Program} {P : Program} {A : Annotations}
    (hP : ProgramRep rp P) (sealed : Slice Bool) (hS : SealedRep sealed.val P A)
    {i : Nat} {e : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    plan.scope_reasons.open_application rp sealed n ⦃ r =>
      r = true ↔ ∃ f m args, e = .apply f m args ∧ ¬ P.ClosedBelow A f args ⦄ := by
  have hlen := hP.1.length_eq
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · unfold plan.scope_reasons.open_application
    have hd1 := hd.1
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hlt' : d.val < rp.definitions.val.length := by
        have := (vec_len_lt rp.definitions d).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      step with scopeA_closed_below hP sealed hS d hlt' (alloc.vec.Vec.deref args) ars
        (by simpa [alloc.vec.Vec.deref] using ha) as ⟨b, hb⟩
      simp only [Expr.apply.injEq]
      constructor
      · intro h
        refine ⟨dl, ml, ars, ⟨rfl, rfl, rfl⟩, fun hc => ?_⟩
        rw [← hd1] at hc
        have := hb.mpr hc
        simp_all
      · rintro ⟨f, m', a', ⟨rfl, rfl, rfl⟩, h⟩
        cases hbb : b
        · rfl
        · exfalso; apply h; rw [← hd1]; exact hb.mp hbb
    · simp only [hlt, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff, Expr.apply.injEq]
      rintro ⟨f, m', a', ⟨rfl, rfl, rfl⟩, h⟩
      apply h
      have hge : P.definitions.length ≤ d.val := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      rw [← hd1]
      refine ⟨fun D hD => ?_, sealed_of_ge hge⟩
      exfalso
      have : P.definitions[d.val]? = none := List.getElem?_eq_none hge
      simp [this] at hD
  · unfold plan.scope_reasons.open_application
    cases n <;> first | (exfalso; exact h1 _ _ _ rfl) | simp_all

theorem duplicate_arguments_spec {rp : ir.program.Program}
    {i : Nat} {e : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    plan.scope_reasons.duplicate_arguments n ⦃ r =>
      r = true ↔ ∃ f m args, e = .apply f m args ∧ ¬ (args.map Prod.fst).Nodup ⦄ := by
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · unfold plan.scope_reasons.duplicate_arguments
    step with scopeA_labels_distinct (alloc.vec.Vec.deref args) as ⟨b, hb⟩
    have hlab := scopeA_args_labels ha
    simp only [Expr.apply.injEq]
    constructor
    · intro h
      refine ⟨dl, ml, ars, ⟨rfl, rfl, rfl⟩, fun hc => ?_⟩
      have := hb.mpr (by simpa [alloc.vec.Vec.deref, hlab] using hc)
      simp_all
    · rintro ⟨f, m', a', ⟨rfl, rfl, rfl⟩, h⟩
      cases hbb : b
      · rfl
      · exfalso; apply h
        have := hb.mp hbb
        simpa [alloc.vec.Vec.deref, hlab] using this
  · unfold plan.scope_reasons.duplicate_arguments
    cases n <;> first | (exfalso; exact h1 _ _ _ rfl) | simp_all

theorem option_any_iff {α : Type} (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ m, o = some m ∧ p m = true := by
  cases o <;> simp

theorem ungiven_arguments_spec {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {i : Nat} {e : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    plan.scope_reasons.ungiven_arguments members rp n ⦃ r =>
      r = true ↔ ∃ f m args, e = .apply f m args ∧
        ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven) ⦄ := by
  have hlen := hP.1.length_eq
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · unfold plan.scope_reasons.ungiven_arguments
    have hd1 := hd.1
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hlt' : d.val < rp.definitions.val.length := by
        have := (vec_len_lt rp.definitions d).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      step with scopeA_arguments_given hP hidx d hlt' (alloc.vec.Vec.deref args) ars
        (by simpa [alloc.vec.Vec.deref] using ha) as ⟨b, hb⟩
      simp only [Expr.apply.injEq]
      have hiff : (∀ a ∈ ars, ∃ m, ((P.definitions[d.val]?).bind (·.member a.1)) = some m ∧
          m.expr.IsGiven) ↔ ∀ a ∈ ars, ((P.definitions[dl]?).bind (·.member a.1)).any
            (·.expr.IsGiven) := by
        rw [hd1]
        refine forall_congr' fun a => imp_congr_right fun _ => ?_
        rw [option_any_iff]
        simp
      constructor
      · intro h
        refine ⟨dl, ml, ars, ⟨rfl, rfl, rfl⟩, fun hc => ?_⟩
        have := hb.mpr (hiff.mpr hc)
        simp_all
      · rintro ⟨f, m', a', ⟨rfl, rfl, rfl⟩, h⟩
        cases hbb : b
        · rfl
        · exfalso; apply h; exact hiff.mp (hb.mp hbb)
    · simp only [hlt, ↓reduceIte]
      have hnil : (P.definitions[dl]?) = none := by
        apply List.getElem?_eq_none
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
        omega
      have hl := Lemma.Link.scopeA_args_length ha
      simp only [alloc.vec.Vec.is_empty, bind_ok, spec_ok, Expr.apply.injEq,
        alloc.vec.Vec.length, hl]
      cases ars with
      | nil => simp
      | cons a l =>
        simp [hnil]
        exact ⟨a.1, a.2, fun h => absurd rfl h⟩
  · unfold plan.scope_reasons.ungiven_arguments
    cases n <;> first | (exfalso; exact h1 _ _ _ rfl) | simp_all


open DiscoveryWriter

theorem unresolved_name_spec {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {s : plan.typing.Scope}
    {Γ : Scope} (env : scopeA_Env rp ra P A s Γ) {i : Nat} {e : Expr} {n : ir.program.Node}
    (hE : ExprRep rp.exprs.nodes.val i e) (hn : rp.exprs.nodes.val[i]? = some n)
    (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') :
    Classifies (fun inst state => plan.scope_reasons.unresolved_name inst state members rp s n)
      (¬ P.NameOk Γ e ∧ ∀ f m args, e ≠ .apply f m args) := by
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · exact ⟨false,Checks.pure _,by simp⟩
  · obtain ⟨valid,checked,okName⟩ := scopeA_name_checked hidx env hE hn hfit
    refine ⟨!valid,checked.thenCall (Checks.pure _) ?_ ?_,?_⟩
    · intro M inst state next h
      cases n <;> first | exact absurd rfl (h1 _ _ _) | simp only [plan.scope_reasons.unresolved_name,
        h,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch]; cases valid <;> rfl
    · intro M inst state reason next h
      cases n <;> first | exact absurd rfl (h1 _ _ _) | simp [plan.scope_reasons.unresolved_name,
        h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · cases valid <;> simp [← okName,h2]

theorem kidsB_getElem?_map (e : Expr) (a : Ann) (b : Bool) (j : Nat) :
    (kidsB (e, a, b))[j]? = ((kidsOf b a e)[j]?).map fun k => (k.1, k.2.2, k.2.1) := by
  rw [kidsB_eq_kidsOf]
  simp only [List.getElem?_map]

theorem innermost_iff (e : Expr) (a : Ann) (b : Bool) :
    Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (e, a) ↔
      e.parts.length ≠ a.parts.length ∧
        ∀ (j : Nat) (k : Expr × Bool × Ann), (kidsOf b a e)[j]? = some k →
          Ann.Fits k.2.2 k.1 := by
  have hstep : (∀ i b' (n' : Expr × Ann), Expr.AnnStep b (e, a) i b' n' → Ann.Fits n'.2 n'.1) ↔
      ∀ (j : Nat) (k : Expr × Bool × Ann), (kidsOf b a e)[j]? = some k →
          Ann.Fits k.2.2 k.1 := by
    constructor
    · intro h j k hk
      have hkb : (kidsB (e, a, b))[j]? = some (k.1, k.2.2, k.2.1) := by
        rw [kidsB_getElem?_map, hk]; rfl
      obtain ⟨h1, h2, h3⟩ := (kidsB_getElem? e a b j k.1 k.2.2 k.2.1).mp hkb
      exact h j k.2.1 (k.1, k.2.2) ⟨h1, h2, h3⟩
    · rintro h i b' ⟨x, xa⟩ ⟨h1, h2, h3⟩
      have hkb := (kidsB_getElem? e a b i x xa b').mpr ⟨h1, h2, h3⟩
      rw [kidsB_getElem?_map] at hkb
      cases hk : (kidsOf b a e)[i]? with
      | none => rw [hk] at hkb; simp at hkb
      | some k =>
        rw [hk] at hkb
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkb
        obtain ⟨rfl, rfl, -⟩ := hkb
        exact h i k hk
  unfold Walk.Innermost
  rw [hstep]
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨fun hl => hn ?_, hall⟩
    refine Ann.Fits.node hl.symm ?_
    intro p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    have hkb : (kidsB (e, a, b))[i]? = some (p.2, p.1,
        if e.bodyOp?.isSome ∧ i = 1 ∧ a.parts.length = 2 then true else b) :=
      (kidsB_getElem? e a b i p.2 p.1 _).mpr ⟨h2, h1, rfl⟩
    rw [kidsB_getElem?_map] at hkb
    cases hk : (kidsOf b a e)[i]? with
    | none => rw [hk] at hkb; simp at hkb
    | some k =>
      rw [hk] at hkb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkb
      obtain ⟨h5, h6, -⟩ := hkb
      have := hall i k hk
      rw [h5, h6] at this
      exact this
  · rintro ⟨hl, hall⟩
    exact ⟨fun hf => by cases hf with | node hl' _ => exact hl hl'.symm, hall⟩


theorem innermost_misfit_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (nd : Nd) (hHE : P.HasExpr nd.1)
    (v : plan.scope_reasons.AnnPos) (path : List Nat)
    (rep : PosRep rp ra v (nd,path)) (mark : Marked v nd) :
    plan.scope_reasons.innermost_misfit rp ra v ⦃ r =>
      r = true ↔ Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) nd.2.2
        (nd.1, nd.2.1) ⦄ := by
  obtain ⟨node,n,a,get,count,hn,parts,ha⟩ := arities hin hHE rep
  have eq : n = a ↔ nd.1.parts.length = nd.2.1.parts.length := by
    rw [← hn,← ha]
    exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
  have kids : ChildrenFit nd ↔ ∀ (j : Nat) (k : Expr × Bool × Ann), (kidsOf nd.2.2 nd.2.1 nd.1)[j]? = some k →
      Ann.Fits k.2.2 k.1 := by
    simp only [ChildrenFit,kidsB_eq_kidsOf,List.forall_mem_map]
    exact ⟨fun all _ k hk => all k (List.mem_of_getElem? hk),fun all k hk =>
      let ⟨j,hj⟩ := List.mem_iff_getElem?.mp hk
      all j k hj⟩
  unfold Marked at mark
  rw [innermost_iff,← kids,← mark,ne_eq,← eq]
  unfold plan.scope_reasons.innermost_misfit
  cases h : v.children_fit <;>
    simp [HeapSpec.vec_index_ok get,count,parts,spec_ok]

end Lemma.Link.SC
