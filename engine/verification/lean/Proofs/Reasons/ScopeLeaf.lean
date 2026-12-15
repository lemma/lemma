module
public import Proofs.Reasons.ScopeQueue
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.ScopeNames
public import Proofs.Plan.ScopeOk2
public import Proofs.Plan.ScopeLoops
public import Proofs.Plan.Sealed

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

theorem argsRep_length {nodes : List ir.program.Node} :
    ∀ {args : List ir.program.Argument} {ars : List (Nat × Expr)}, ArgsRep nodes args ars →
      args.length = ars.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ hr => by simp [argsRep_length hr]

theorem ungiven_arguments_spec {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {i : Nat} {e : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i e)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    plan.scope_reasons.ungiven_arguments rp n ⦃ r =>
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
      step with scopeA_arguments_given hP d hlt' (alloc.vec.Vec.deref args) ars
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
      have hl := argsRep_length ha
      simp only [alloc.vec.Vec.is_empty, bind_ok, spec_ok, Expr.apply.injEq,
        alloc.vec.Vec.length, hl]
      cases ars with
      | nil => simp
      | cons a l =>
        simp [hnil]
        exact ⟨a.1, a.2, fun h => absurd rfl h⟩
  · unfold plan.scope_reasons.ungiven_arguments
    cases n <;> first | (exfalso; exact h1 _ _ _ rfl) | simp_all


theorem unresolved_name_eq {rp : ir.program.Program} {s : plan.typing.Scope}
    {n : ir.program.Node} (h : ∀ d m args, n ≠ ir.program.Node.Apply d m args) :
    plan.scope_reasons.unresolved_name rp s n =
      (do let b ← plan.scope.name_ok rp s n; ok (¬ b)) := by
  cases n <;> first | rfl | exact absurd rfl (h _ _ _)

theorem unresolved_name_spec (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {s : plan.typing.Scope}
    {Γ : Scope} (env : scopeA_Env rp ra P A s Γ) {i : Nat} {e : Expr} {n : ir.program.Node}
    (hE : ExprRep rp.exprs.nodes.val i e) (hn : rp.exprs.nodes.val[i]? = some n)
    (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') :
    plan.scope_reasons.unresolved_name rp s n ⦃ r =>
      r = true ↔ ¬ P.NameOk Γ e ∧ ∀ f m args, e ≠ .apply f m args ⦄ := by
  rcases exprRep_isApply hE hn with ⟨d, m, args, dl, ml, ars, rfl, rfl, hd, hm, ha⟩ | ⟨h1, h2⟩
  · unfold plan.scope_reasons.unresolved_name
    simp
  · rw [unresolved_name_eq h1]
    step with scopeA_name_ok hL env hE hn hfit as ⟨b, hb⟩
    constructor
    · intro h
      refine ⟨fun hok => ?_, h2⟩
      have := hb.mpr hok
      simp_all
    · rintro ⟨hno, -⟩
      cases hbb : b
      · simp
      · exact absurd (hb.mp hbb) hno

theorem innermost_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A)
    (K : List (Expr × Nat × Bool × Ann)) (kids : alloc.vec.Vec plan.occurrences.Occurrence)
    (hk : List.Forall₂ (OccurrenceRep rp ra) kids.val K) (hHE : ∀ x ∈ K, P.HasExpr x.1)
    (k0 : Usize) (hk0 : k0.val ≤ kids.val.length) :
    plan.scope_reasons.innermost_misfit_loop rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root ra
      kids k0 ⦃ r =>
      r = true ↔ ∀ j, k0.val ≤ j → j < K.length → ∀ x, K[j]? = some x →
        Ann.Fits x.2.2.2 x.1 ⦄ := by
  unfold plan.scope_reasons.innermost_misfit_loop
  have hlen := hk.length_eq
  refine spec_mono (scopeA_all_loop (n := kids.val.length)
    (body := fun k1 => plan.scope_reasons.innermost_misfit_loop.body rp.exprs.nodes rp.exprs.slots
      rp.definitions rp.measures rp.root ra kids k1)
    (P := fun j => ∀ x, K[j]? = some x → Ann.Fits x.2.2.2 x.1) ?_ ?_ k0 hk0) ?_
  · intro j hj
    unfold plan.scope_reasons.innermost_misfit_loop.body
    have hj' : j < alloc.vec.Vec.len kids := (vec_len_lt kids j).mpr hj
    simp only [hj', ↓reduceIte]
    obtain ⟨x, hx⟩ : ∃ x, K[j.val]? = some x := ⟨K[j.val]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨o, ho, horep⟩ := forall₂_getElem?' hk hx
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx j ho]
    simp only [bind_ok]
    obtain ⟨b, hb, hiff⟩ := Decide.fits_proof rp ra P A o.expr o.ann x.1 x.2.2.2 hin
      (hHE x (List.mem_of_getElem? hx)) horep.1 horep.2.2.2
    have hb' : plan.scope.fits { exprs := { nodes := rp.exprs.nodes, slots := rp.exprs.slots }, definitions := rp.definitions, measures := rp.measures, root := rp.root } ra o.expr o.ann = ok b := hb
    rw [hb']
    simp only [bind_ok]
    cases hbb : b
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, true_and]
      intro hall
      exact (by simpa [hbb] using hiff.mpr (hall x hx))
    · simp only [↓reduceIte]
      step as ⟨k1, hk1⟩
      refine ⟨hk1, fun x' hx' => ?_⟩
      rw [hx] at hx'
      cases hx'
      exact hiff.mp (by simp [hbb])
  · intro j hj
    unfold plan.scope_reasons.innermost_misfit_loop.body
    have : ¬ j < alloc.vec.Vec.len kids := fun h => by
      have := (vec_len_lt kids j).mp h; omega
    simp only [this, ↓reduceIte]
  · intro r hr
    rw [hr, ← hlen]


theorem kidsB_getElem?_map (e : Expr) (a : Ann) (b : Bool) (j : Nat) :
    (kidsB (e, a, b))[j]? = ((kidsOf 0 b a e)[j]?).map fun k => (k.1, k.2.2.2, k.2.2.1) := by
  rw [kidsB_eq_kidsOf]
  simp only [List.getElem?_map]

theorem innermost_iff (e : Expr) (a : Ann) (b : Bool) :
    Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (e, a) ↔
      e.parts.length ≠ a.parts.length ∧
        ∀ (j : Nat) (k : Expr × Nat × Bool × Ann), (kidsOf 0 b a e)[j]? = some k →
          Ann.Fits k.2.2.2 k.1 := by
  have hstep : (∀ i b' (n' : Expr × Ann), Expr.AnnStep b (e, a) i b' n' → Ann.Fits n'.2 n'.1) ↔
      ∀ (j : Nat) (k : Expr × Nat × Bool × Ann), (kidsOf 0 b a e)[j]? = some k →
          Ann.Fits k.2.2.2 k.1 := by
    constructor
    · intro h j k hk
      have hkb : (kidsB (e, a, b))[j]? = some (k.1, k.2.2.2, k.2.2.1) := by
        rw [kidsB_getElem?_map, hk]; rfl
      obtain ⟨h1, h2, h3⟩ := (kidsB_getElem? e a b j k.1 k.2.2.2 k.2.2.1).mp hkb
      exact h j k.2.2.1 (k.1, k.2.2.2) ⟨h1, h2, h3⟩
    · rintro h i b' ⟨x, xa⟩ ⟨h1, h2, h3⟩
      have hkb := (kidsB_getElem? e a b i x xa b').mpr ⟨h1, h2, h3⟩
      rw [kidsB_getElem?_map] at hkb
      cases hk : (kidsOf 0 b a e)[i]? with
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
    cases hk : (kidsOf 0 b a e)[i]? with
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
    (v : plan.scope_reasons.AnnPos) (hE : ExprRep rp.exprs.nodes.val v.expr.val nd.1)
    (hX : AnnRefRep ra v.ann nd.2.1) (hb : v.in_body = nd.2.2) :
    plan.scope_reasons.innermost_misfit rp ra v ⦃ r =>
      r = true ↔ Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) nd.2.2
        (nd.1, nd.2.1) ⦄ := by
  unfold plan.scope_reasons.innermost_misfit
  obtain ⟨e, a, b⟩ := nd
  simp only at hHE hX hb ⊢
  obtain ⟨n, hn⟩ := occ_exprrep_node hE
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx v.expr hn]
  simp only [bind_ok]
  have hpl : e.parts.length ≤ Usize.max := hasExpr_parts_le hin.2.2.2.2.1 hHE
  have hPR := ExprRep.parts_rep hE hn
  have hnl : (nodeParts n).length ≤ Usize.max := by rw [hPR.length_eq]; exact hpl
  obtain ⟨vp, hvp, hids⟩ := node_parts_ids n hnl
  have hrel := forall₂_ids_parts hids hPR
  have hvl : vp.val.length = e.parts.length := hrel.length_eq
  rw [hvp]
  simp only [bind_ok]
  obtain ⟨cnt, hcnt, hcv⟩ := AnnRefRep.parts_len hX
  rw [hcnt]
  simp only [bind_ok]
  have hne_iff : alloc.vec.Vec.len vp = cnt ↔ e.parts.length = a.parts.length := by
    constructor
    · intro h
      have := congrArg (fun u : Usize => u.val) h
      rw [vec_len_val, hvl, hcv] at this
      exact this
    · intro h
      apply UScalar.eq_of_val_eq
      rw [vec_len_val, hvl, hcv]
      exact h
  by_cases heq : alloc.vec.Vec.len vp = cnt
  · simp only [heq, ↓reduceIte, spec_ok]
    have hl := hne_iff.mp heq
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd hl ((innermost_iff e a b).mp h).1
  · simp only [heq, ↓reduceIte]
    have hl : e.parts.length ≠ a.parts.length := fun h => heq (hne_iff.mpr h)
    obtain ⟨kids, hkids, hkrep⟩ := children_spec hin
      { expr := v.expr, frames := 0#u128, in_body := v.in_body, ann := v.ann } e a hE hX hpl 0
      (by simp)
    rw [hkids]
    simp only [bind_ok]
    have hkrep' : List.Forall₂ (OccurrenceRep rp ra) kids.val (kidsOf 0 b a e) := by
      rw [← hb]
      exact hkrep
    have hHE' : ∀ x ∈ kidsOf 0 b a e, P.HasExpr x.1 := fun x hx =>
      hasExpr_of_sub hHE (Relation.ReflTransGen.single (kidsOf_mem_parts hx))
    step with innermost_loop_spec hin (kidsOf 0 b a e) kids hkrep' hHE' 0#usize (by simp) as ⟨r, hr⟩
    rw [hr, innermost_iff]
    constructor
    · intro h
      exact ⟨hl, fun j k hk => h j (by simp) (List.getElem?_eq_some_iff.mp hk).1 k hk⟩
    · rintro ⟨-, h⟩ j - - k hk
      exact h j k hk

end Lemma.Link.SC
