module
public import Proofs.Plan.ScopeOk

/-! `closed`, `closed_below` and `scope_ok` of `engine/src/core/plan/scope.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The application binds every member of the definition `f` whose expression is a `given`. -/
theorem scopeA_closed {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (f : Usize) (hf : f.val < rp.definitions.val.length) (args : Slice ir.program.Argument)
    (ars : List (Nat × Expr)) (hA : ArgsRep rp.exprs.nodes.val args.val ars) :
    plan.scope.closed rp f args ⦃ r => r = true ↔ P.Closed f.val ars ⦄ := by
  unfold plan.scope.closed
  have hlen := hP.1.length_eq
  have hfP : f.val < P.definitions.length := by omega
  have hD : DefRep rp.exprs.nodes.val (rp.definitions.val[f.val]'hf) (P.definitions[f.val]'hfP) :=
    forall₂_getElem hP.1 hf hfP
  step as ⟨d, hd⟩
  have hd' : d = rp.definitions.val[f.val]'hf := hd
  have hD' : DefRep rp.exprs.nodes.val d (P.definitions[f.val]'hfP) := by rw [hd']; exact hD
  have hlab := scopeA_args_labels hA
  unfold plan.scope.closed_loop0
  have h := scopeA_all_loop (n := d.members.val.length)
    (plan.scope.closed_loop0.body rp.exprs args d)
    (P := fun i => ∀ mm, (P.definitions[f.val]'hfP).members[i]? = some mm → mm.expr.IsGiven →
      mm.label ∈ ars.map Prod.fst) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    have hml := hD'.1.length_eq
    constructor
    · intro hall D hDe mm hmm hg
      have hDe' : D = P.definitions[f.val]'hfP := by
        rw [List.getElem?_eq_getElem hfP] at hDe; exact (Option.some.inj hDe).symm
      subst hDe'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmm
      exact hall j (by simp) (by omega) _ (by simp [hj]) hg
    · intro hall j _ hj mm hmm hg
      exact hall _ (by simp [List.getElem?_eq_getElem hfP]) mm (List.mem_of_getElem? hmm) hg
  · intro i hi
    unfold plan.scope.closed_loop0.body
    have hlt : i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    have hml := hD'.1.length_eq
    step as ⟨m, hm⟩
    have hiD : i.val < (P.definitions[f.val]'hfP).members.length := by omega
    have hMR : MemberRep rp.exprs.nodes.val m ((P.definitions[f.val]'hfP).members[i.val]) := by
      rw [hm]; exact forall₂_getElem hD'.1 hi hiD
    have hexp : ExprRep rp.exprs.nodes.val m.expr.val
        ((P.definitions[f.val]'hfP).members[i.val]).expr := hMR.2.2.2.1
    obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hexp
    have hlt0 : m.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
    step as ⟨n, hn⟩
    have hn' : rp.exprs.nodes.val[m.expr.val]? = some n := by
      rw [hn]; exact List.getElem?_eq_getElem hlt0
    have hi1 : i.val + 1 ≤ Usize.max := by have := d.members.property; omega
    rcases scopeA_given_dec hexp hn' with ⟨a1, b1, hn1, hg⟩ | ⟨hng, hng2⟩
    · subst hn1
      have hbl := scopeA_bound_loop args d.members i m (by simp [hm, hi]) false
      simp only []
      step with hbl as ⟨bound, hb⟩
      cases bound with
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        refine ⟨trivial, ?_⟩
        intro hall
        have := hall _ (List.getElem?_eq_getElem hiD) hg
        rw [← hlab] at this
        obtain ⟨a, ha, hl⟩ := List.mem_map.mp this
        have := hb.mpr (Or.inr ⟨a, ha, by
          have := hMR.1.1; rw [← this] at hl; exact UScalar.eq_of_val_eq hl⟩)
        simp at this
      | true =>
        simp only [ite_true]
        step as ⟨i2, hi2⟩
        refine ⟨hi2, ?_⟩
        intro mm hmm _
        have hmm' : mm = (P.definitions[f.val]'hfP).members[i.val] := by
          rw [List.getElem?_eq_getElem hiD] at hmm; exact (Option.some.inj hmm).symm
        subst hmm'
        rcases hb.mp rfl with hb0 | ⟨a, ha, hl⟩
        · exact absurd hb0 (by simp)
        · rw [← hlab]
          exact List.mem_map.mpr ⟨a, ha, by rw [hl]; exact hMR.1.1⟩
    · cases n with
      | Given a1 b1 => exact absurd rfl (hng a1 b1)
      | _ =>
        step as ⟨i2, hi2⟩
        refine ⟨hi2, ?_⟩
        intro mm hmm hg
        have hmm' : mm = (P.definitions[f.val]'hfP).members[i.val] := by
          rw [List.getElem?_eq_getElem hiD] at hmm; exact (Option.some.inj hmm).symm
        subst hmm'
        exact absurd hg hng2
  · intro i hi
    unfold plan.scope.closed_loop0.body
    have : ¬ i < alloc.vec.Vec.len d.members := by simp [UScalar.lt_equiv, hi]
    simp [this]

/-- A node is an application exactly when the expression it stands for is. -/
theorem scopeA_apply_dec {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (∃ f nm args fl nl ars, n = ir.program.Node.Apply f nm args ∧ e = .apply fl nl ars ∧
      NatRep f fl ∧ ArgsRep nodes args.val ars) ∨
    ((∀ f nm args, n ≠ ir.program.Node.Apply f nm args) ∧ ∀ fl nl ars, e ≠ .apply fl nl ars) := by
  cases h <;> simp_all <;> subst_vars <;> simp_all

/-- `closed_below`: with the decisions of `Program.Sealed`, the application of a definition of the
program is closed below. -/
theorem scopeA_closed_below {rp : ir.program.Program} {P : Program} {A : Annotations}
    (hP : ProgramRep rp P) (sealed : Slice Bool) (hS : SealedRep sealed.val P A)
    (f : Usize) (hf : f.val < rp.definitions.val.length) (args : Slice ir.program.Argument)
    (ars : List (Nat × Expr)) (hA : ArgsRep rp.exprs.nodes.val args.val ars) :
    plan.scope.closed_below rp sealed f args ⦃ r => r = true ↔ P.ClosedBelow A f.val ars ⦄ := by
  unfold plan.scope.closed_below
  have hcl := scopeA_closed hP f hf args ars hA
  step with hcl as ⟨b, hb⟩
  have hfs : f.val < sealed.val.length := by rw [hS.1, ← hP.1.length_eq]; exact hf
  obtain ⟨c, hc⟩ : ∃ c, sealed.val[f.val]? = some c := ⟨_, List.getElem?_eq_getElem hfs⟩
  have hciff := hS.2 f.val c hc
  cases b with
  | true =>
    simp only [↓reduceIte]
    have hix : Slice.index_usize sealed f = ok c := by simp [Slice.index_usize, hc]
    rw [hix]
    simp only [spec_ok]
    unfold Program.ClosedBelow
    rw [← hciff]
    exact ⟨fun h => ⟨hb.mp rfl, h⟩, fun h => h.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    unfold Program.ClosedBelow
    exact ⟨fun h => absurd h (by simp), fun h => absurd (hb.mpr h.1) (by simp)⟩

/-- Every occurrence that is an application is of a definition of the program and, in the body of
a list operator, closed below. -/
theorem scopeA_scope_ok_loop {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hP : ProgramRep rp P) (sealed : Slice Bool)
    (hS : SealedRep sealed.val P A) (occs : Slice plan.occurrences.Occurrence)
    (L : List (Expr × Bool × Ann))
    (hF : List.Forall₂ (OccurrenceRep rp ra) occs.val L) :
    plan.scope.applications_ok_loop rp sealed occs 0#usize ⦃ r => r = true ↔ ∀ o ∈ L,
      ∀ f n args, o.1 = .apply f n args →
        f < P.definitions.length ∧ (o.2.1 = true → P.ClosedBelow A f args) ⦄ := by
  unfold plan.scope.applications_ok_loop
  have hl := hF.length_eq
  have hlen := hP.1.length_eq
  have h := scopeA_all_loop (n := occs.val.length) (plan.scope.applications_ok_loop.body rp sealed occs)
    (P := fun j => ∀ o, L[j]? = some o → ∀ f n args, o.1 = .apply f n args →
        f < P.definitions.length ∧ (o.2.1 = true → P.ClosedBelow A f args)) ?_ ?_ 0#usize
    (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      exact hall j (by simp) (by omega) _ (by simp [hj])
    · intro hall j _ hj o ho
      exact hall o (List.mem_of_getElem? ho)
  · intro i hi
    unfold plan.scope.applications_ok_loop.body
    have hlt : i < Slice.len occs := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    step as ⟨o, ho⟩
    obtain ⟨hE, hb, -⟩ := forall₂_getElem hF hi (by omega)
    have hE' : ExprRep rp.exprs.nodes.val o.expr.val L[i.val].1 := by rw [ho]; exact hE
    have hb' : o.in_body = L[i.val].2.1 := by rw [ho]; exact hb
    obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hE'
    have hlt0 : o.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
    step as ⟨nd, hnd⟩
    have hnd' : rp.exprs.nodes.val[o.expr.val]? = some nd := by
      rw [hnd]; exact List.getElem?_eq_getElem hlt0
    have hi1 : i.val + 1 ≤ Usize.max := by have := occs.property; omega
    have hLi : L[i.val]? = some L[i.val] := List.getElem?_eq_getElem (by omega)
    rcases scopeA_apply_dec hE' hnd' with ⟨f, nm, args, fl, nl, ars, rfl, he, hd, ha⟩ | ⟨hna, hea⟩
    · by_cases hge : f ≥ alloc.vec.Vec.len rp.definitions
      · simp only [hge, ite_true, spec_ok]
        refine ⟨trivial, ?_⟩
        intro hall
        have := hall _ hLi fl nl ars (by rw [he])
        have : f.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
        have := hd.1
        omega
      · simp only [hge, ite_false]
        have hfl : f.val < rp.definitions.val.length := by
          have : ¬ f.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
          omega
        by_cases hib : o.in_body = true
        · simp only [hib, ite_true]
          have hcl := scopeA_closed_below hP sealed hS f hfl (alloc.vec.Vec.deref args) ars
            (by simpa [Lemma.Proofs.deref_val] using ha)
          step with hcl as ⟨b, hb2⟩
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ite_false, spec_ok]
            refine ⟨trivial, ?_⟩
            intro hall
            have := (hall _ hLi fl nl ars (by rw [he])).2 (by rw [← hb']; exact hib)
            rw [← hd.1] at this
            exact absurd (hb2.mpr this) (by simp)
          | true =>
            simp only [ite_true]
            step as ⟨i3, hi3⟩
            refine ⟨hi3, ?_⟩
            intro o' ho' f' n' args' he'
            rw [hLi] at ho'
            obtain rfl := Option.some.inj ho'
            rw [he] at he'
            obtain ⟨rfl, rfl, rfl⟩ := Expr.apply.inj he'
            refine ⟨by have := hd.1; omega, fun _ => ?_⟩
            rw [← hd.1]; exact hb2.mp rfl
        · simp only [hib, Bool.false_eq_true, ite_false]
          step as ⟨i3, hi3⟩
          refine ⟨hi3, ?_⟩
          intro o' ho' f' n' args' he'
          rw [hLi] at ho'
          obtain rfl := Option.some.inj ho'
          rw [he] at he'
          obtain ⟨rfl, rfl, rfl⟩ := Expr.apply.inj he'
          refine ⟨by have := hd.1; omega, fun hbo => ?_⟩
          exact absurd (hb'.trans hbo) hib
    · cases nd with
      | Apply f nm args => exact absurd rfl (hna f nm args)
      | _ =>
        step as ⟨i2, hi2⟩
        refine ⟨hi2, ?_⟩
        intro o' ho' f' n' args' he'
        rw [hLi] at ho'
        obtain rfl := Option.some.inj ho'
        exact absurd he' (hea f' n' args')
  · intro i hi
    unfold plan.scope.applications_ok_loop.body
    have : ¬ i < Slice.len occs := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

end Lemma.Link
