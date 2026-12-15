module
public import Proofs.Plan.ScopeLookup

/-! The loops of `engine/src/core/plan/scope.rs` that check the labels of an application, the members it
binds, the definitions of a projection and the sizes of the units of a factor. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The label of the argument `i` is the label of an earlier argument. -/
theorem scopeA_label_before (args : Slice ir.program.Argument) (i : Usize)
    (hi : i.val < args.val.length) :
    plan.scope.label_before args i ⦃ r => r = true ↔
      ∃ j, j < i.val ∧ ∃ a b, args.val[j]? = some a ∧ args.val[i.val]? = some b ∧
        a.label = b.label ⦄ := by
  unfold plan.scope.label_before plan.scope.label_before_loop
  have h := scopeA_any_loop (n := i.val) (plan.scope.label_before_loop.body args i)
    (P := fun j => ∃ a b, args.val[j]? = some a ∧ args.val[i.val]? = some b ∧ a.label = b.label)
    ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    simp
  · intro j hj
    unfold plan.scope.label_before_loop.body
    have hjlt : j < i := by scalar_tac
    simp only [hjlt, ite_true]
    have hj2 : j.val < args.val.length := by omega
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    split_ifs with he
    · simp only [spec_ok]
      refine ⟨trivial, a, a1, ?_, ?_, ?_⟩
      · simp [ha, hj2]
      · simp [ha1, hi]
      · rw [he]
    · have hj1 : j.val + 1 ≤ Usize.max := by have := args.property; omega
      step as ⟨j1, hj1'⟩
      refine ⟨hj1', ?_⟩
      rintro ⟨a', b', ha', hb', hl⟩
      apply he
      have e1 : a' = a := by
        have : args.val[j.val]? = some a := by simp [ha, hj2]
        rw [this] at ha'; exact (Option.some.inj ha').symm
      have e2 : b' = a1 := by
        have : args.val[i.val]? = some a1 := by simp [ha1, hi]
        rw [this] at hb'; exact (Option.some.inj hb').symm
      rw [← e1, ← e2]; exact hl
  · intro j hj
    unfold plan.scope.label_before_loop.body
    have : ¬ j < i := by scalar_tac
    simp [this]

/-- The labels of the arguments are distinct. -/
theorem scopeA_labels_distinct (args : Slice ir.program.Argument) :
    plan.scope.labels_distinct args ⦃ r => r = true ↔ (args.val.map (·.label.val)).Nodup ⦄ := by
  unfold plan.scope.labels_distinct plan.scope.labels_distinct_loop
  have h := scopeA_all_loop (n := args.val.length) (plan.scope.labels_distinct_loop.body args)
    (P := fun i => ¬ ∃ j, j < i ∧ ∃ a b, args.val[j]? = some a ∧ args.val[i]? = some b ∧
      a.label = b.label) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    rw [List.Nodup, List.pairwise_iff_getElem]
    constructor
    · intro hall i j hi hj hij heq
      simp only [List.getElem_map] at heq
      have hj' : j < args.val.length := by simpa using hj
      have hi' : i < args.val.length := by simpa using hi
      refine hall j (by simp) hj' ⟨i, hij, args.val[i], args.val[j], by simp [hi'], by simp [hj'], ?_⟩
      exact UScalar.eq_of_val_eq heq
    · intro hall j _ hj
      rintro ⟨i, hij, a, b, ha, hb, hl⟩
      have hi' : i < args.val.length := by omega
      have e1 : a = args.val[i] := by
        rw [List.getElem?_eq_getElem hi'] at ha; exact (Option.some.inj ha).symm
      have e2 : b = args.val[j] := by
        rw [List.getElem?_eq_getElem hj] at hb; exact (Option.some.inj hb).symm
      subst e1; subst e2
      exact hall i j (by simpa using hi') (by simpa using hj) hij (by simp [hl])
  · intro i hi
    unfold plan.scope.labels_distinct_loop.body
    have hlt : i < Slice.len args := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    have hf := scopeA_label_before args i hi
    step with hf as ⟨b, hb⟩
    split_ifs with he
    · simp only [spec_ok]
      refine ⟨trivial, ?_⟩
      simp only [not_not]
      exact hb.mp he
    · have : i.val + 1 ≤ Usize.max := by have := args.property; omega
      step as ⟨i2, hi2⟩
      refine ⟨hi2, ?_⟩
      intro hex
      exact he (hb.mpr hex)
  · intro i hi
    unfold plan.scope.labels_distinct_loop.body
    have : ¬ i < Slice.len args := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

/-- A node is a `given` exactly when the expression it stands for is. -/
theorem scopeA_given_dec {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (∃ a b, n = ir.program.Node.Given a b ∧ e.IsGiven) ∨
      ((∀ a b, n ≠ ir.program.Node.Given a b) ∧ ¬ e.IsGiven) := by
  cases h <;> simp_all [Expr.IsGiven] <;> subst_vars <;> simp

theorem scopeA_project_ok {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (l : Usize) (s : Slice Usize) :
    plan.scope.project_ok rp l s ⦃ r =>
      r = true ↔ ∀ x ∈ s.val, (P.memberTy x.val l.val).isSome = true ⦄ := by
  unfold plan.scope.project_ok plan.scope.project_ok_loop
  have h := scopeA_all_loop (n := s.val.length) (plan.scope.project_ok_loop.body rp l s)
    (P := fun j => ∀ x, s.val[j]? = some x → (P.memberTy x.val l.val).isSome = true) ?_ ?_
    0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hall j (by simp) hj _ (by simp [hj])
    · intro hall j _ hj x hx
      exact hall x (List.mem_of_getElem? hx)
  · intro i hi
    unfold plan.scope.project_ok_loop.body
    have hlt : i < Slice.len s := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    step as ⟨x, hx⟩
    have hm := scopeA_member_ty hP x l
    step with hm as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Option.isNone_none, ite_true, spec_ok]
      refine ⟨trivial, ?_⟩
      intro hall
      have := hall x (by simp [hx, hi])
      simp at ho
      simp [ho] at this
    | some t =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      have : i.val + 1 ≤ Usize.max := by have := s.property; omega
      step as ⟨i2, hi2⟩
      refine ⟨hi2, ?_⟩
      intro y hy
      have : y = x := by rw [hx]; simp [hi] at hy; exact hy.symm
      subst this
      exact ho.mp (by simp)
  · intro i hi
    unfold plan.scope.project_ok_loop.body
    have : ¬ i < Slice.len s := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

theorem scopeA_sizes_exist {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (ss : Slice Usize) (m u : Usize) :
    plan.scope.sizes_exist rp ss m u ⦃ r => r = true ↔ ∀ x ∈ ss.val,
      ((P.definitions[x.val]?).bind (·.size m.val u.val)).isSome = true ⦄ := by
  unfold plan.scope.sizes_exist plan.scope.sizes_exist_loop
  have h := scopeA_all_loop (n := ss.val.length) (plan.scope.sizes_exist_loop.body rp ss m u)
    (P := fun j => ∀ x, ss.val[j]? = some x →
      ((P.definitions[x.val]?).bind (·.size m.val u.val)).isSome = true) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hall j (by simp) hj _ (by simp [hj])
    · intro hall j _ hj x hx
      exact hall x (List.mem_of_getElem? hx)
  · intro i hi
    unfold plan.scope.sizes_exist_loop.body
    have hlt : i < Slice.len ss := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    step as ⟨x, hx⟩
    have hlen := hP.1.length_eq
    by_cases hge : x ≥ alloc.vec.Vec.len rp.definitions
    · simp only [hge, ite_true, spec_ok]
      refine ⟨trivial, ?_⟩
      intro hall
      have := hall x (by simp [hx, hi])
      have hx' : P.definitions.length ≤ x.val := by
        have : x.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
        omega
      simp [List.getElem?_eq_none hx'] at this
    · simp only [hge, ite_false]
      have hxl : x.val < rp.definitions.val.length := by
        have : ¬ x.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
        omega
      step as ⟨d, hd⟩
      have hD : DefRep rp.exprs.nodes.val d (P.definitions[x.val]'(by omega)) := by
        rw [hd]; exact forall₂_getElem hP.1 hxl (by omega)
      have hf := scopeA_find_size hD m u
      step with hf as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [Option.isNone_none, ite_true, spec_ok]
        refine ⟨trivial, ?_⟩
        intro hall
        have := hall x (by simp [hx, hi])
        simp [List.getElem?_eq_getElem (show x.val < P.definitions.length by omega)] at this ho
        simp [ho] at this
      | some t =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        have : i.val + 1 ≤ Usize.max := by have := ss.property; omega
        step as ⟨i2, hi2⟩
        refine ⟨hi2, ?_⟩
        intro y hy
        have : y = x := by rw [hx]; simp [hi] at hy; exact hy.symm
        subst this
        simp [List.getElem?_eq_getElem (show y.val < P.definitions.length by omega)]
        simpa using ho
  · intro i hi
    unfold plan.scope.sizes_exist_loop.body
    have : ¬ i < Slice.len ss := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

theorem scopeA_exprrep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

theorem scopeA_args_get {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) {j : Nat} {ra : ir.program.Argument}
    (hj : args[j]? = some ra) :
    ∃ a, ars[j]? = some a ∧ NatRep ra.label a.1 ∧ ExprRep nodes ra.expr.val a.2 := by
  induction args generalizing ars j with
  | nil => simp at hj
  | cons x xs ih =>
    cases h with
    | cons hl he hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, hl, he⟩
      | succ j => exact ih hr hj

theorem scopeA_args_length {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) : args.length = ars.length := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | cons hl he hr => simp [ih hr]

theorem scopeA_args_get' {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) {j : Nat} {a : Nat × Expr}
    (hj : ars[j]? = some a) :
    ∃ ra, args[j]? = some ra ∧ NatRep ra.label a.1 ∧ ExprRep nodes ra.expr.val a.2 := by
  induction args generalizing ars j with
  | nil => cases h; simp at hj
  | cons x xs ih =>
    cases h with
    | cons hl he hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, hl, he⟩
      | succ j => exact ih hr hj

/-- Every argument binds a member of the definition `f` whose expression is a `given`. -/
theorem scopeA_arguments_given {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    (f : Usize) (hf : f.val < rp.definitions.val.length) (args : Slice ir.program.Argument)
    (ars : List (Nat × Expr)) (hA : ArgsRep rp.exprs.nodes.val args.val ars) :
    plan.scope.arguments_given rp f args ⦃ r => r = true ↔ ∀ a ∈ ars,
      ∃ m, ((P.definitions[f.val]?).bind (·.member a.1)) = some m ∧ m.expr.IsGiven ⦄ := by
  unfold plan.scope.arguments_given plan.scope.arguments_given_loop
  have hlen := hP.1.length_eq
  have hfP : f.val < P.definitions.length := by omega
  have h := scopeA_all_loop (n := args.val.length) (plan.scope.arguments_given_loop.body rp f args)
    (P := fun j => ∀ a, ars[j]? = some a →
      ∃ m, ((P.definitions[f.val]?).bind (·.member a.1)) = some m ∧ m.expr.IsGiven) ?_ ?_
    0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    have hl := scopeA_args_length hA
    constructor
    · intro hall a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact hall j (by simp) (by omega) _ (by simp [hj])
    · intro hall j _ hj a ha
      exact hall a (List.mem_of_getElem? ha)
  · intro i hi
    unfold plan.scope.arguments_given_loop.body
    have hlt : i < Slice.len args := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    have hD : DefRep rp.exprs.nodes.val (rp.definitions.val[f.val]'hf) (P.definitions[f.val]'hfP) :=
      forall₂_getElem hP.1 hf hfP
    step as ⟨d, hd⟩
    have hd' : d = rp.definitions.val[f.val]'hf := hd
    step as ⟨a, ha⟩
    obtain ⟨b, hb, hlab, hexp⟩ := scopeA_args_get hA (j := i.val) (ra := a)
      (by rw [ha]; exact List.getElem?_eq_getElem hi)
    have hD' : DefRep rp.exprs.nodes.val d (P.definitions[f.val]'hfP) := by rw [hd']; exact hD
    have hfm := scopeA_find_member hD' a.label
    step with hfm as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨trivial, ?_⟩
      intro hall
      obtain ⟨m, hm, -⟩ := hall b hb
      have : (P.definitions[f.val]?).bind (·.member b.1) = none := by
        have : (P.definitions[f.val]'hfP).member b.1 = none := by rw [← hlab.1]; exact ho
        simp [List.getElem?_eq_getElem hfP, this]
      simp [this] at hm
    | some k =>
      obtain ⟨mm, hmm, hfm'⟩ := ho
      have hk : k.val < d.members.val.length := by
        have := (List.getElem?_eq_some_iff.mp hmm).1
        have := hD'.1.length_eq
        omega
      have hkD : k.val < (P.definitions[f.val]'hfP).members.length := by
        have := hD'.1.length_eq; omega
      step as ⟨m, hm⟩
      have hMR : MemberRep rp.exprs.nodes.val m mm := by
        have := forall₂_getElem hD'.1 hk hkD
        have e : mm = (P.definitions[f.val]'hfP).members[k.val] := by
          have := List.getElem?_eq_getElem hkD
          rw [this] at hmm; exact (Option.some.inj hmm).symm
        rw [hm, e]; exact this
      have hexp' : ExprRep rp.exprs.nodes.val m.expr.val mm.expr := hMR.2.2.2
      obtain ⟨n0, hn0⟩ := scopeA_exprrep_node hexp'
      have hlt0 : m.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
      step as ⟨n, hn⟩
      have hn' : rp.exprs.nodes.val[m.expr.val]? = some n := by
        rw [hn]; exact List.getElem?_eq_getElem hlt0
      have hmem : (P.definitions[f.val]?).bind (·.member b.1) = some mm := by
        have : (P.definitions[f.val]'hfP).member b.1 = some mm := by rw [← hlab.1]; exact hfm'
        simp [List.getElem?_eq_getElem hfP, this]
      rcases scopeA_given_dec hexp' hn' with ⟨a1, b1, hn1, hg⟩ | ⟨hng, hng2⟩
      · subst hn1
        simp only [bind_ok, ite_true]
        have : i.val + 1 ≤ Usize.max := by have := args.property; omega
        step as ⟨i2, hi2⟩
        refine ⟨hi2, ?_⟩
        intro a' ha'
        have : a' = b := by rw [hb] at ha'; exact (Option.some.inj ha').symm
        subst this
        exact ⟨mm, hmem, hg⟩
      · have hb0 : (match n with | _ => (false : Bool)) = false := rfl
        cases n with
        | Given a1 b1 => exact absurd rfl (hng a1 b1)
        | _ =>
          simp only [bind_ok, Bool.false_eq_true, ite_false, spec_ok]
          refine ⟨trivial, ?_⟩
          intro hall
          obtain ⟨m', hm', hg'⟩ := hall b hb
          rw [hmem] at hm'
          exact hng2 (Option.some.inj hm' ▸ hg')
  · intro i hi
    unfold plan.scope.arguments_given_loop.body
    have : ¬ i < Slice.len args := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

end Lemma.Link
