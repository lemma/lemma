module
public import Proofs.Plan.ScopeFits2

/-! `names_distinct` and `scope_ok` of `engine/src/core/plan/scope.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The name that an application of the Lean has. -/
def scopeA_nameOf : Expr → Option Nat
  | .apply _ n _ => some n
  | _ => none

/-- The name that an application node has. -/
def scopeA_nameOfNode : ir.program.Node → Option Usize
  | .Apply _ n _ => some n
  | _ => none

theorem scopeA_name_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) {n : ir.program.Node} (hn : nodes[i]? = some n) :
    (scopeA_nameOfNode n).map (·.val) = scopeA_nameOf e := by
  cases h <;> simp_all [scopeA_nameOfNode, scopeA_nameOf] <;> subst_vars <;> simp_all [NatRep]

theorem scopeA_names_collect {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (occs : Slice plan.occurrences.Occurrence) (L : List (Expr × Bool × Ann))
    (hF : List.Forall₂ (OccurrenceRep rp ra) occs.val L) :
    plan.scope.names_distinct_loop0 rp occs (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      r.val.map (·.val) = L.filterMap (fun o => scopeA_nameOf o.1) ⦄ := by
  unfold plan.scope.names_distinct_loop0
  have hl := hF.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => occs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occs.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val.map (·.val) = (L.take q.2.val).filterMap (fun o => scopeA_nameOf o.1))
  · rintro ⟨names, i⟩ ⟨hi, hlen, hn⟩
    simp only at hi hlen hn ⊢
    unfold plan.scope.names_distinct_loop0.body
    simp only []
    by_cases hlt : i.val < occs.val.length
    · have hlt' : i < Slice.len occs := by simpa [Slice.len, UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨o, ho⟩
      obtain ⟨hE, -⟩ := forall₂_getElem hF hlt (by omega)
      have hE' : ExprRep rp.exprs.nodes.val o.expr.val L[i.val].1 := by rw [ho]; exact hE
      obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hE'
      have hlt0 : o.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
      step as ⟨nd, hnd⟩
      have hnd' : rp.exprs.nodes.val[o.expr.val]? = some nd := by
        rw [hnd]; exact List.getElem?_eq_getElem hlt0
      have hname := scopeA_name_rep hE' hnd'
      have hi1 : i.val + 1 ≤ Usize.max := by have := occs.property; omega
      have hti : (L.take (i.val + 1)).filterMap (fun o => scopeA_nameOf o.1) =
          (L.take i.val).filterMap (fun o => scopeA_nameOf o.1) ++
            (scopeA_nameOf L[i.val].1).toList := by
        rw [List.take_add_one, List.filterMap_append, List.getElem?_eq_getElem (by omega)]
        simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil]
        cases scopeA_nameOf L[i.val].1 <;> rfl
      cases nd with
      | Apply a n1 a1 =>
        have hnm : scopeA_nameOf L[i.val].1 = some n1.val := by
          simpa [scopeA_nameOfNode] using hname.symm
        have hcap : names.val.length < Usize.max := by omega
        step as ⟨names1, hnames1⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, by simp [hnames1]; omega, ?_, by omega⟩
        rw [hi2, hti, hnm, ← hn, hnames1]
        simp
      | _ =>
        have hnm : scopeA_nameOf L[i.val].1 = none := by
          simpa [scopeA_nameOfNode] using hname.symm
        simp only [bind_ok]
        step as ⟨i2, hi2⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hi2, hti, hnm, ← hn]
        simp
    · have hlt' : ¬ i < Slice.len occs := by simp [Slice.len, UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      have h1 : occs.val.length ≤ i.val := by omega
      rw [hn, List.take_of_length_le (by omega)]
  · refine ⟨by simp, by simp, by simp⟩

theorem scopeA_name_before (names : Slice Usize) (i : Usize) (hi : i.val < names.val.length) :
    plan.scope.name_before names i ⦃ r => r = true ↔
      ∃ j, j < i.val ∧ ∃ a b, names.val[j]? = some a ∧ names.val[i.val]? = some b ∧ a = b ⦄ := by
  unfold plan.scope.name_before plan.scope.name_before_loop
  have h := scopeA_any_loop (n := i.val) (plan.scope.name_before_loop.body names i)
    (P := fun j => ∃ a b, names.val[j]? = some a ∧ names.val[i.val]? = some b ∧ a = b)
    ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    simp
  · intro j hj
    unfold plan.scope.name_before_loop.body
    have hjlt : j < i := by scalar_tac
    simp only [hjlt, ite_true]
    have hj2 : j.val < names.val.length := by omega
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    split_ifs with he
    · simp only [spec_ok]
      refine ⟨trivial, a, a1, ?_, ?_, ?_⟩
      · simp [ha, hj2]
      · simp [ha1, hi]
      · exact he
    · have hj1 : j.val + 1 ≤ Usize.max := by have := names.property; omega
      step as ⟨j1, hj1'⟩
      refine ⟨hj1', ?_⟩
      rintro ⟨a', b', ha', hb', hl⟩
      apply he
      have e1 : a' = a := by
        have : names.val[j.val]? = some a := by simp [ha, hj2]
        rw [this] at ha'; exact (Option.some.inj ha').symm
      have e2 : b' = a1 := by
        have : names.val[i.val]? = some a1 := by simp [ha1, hi]
        rw [this] at hb'; exact (Option.some.inj hb').symm
      rw [← e1, ← e2]; exact hl
  · intro j hj
    unfold plan.scope.name_before_loop.body
    have : ¬ j < i := by scalar_tac
    simp [this]

theorem scopeA_names_nodup (names : alloc.vec.Vec Usize) :
    plan.scope.names_distinct_loop1 names 0#usize ⦃ r =>
      r = true ↔ (names.val.map (·.val)).Nodup ⦄ := by
  unfold plan.scope.names_distinct_loop1
  have h := scopeA_all_loop (n := names.val.length) (plan.scope.names_distinct_loop1.body names)
    (P := fun i => ¬ ∃ j, j < i ∧ ∃ a b, names.val[j]? = some a ∧ names.val[i]? = some b ∧ a = b)
    ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    rw [List.Nodup, List.pairwise_iff_getElem]
    constructor
    · intro hall i j hi hj hij heq
      simp only [List.getElem_map] at heq
      have hj' : j < names.val.length := by simpa using hj
      have hi' : i < names.val.length := by simpa using hi
      refine hall j (by simp) hj' ⟨i, hij, names.val[i], names.val[j], by simp [hi'], by simp [hj'], ?_⟩
      exact UScalar.eq_of_val_eq heq
    · intro hall j _ hj
      rintro ⟨i, hij, a, b, ha, hb, hl⟩
      have hi' : i < names.val.length := by omega
      have e1 : a = names.val[i] := by
        rw [List.getElem?_eq_getElem hi'] at ha; exact (Option.some.inj ha).symm
      have e2 : b = names.val[j] := by
        rw [List.getElem?_eq_getElem hj] at hb; exact (Option.some.inj hb).symm
      subst e1; subst e2
      exact hall i j (by simpa using hi') (by simpa using hj) hij (by simp [hl])
  · intro i hi
    unfold plan.scope.names_distinct_loop1.body
    have hlt : i < alloc.vec.Vec.len names := by simpa [UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    have hf := scopeA_name_before (alloc.vec.Vec.deref names) i (by simpa [Lemma.Proofs.deref_val] using hi)
    step with hf as ⟨b, hb⟩
    split_ifs with he
    · simp only [spec_ok]
      refine ⟨trivial, ?_⟩
      simp only [not_not]
      have := hb.mp he
      simpa [Lemma.Proofs.deref_val] using this
    · have : i.val + 1 ≤ Usize.max := by have := names.property; omega
      step as ⟨i2, hi2⟩
      refine ⟨hi2, ?_⟩
      intro hex
      exact he (hb.mpr (by simpa [Lemma.Proofs.deref_val] using hex))
  · intro i hi
    unfold plan.scope.names_distinct_loop1.body
    have : ¬ i < alloc.vec.Vec.len names := by simp [UScalar.lt_equiv, hi]
    simp [this]

theorem scopeA_names_eq (A : Annotations) (dl : Nat) (D : Definition) :
    D.names A dl = (D.occs A dl).filterMap (fun o => scopeA_nameOf o.1) := by
  unfold Definition.names
  congr 1

/-- `names_distinct` decides that the names of the applications of a definition are distinct. -/
theorem scopeA_names_distinct {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {A : Annotations} (occs : Slice plan.occurrences.Occurrence) (dl : Nat)
    (D : Definition)
    (hF : List.Forall₂ (OccurrenceRep rp ra) occs.val (D.occs A dl)) :
    Decides (plan.scope.names_distinct rp occs) (D.names A dl).Nodup := by
  have h : plan.scope.names_distinct rp occs ⦃ r => r = true ↔ (D.names A dl).Nodup ⦄ := by
    unfold plan.scope.names_distinct
    have hc := scopeA_names_collect occs _ hF
    step with hc as ⟨names, hnames⟩
    have hn := scopeA_names_nodup names
    refine spec_mono hn ?_
    intro r hr
    rw [hr, hnames, scopeA_names_eq]
  obtain ⟨b, hb, hiff⟩ := Lemma.Proofs.spec_imp_exists h
  exact ⟨b, hb, hiff⟩

/-- The label of a member is the label of an argument. -/
theorem scopeA_bound_loop (args : Slice ir.program.Argument) (v : alloc.vec.Vec ir.program.Member)
    (i : Usize) (m : ir.program.Member) (hm : v.val[i.val]? = some m) (bound : Bool) :
    plan.scope.closed_loop0_loop0 args v i bound 0#usize ⦃ r =>
      r = true ↔ bound = true ∨ ∃ a ∈ args.val, a.label = m.label ⦄ := by
  unfold plan.scope.closed_loop0_loop0
  have hi : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hm).1
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => args.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ args.val.length ∧
      (q.1 = true ↔ bound = true ∨ ∃ a ∈ args.val.take q.2.val, a.label = m.label))
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    simp only at hj hb ⊢
    unfold plan.scope.closed_loop0_loop0.body
    simp only []
    by_cases hlt : j.val < args.val.length
    · have hlt' : j < Slice.len args := by simpa [Slice.len, UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      step as ⟨a, ha⟩
      step as ⟨m', hm'⟩
      have hm2 : m' = m := by
        rw [hm']; have := List.getElem?_eq_getElem hi; rw [hm] at this; exact (Option.some.inj this).symm
      subst hm2
      have hj1 : j.val + 1 ≤ Usize.max := by have := args.property; omega
      by_cases he : a.label = m'.label
      · simp only [he, ite_true, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        simp only [true_iff]
        right
        refine ⟨a, ?_, he⟩
        rw [hj1', List.take_add_one, List.getElem?_eq_getElem hlt]
        simp [← ha]
      · simp only [he, ite_false, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hb, hj1', List.take_add_one, List.getElem?_eq_getElem hlt]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨x, hx, hl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, Or.inl hx, hl⟩
        · rintro (h | ⟨x, hx | hx, hl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x, hx, hl⟩
          · subst hx; exact absurd (by rw [ha]; exact hl) he
    · have hlt' : ¬ j < Slice.len args := by simp [Slice.len, UScalar.lt_equiv, hlt]
      simp only [hlt', ite_false, spec_ok]
      rw [hb, List.take_of_length_le (by omega)]
  · refine ⟨by simp, ?_⟩
    simp

end Lemma.Link
