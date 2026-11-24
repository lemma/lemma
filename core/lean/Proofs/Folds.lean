import Proofs.Primitives

/-! `sum` and `product` (`core/src/lists.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Specification

/-- One step of a fold (7.10). -/
noncomputable def foldStep (op : Operator) (total : Out) (v : Val) : Out :=
  match total with
  | .value a => (Specification.apply op [a, v]).getD (.veto (.missing ∅))
  | .veto r => .veto r

theorem foldOut_eq (op : Operator) (first : Val) (vs : List Val) :
    foldOut op first vs = vs.foldl (foldStep op) (.value first) := rfl

/-- A fold over the values so far. -/
structure Folds (k : Specification.Kind) (o' : Out) (o : Outcome) : Prop where
  wf : ∀ U, WfOutcome U o
  typed : OfKind o k
  out : out o = o'

theorem fold_value_spec {op : Operator} {k : Specification.Kind} (hr : Row op [k, k] k)
    {total : Outcome} {o' : Out} (ht : Folds k o' total) {v : Value} (hv : ValueOfKind v k) :
    lists.fold_value op total v ⦃ o => Folds k (foldStep op o' (val v)) o ⦄ := by
  unfold lists.fold_value
  cases total with
  | Veto r =>
    rw [spec_ok]
    exact ⟨ht.wf, ht.typed, by rw [← ht.out]; rfl⟩
  | Value a =>
    simp only [value_clone, Std.bind_ok, lift]
    have hs : (Array.to_slice (Array.make 2#usize [a, v])).val = [a, v] := rfl
    have hvs : List.Forall₂ ValueOfKind (Array.to_slice (Array.make 2#usize [a, v])).val
        [k, k] := by
      rw [hs]
      exact .cons (ht.typed a rfl) (.cons hv .nil)
    have ha := fun U => apply_spec U op _ hvs hr
    obtain ⟨o, hx, -⟩ := spec_imp_exists (ha ∅)
    rw [hx] at ha ⊢
    simp only [spec_ok] at ha ⊢
    refine ⟨fun U => (ha U).1, (ha ∅).2.1, ?_⟩
    have h := (ha ∅).2.2
    rw [hs] at h
    rw [← ht.out]
    change _ = (Specification.apply op ([a, v].map val)).getD _
    rw [h]
    rfl

theorem fold_spec {op : Operator} {k : Specification.Kind} (hr : Row op [k, k] k) {first : Item}
    (hf : KindIs first k) (values : Slice Value) (hv : ∀ v ∈ values.val, ValueOfKind v k) :
    lists.fold op first values
      ⦃ o => Folds k (foldOut op (item first) (values.val.map val)) o ⦄ := by
  unfold lists.fold lists.fold_loop
  have hloop := build_loop_spec (Slice.len values) (fun o i => lists.fold_next op o values i)
    (fun i o => Folds k (foldOut op (item first) ((values.val.take i).map val)) o)
    (.Value (.Item first))
    ⟨fun U ks h => by simp at h, fun v h => ⟨first, (Outcome.Value.inj h).symm, hf⟩, rfl⟩
    (fun o i hi ho => by
      unfold lists.fold_next
      step as ⟨v, hx⟩
      have hi' : i.val < values.val.length := by scalar_tac
      have hg : values.val[i.val]? = some v := by rw [List.getElem?_eq_getElem hi', hx]
      refine spec_mono (fold_value_spec hr ho (hv v (List.mem_of_getElem? hg))) fun r h => ?_
      rw [take_next hg, List.map_append, foldOut_eq, List.foldl_append]
      exact h)
    (lists.fold_loop.body op values) (fun _ _ => rfl)
  refine spec_mono hloop fun o ho => ?_
  simpa using ho

theorem numeric_amountKind (kind : Amount) : Numeric (amountKind kind) := by
  cases kind
  · exact .inl rfl
  · exact .inr rfl

theorem amount_spec (kind : Amount) {q : rationals.Rational} (hq : Operand q) :
    primitives.amount kind q ⦃ i => KindIs i (amountKind kind) ∧
      item i = Specification.amount kind (Rational.value q) ⦄ := by
  have hx := (exact_iff q).mpr hq
  unfold primitives.amount
  cases kind
  · rw [spec_ok]
    exact ⟨.number hx, by simp [item, rational_eq]⟩
  · rw [spec_ok]
    exact ⟨.ratio hx, by simp [item, rational_eq]⟩

/-- 7.10: `sum`. -/
theorem sum_outcome_spec (U : Universe) (kind : Amount) (values : Slice Value)
    (hv : ∀ v ∈ values.val, ValueOfKind v (amountKind kind)) :
    lists.sum kind values ⦃ o => WfOutcome U o ∧ OfKind o (amountKind kind) ∧
      out o = foldOut .Add (Specification.amount kind 0) (values.val.map val) ⦄ := by
  unfold lists.sum
  step with zero_rational_spec as ⟨q, hq, hq0⟩
  step with amount_spec kind hq as ⟨i, hi, hiv⟩
  refine spec_mono (fold_spec (.additive (by simp) (numeric_amountKind kind)) hi values hv)
    fun o ho => ⟨ho.wf U, ho.typed, ?_⟩
  rw [ho.out, hiv, hq0]

/-- 7.10: `product`. -/
theorem product_outcome_spec (U : Universe) (kind : Amount) (values : Slice Value)
    (hv : ∀ v ∈ values.val, ValueOfKind v (amountKind kind)) :
    lists.product kind values ⦃ o => WfOutcome U o ∧ OfKind o (amountKind kind) ∧
      out o = if values.val.map val = [] then .veto (.computation .ListEmpty)
        else foldOut .Multiply (Specification.amount kind 1) (values.val.map val) ⦄ := by
  unfold lists.product
  step as ⟨b, hb⟩
  split_ifs with h h' h'
  · unfold primitives.veto
    rw [spec_ok]
    exact ⟨fun ks h => by simp at h, fun v h => by simp at h, rfl⟩
  · exfalso
    rw [h] at hb
    simp at hb
    simp [hb] at h'
  · exfalso
    simp at h'
    simp [h'] at hb
    exact h hb
  · step with one_rational_spec as ⟨q, hq, hq1⟩
    step with amount_spec kind hq as ⟨i, hi, hiv⟩
    have hr : Row .Multiply [amountKind kind, amountKind kind] (amountKind kind) := by
      cases kind
      · exact .product (.inl rfl)
      · exact .productRatio
    refine spec_mono (fold_spec hr hi values hv) fun o ho => ⟨ho.wf U, ho.typed, ?_⟩
    rw [ho.out, hiv, hq1]

end Lemma.Proofs
