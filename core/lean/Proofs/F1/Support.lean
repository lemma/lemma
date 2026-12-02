module
public import Specification.Ir.Primitives

/-! Package F1: the measures that the result of a primitive holds are those of its operands. -/

@[expose] public section

namespace Lemma.Link.F1

open Lemma.Ir

/-- Some view has the measure in its dimension. -/
def ViewSupp (l : List (Sc × Dimension)) (k : Nat) : Prop := ∃ p ∈ l, p.2 k ≠ 0

/-- A value has the measure in its dimension, when it is an amount of a dimension. -/
def Out (S : Nat → Prop) (v : Value) : Prop :=
  ∀ q D, v = .amt q (.dimension D) → ∀ k, D k ≠ 0 → S k

theorem make_out {S : Nat → Prop} {k : Sc} {d : Dimension} (h : ∀ m, d m ≠ 0 → S m) :
    Out S (make k d) := by
  intro q D hD m hm
  cases k with
  | num q' =>
    by_cases hd : d = 0
    · simp [make, hd] at hD
    · simp only [make, hd, ↓reduceIte, Value.amt.injEq, Meas.dimension.injEq] at hD
      rw [← hD.2] at hm
      exact h m hm
  | _ => simp [make] at hD

theorem exact_out {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {q : ℚ} (h : ∀ m, d m ≠ 0 → S m)
    {v : Value} (hv : exact k d q = .ok v) : Out S v := by
  unfold exact at hv
  split_ifs at hv
  cases hv
  exact make_out h

theorem divided_out {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {q c : ℚ}
    (h : ∀ m, d m ≠ 0 → S m) {v : Value} (hv : divided k d q c = .ok v) : Out S v := by
  unfold divided at hv
  split_ifs at hv
  exact exact_out h hv

theorem stepped_out {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {r : ℚ → Int} {q s : ℚ}
    (h : ∀ m, d m ≠ 0 → S m) {v : Value} (hv : stepped k d r q s = .ok v) : Out S v := by
  unfold stepped at hv
  split_ifs at hv
  exact exact_out h hv

theorem stepped_err {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {r : ℚ → Int} {q s : ℚ}
    (h : ∀ m, d m ≠ 0 → S m) {w : Value} (hv : stepped k d r q s = .error (.stepNotPositive w)) :
    Out S w := by
  unfold stepped at hv
  split_ifs at hv
  · unfold exact at hv
    split_ifs at hv
    cases hv
  · cases hv
    exact make_out h


theorem approximate_out {S : Nat → Prop} {δ : Precision} {k : ℚ → Sc} {op : Op} {x y : ℚ}
    {v : Value} (hv : approximate δ k op x y = .ok v) : Out S v := by
  unfold approximate at hv
  split_ifs at hv <;> exact exact_out (by simp) hv

theorem powered_out {S : Nat → Prop} {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ}
    (hd : ∀ m, d m ≠ 0 → S m) {v : Value} (hr : powered δ a d n = some (.ok v)) : Out S v := by
  unfold powered at hr
  by_cases h0 : d = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hr
    exact approximate_out hr
  · simp only [h0, ↓reduceIte] at hr
    by_cases h1 : ∃ m : Int, (m : ℚ) = n
    · simp only [h1, ↓reduceDIte] at hr
      by_cases h2 : a = 0 ∧ h1.choose < 0
      · simp [h2] at hr
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hr
        refine exact_out ?_ hr
        intro m hm
        exact hd m (fun h => hm (by simp [h]))
    · simp [h1] at hr

/-- A result that holds no measure that the views do not hold: a value, or the step of a violation. -/
def ResOut (S : Nat → Prop) (r : Res) : Prop :=
  (∀ v, r = .ok v → Out S v) ∧ (∀ w, r = .error (.stepNotPositive w) → Out S w)

theorem res_exact {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {q : ℚ} (h : ∀ m, d m ≠ 0 → S m) :
    ResOut S (exact k d q) := by
  refine ⟨fun v hv => exact_out h hv, fun w hw => ?_⟩
  unfold exact at hw
  split_ifs at hw
  cases hw

theorem res_divided {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {q c : ℚ}
    (h : ∀ m, d m ≠ 0 → S m) : ResOut S (divided k d q c) := by
  refine ⟨fun v hv => divided_out h hv, fun w hw => ?_⟩
  unfold divided at hw
  split_ifs at hw
  · cases hw
  · exact (res_exact (k := k) (q := q) h).2 w hw

theorem res_stepped {S : Nat → Prop} {k : ℚ → Sc} {d : Dimension} {r : ℚ → Int} {q s : ℚ}
    (h : ∀ m, d m ≠ 0 → S m) : ResOut S (stepped k d r q s) :=
  ⟨fun _ hv => stepped_out h hv, fun _ hw => stepped_err h hw⟩

theorem res_approximate {S : Nat → Prop} {δ : Precision} {k : ℚ → Sc} {op : Op} {x y : ℚ} :
    ResOut S (approximate δ k op x y) := by
  refine ⟨fun _ hv => approximate_out hv, fun w hw => ?_⟩
  unfold approximate at hw
  split_ifs at hw <;> first
    | exact (res_exact (S := S) (k := k) (d := 0) (q := _) (by simp)).2 w hw
    | cases hw

theorem res_ok {S : Nat → Prop} {v : Value} (h : Out S v) : ResOut S (.ok v) :=
  ⟨fun _ hv' => by cases hv'; exact h, fun _ hw => by cases hw⟩

theorem res_holds {S : Nat → Prop} (b : Prop) [Decidable b] : ResOut S (holds b) :=
  res_ok (fun _ _ h => by cases h)

theorem res_make {S : Nat → Prop} {k : Sc} {d : Dimension} (h : ∀ m, d m ≠ 0 → S m) :
    ResOut S (.ok (make k d)) := res_ok (make_out h)

theorem powered_res {S : Nat → Prop} {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ}
    (hd : ∀ m, d m ≠ 0 → S m) {r : Res} (hr : powered δ a d n = some r) : ResOut S r := by
  unfold powered at hr
  by_cases h0 : d = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hr
    subst hr
    exact res_approximate
  · simp only [h0, ↓reduceIte] at hr
    by_cases h1 : ∃ m : Int, (m : ℚ) = n
    · simp only [h1, ↓reduceDIte] at hr
      by_cases h2 : a = 0 ∧ h1.choose < 0
      · simp only [h2, and_self, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        constructor <;> intro x hx <;> cases hx
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        refine res_exact ?_
        intro m hm
        exact hd m (fun h => hm (by simp [h]))
    · simp [h1] at hr

/-- A measure of a dimension that is the dimension of a view, or a sum, a difference or a multiple
of such. -/
macro "supp_tac" : tactic => `(tactic| (
  intro m hm
  by_contra hc
  simp only [ViewSupp, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    not_or, not_not] at hc
  simp_all [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply]))

theorem apply_out (δ : Precision) (op : Op) (vs : List Value) (l : List (Sc × Dimension))
    (hl : vs.mapM view = some l) (r : Res) (hr : Op.apply δ op vs = some r) :
    ResOut (ViewSupp l) r := by
  unfold Op.apply at hr
  rw [hl] at hr
  split at hr
  all_goals first
    | (simp at hr; done)
    | (have hl' := Option.some.inj ‹some l = _›
       subst hl')
  all_goals (try split_ifs at hr)
  all_goals first
    | (simp at hr; done)
    | (obtain rfl := (Option.some.inj hr).symm
       first
       | exact res_holds _
       | exact res_approximate
       | exact res_ok (fun _ _ h => by cases h)
       | (refine res_exact ?_; supp_tac)
       | (refine res_divided ?_; supp_tac)
       | (refine res_stepped ?_; supp_tac)
       | (refine res_make ?_; supp_tac))
    | exact powered_res (by supp_tac) hr

end Lemma.Link.F1
