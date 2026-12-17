module
public import Proofs.Math.FitsOne
public import Specification.Ir.Soundness

@[expose] public section

namespace Lemma.Ir

private def ScaleFits : Sc → Prop
  | .num q => Fits q
  | .radical x => x.within ∧ match x with
    | .single d q => ¬(q.coefficient = 0 ∨ d = 0)
    | .pair .. => True
  | _ => False

private theorem scale_simplify {r : Radical} (h : r.within) : ScaleFits r.simplify := by
  have single {d : ℚ} (x : Quadratic d) (hw : x.within) : ScaleFits x.simplify := by
    unfold Quadratic.simplify
    split
    · exact hw.2.2.1
    · exact ⟨hw,by assumption⟩
  cases r with
  | single => exact single _ h
  | pair =>
    simp only [Radical.simplify]
    split
    · exact single _ h.1
    · exact ⟨h,trivial⟩

private theorem scaleOp_fits {op : Op} {x y z : Sc} (h : scaleOp op x y = .ok z) :
    ScaleFits z := by
  by_cases hn : ∃ a b, x = .num a ∧ y = .num b
  · obtain ⟨a,b,rfl,rfl⟩ := hn
    by_cases zero : op = .div ∧ b = 0
    · simp [scaleOp,zero] at h
    by_cases hf : Fits (if op = .div then a / b else a * b)
    · simp [scaleOp,zero,hf] at h
      subst z; exact hf
    · simp [scaleOp,zero,hf] at h
  unfold scaleOp at h
  split at h
  · exact (hn ⟨_,_,rfl,rfl⟩).elim
  · split at h
    · contradiction
    split at h
    · cases h; exact scale_simplify (by assumption)
    · contradiction

theorem scale_bind {x : ScaleResult} {f : Sc → ScaleResult} {z : Sc}
    (h : (x >>= f) = .ok z) : ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x with
  | error => contradiction
  | ok y => exact ⟨y,rfl,h⟩

private theorem scalePow_fits {x y z : Sc} {n : Nat}
    (hx : ScaleFits x) (h : scalePow x y n = .ok z) : ScaleFits z := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rw [scalePow] at h
    split at h
    · cases h; exact hx
    obtain ⟨a,ha,h⟩ := scale_bind h
    have fit : ScaleFits a := by
      split at ha
      · cases ha; exact hx
      · exact scaleOp_fits ha
    split at h
    · cases h; exact fit
    obtain ⟨b,_,h⟩ := scale_bind h
    exact ih (n / 2) (by omega) fit h

private theorem scaleProduct_fits {x z : Sc} {fs : List (Sc × Int)}
    (hx : ScaleFits x) (h : scaleProduct x fs = .ok z) : ScaleFits z := by
  induction fs generalizing x with
  | nil => cases h; exact hx
  | cons f fs ih =>
    obtain ⟨a,ha,h⟩ := scale_bind h
    obtain ⟨b,_,hb⟩ := scale_bind ha
    exact ih (scalePow_fits hx hb) h

theorem symbolicAmount_single {c : Ctx} {Φ : Frame} {n : Option ℚ}
    {exps : List Int} {dim D : Dimension} {vs : List Value} {d : ℚ} {q : Quadratic d}
    (h : symbolicAmount c Φ n exps dim vs = some (.val (.radical (.single d q) D))) :
    q.within ∧ ¬(q.coefficient = 0 ∨ d = 0) := by
  unfold symbolicAmount at h
  split at h
  · obtain ⟨xs,_,eq⟩ := Option.map_eq_some_iff.mp h
    split at eq
    · rename_i z hz
      obtain ⟨a,ha,hz⟩ := scale_bind hz
      have fit : ScaleFits z := by
        cases n with
        | none => cases hz; exact scaleProduct_fits (x := .num 1) FUnit.fits_one ha
        | some => exact scaleOp_fits hz
      cases z <;> simp [scaleValue] at eq
      all_goals first | exact False.elim fit | obtain ⟨rfl,rfl⟩ := eq; exact fit
    · simp [Ctx.raise] at eq
  · contradiction

theorem symbolicAmount_cases {c : Ctx} {Φ : Frame} {n : Option ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : symbolicAmount c Φ n exps dim vs = some o) :
    (∃ S h', o = .violation S h') ∨ ∃ v, o = .val v ∧ v.OfElem (.measure (.dimension dim)) := by
  unfold symbolicAmount at h
  split at h
  · obtain ⟨xs,_,eq⟩ := Option.map_eq_some_iff.mp h
    split at eq
    · rename_i z hz
      obtain ⟨a,ha,hz⟩ := scale_bind hz
      have fit : ScaleFits z := by
        cases n with
        | none => cases hz; exact scaleProduct_fits (x := .num 1) FUnit.fits_one ha
        | some => exact scaleOp_fits hz
      subst o
      refine .inr ⟨_,rfl,?_⟩
      cases z with
      | num => exact ⟨rfl,fit⟩
      | radical => exact ⟨rfl,fit.1⟩
      | _ => exact False.elim fit
    · subst o; exact .inl ⟨_,_,rfl⟩
  · contradiction

/-- A unit result has no nested values or instance references. -/
theorem symbolicAmount_elim {c : Ctx} {Φ : Frame} {n : Option ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : symbolicAmount c Φ n exps dim vs = some o) {P : Outcome → Prop}
    (failed : ∀ S hn, P (.violation S hn))
    (amount : ∀ q m, P (.val (.amt q m)))
    (exactRoot : ∀ x d, P (.val (.radical x d))) : P o := by
  rcases symbolicAmount_cases h with ⟨S,hn,rfl⟩ | ⟨v,rfl,ht⟩
  · exact failed S hn
  · cases v with
    | amt => exact amount _ _
    | radical => exact exactRoot _ _
    | _ => exact False.elim ht

theorem suppliedOut_shape {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {v : Value}
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    (∃ q m, v = .amt q m) ∨ ∃ r d, v = .radical r d := by
  unfold suppliedOut at h
  split at h
  · split at h
    · rcases symbolicAmount_cases h with ⟨_,_,bad⟩ | ⟨w,eq,ht⟩
      · contradiction
      cases Outcome.val.inj eq
      cases v with
      | amt => exact .inl ⟨_,_,rfl⟩
      | radical => exact .inr ⟨_,_,rfl⟩
      | _ => exact False.elim ht
    · contradiction
  · split at h
    · split at h
      · cases h; exact .inl ⟨_,_,rfl⟩
      · simp [Ctx.raise] at h
    · contradiction

end Lemma.Ir
