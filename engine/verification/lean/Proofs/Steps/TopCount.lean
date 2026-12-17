module
public import Proofs.Math.RadicalKey
public import Proofs.Heap.ExactRead
public import Proofs.Primitives.NumericOrder
public import Proofs.Primitives.Dimensions

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical
/-- What `count_of` says of a valid number. -/
theorem count_of_spec (q : math.rationals.Rational) (hw : Rational.Wf q) :
    eval.lists.count_of q ⦃ r =>
      match r with
      | .Not => ¬ ∃ n : ℕ, (n : ℚ) = Rational.toQ q
      | .Some n => (n.val : ℚ) = Rational.toQ q
      | .More => ∃ N : ℕ, (N : ℚ) = Rational.toQ q ∧ Usize.max < N ⦄ := by
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 :=
    System.Platform.numBits_eq
  have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases hbits with h | h <;> simp [Usize.max, Usize.numBits, h]
  have hcast : (UScalar.hcast .I128 core.num.Usize.MAX).val = (Usize.max : ℤ) := by
    rw [UScalar.hcast_val_eq]
    simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq, IScalarTy.numBits, Int.bmod]
    split_ifs <;> omega
  unfold eval.lists.count_of
  obtain ⟨b, hb, hbi⟩ := rationals_is_integer_ok hw
  rw [hb]
  simp only [Std.bind_ok]
  by_cases hint : b = true
  · simp only [hint, ↓reduceIte]
    obtain ⟨b1, hb1, hneg⟩ := rationals_is_negative_ok hw
    rw [hb1]
    simp only [Std.bind_ok]
    by_cases hn : b1 = true
    · simp only [hn, ↓reduceIte, spec_ok]
      rintro ⟨n, hn'⟩
      have h1 := hneg.mp hn
      have h2 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have hnonneg : ¬ Rational.toQ q < 0 := fun h => hn (hneg.mpr h)
      obtain ⟨m, hm⟩ := hbi.mp hint
      have hqm : Rational.toQ q = (m : ℚ) := hm
      have hm0 : 0 ≤ m := by
        have : ¬ (m : ℚ) < 0 := by rw [← hqm]; exact hnonneg
        exact_mod_cast not_lt.mp this
      have hmN : ((m.toNat : ℕ) : ℚ) = Rational.toQ q := by
        rw [hqm, ← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      step with rationals_small_integer_spec hw hm as ⟨o, ho⟩
      rcases ho with ⟨x, rfl, hx⟩ | ⟨rfl, hr⟩
      · simp only [lift, Std.bind_ok]
        split_ifs with h1
        · simp only [spec_ok]
          have hlt : x.val ≤ (Usize.max : ℤ) := by rw [← hcast]; exact h1
          have hx0 : 0 ≤ x.val := by rw [hx]; exact hm0
          rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt hx0, hx]
          · exact hmN
          rcases hbits with h | h <;> simp [Usize.max, Usize.numBits, h] at hlt ⊢ <;> omega
        · simp only [spec_ok]
          refine ⟨m.toNat, hmN, ?_⟩
          have : ¬ x.val ≤ (UScalar.hcast .I128 core.num.Usize.MAX).val := h1
          omega
      · simp only [spec_ok]
        refine ⟨m.toNat, hmN, ?_⟩
        omega
  · simp only [hint, Bool.false_eq_true, ↓reduceIte, spec_ok]
    rintro ⟨n, hn'⟩
    apply hint
    apply hbi.mpr
    exact ⟨n, by exact_mod_cast hn'.symm⟩

def CountRep (q : ℝ) : eval.lists.Count → Prop
  | .Not => ¬ ∃ n : ℕ, (n : ℝ) = q
  | .Some n => (n.val : ℝ) = q
  | .More => ∃ N : ℕ, (N : ℝ) = q ∧ Usize.max < N

theorem count_real (q : math.rationals.Rational) (hw : Rational.Wf q) :
    ∃ k, eval.lists.count_of q = ok k ∧ CountRep (Rational.toQ q) k := by
  obtain ⟨k,hk,h⟩ := spec_imp_exists (count_of_spec q hw)
  refine ⟨k,hk,?_⟩
  cases k with
  | Not =>
    rintro ⟨n,hn⟩
    exact h ⟨n, by exact_mod_cast hn⟩
  | Some n =>
    change (n.val : ℝ) = _
    change (n.val : ℚ) = _ at h
    exact_mod_cast h
  | More =>
    obtain ⟨N,hN,hm⟩ := h
    exact ⟨N, by exact_mod_cast hN,hm⟩

theorem topOut_take {x y : Value} {ts : List Ir.Thunk} {q : ℝ} {n : ℕ}
    {c : Ctx} {Φ : Frame} (hm : y.countMagnitude = some q) (ha : x.asList? = some ts)
    (hn : (n : ℝ) = q) : topOut c Φ [x,y] = some (.val (.list (ts.take n))) := by
  have h : ∃ n : ℕ, (n : ℝ) = q := ⟨n,hn⟩
  have same : h.choose = n := by exact_mod_cast h.choose_spec.trans hn.symm
  simp only [topOut,hm,ha,Option.bind_some,Option.map_some,dite_eq_left h,same]

theorem topOut_not {x y : Value} {ts : List Ir.Thunk} {q : ℝ} {c : Ctx} {Φ : Frame}
    (hm : y.countMagnitude = some q) (ha : x.asList? = some ts)
    (hn : ¬ ∃ n : ℕ, (n : ℝ) = q) :
    topOut c Φ [x,y] = some (c.raise Φ (.countWhole y)) := by
  simp [topOut,hm,ha,hn]

open ExactHeap RadicalOrder

theorem symbolic_count {x : math.biquadratic.Biquadratic} {d e : ℚ} {a : Ir.Biquadratic d e}
    (h : Biquadratic.Rep x a) :
    ∃ r k, math.radical_order.as_rational x = ok r ∧ CountRep a.value k ∧
      match r with
      | some q => eval.lists.count_of q = ok k
      | none => k = .Not := by
  obtain ⟨hx,ex⟩ := pair_work h
  obtain ⟨r,hr,v⟩ := as_rational_spec hx
  rw [ex] at v
  cases r with
  | none =>
    refine ⟨none,.Not,hr,?_,rfl⟩
    rintro ⟨n,hn⟩
    exact v ⟨n, by simpa using hn⟩
  | some q =>
    obtain ⟨hw,eq⟩ := v
    obtain ⟨k,hk,hc⟩ := count_real q hw
    exact ⟨some q,k,hr,by rw [← eq]; exact hc,hk⟩

theorem top_count_spec {heap : eval.heap.Heap} {nodes : List ir.program.Node}
    {v : Value} {i : Usize} (hv : ValueRep nodes heap i.val v) :
    (v.countMagnitude = none ∧ eval.lists.top_count heap i = ok none) ∨
    ∃ q cnt, v.countMagnitude = some q ∧ eval.lists.top_count heap i = ok (some cnt) ∧
      CountRep q cnt := by
  unfold eval.lists.top_count
  cases hv with
  | @num _ n r q h hr hv hq =>
    obtain ⟨r',hr',rfl⟩ := spec_imp_exists (rational_spec heap hr)
    obtain ⟨k,hk,hc⟩ := count_real _ hv.wf
    exact .inr ⟨_, k, rfl, by simp only [given_index_cell heap i _ h,hr',hk,bind_ok], by rw [← hq]; exact hc⟩
  | @radical _ id s d a D h hm hd c k r =>
    have slots : Stored nodes heap id a := ⟨c,k,r,hd⟩
    obtain ⟨v,hv,rep⟩ := read_stored slots
    obtain ⟨x,hx,vr⟩ := single_rep rep
    obtain ⟨q,n,hq,hn,hc⟩ := symbolic_count vr
    refine .inr ⟨_, n, rfl, ?_, by simpa [Radical.value,Ir.Biquadratic.value] using hn⟩
    simp only [given_index_cell heap i _ h,hv,hx,hq,bind_ok]
    cases q with
    | none => change n = .Not at hc; subst n; rfl
    | some q => change eval.lists.count_of q = ok n at hc; simp only [hc,bind_ok]
  | @pair _ id s d e a D h hm hd he c k r z t u =>
    have slots : Stored nodes heap id.base a.constant := ⟨c,k,r,hd⟩
    obtain ⟨v,hv,rep⟩ := read_pair_stored (id := id) (a := a) slots z t u he
    obtain ⟨q,n,hq,hn,hc⟩ := symbolic_count rep
    refine .inr ⟨_, n, rfl, ?_, hn⟩
    simp only [given_index_cell heap i _ h,hv,hq,bind_ok]
    cases q with
    | none => change n = .Not at hc; subst n; rfl
    | some q => change eval.lists.count_of q = ok n at hc; simp only [hc,bind_ok]
  | bool h | text h _ _ | amt h _ _ _ _ | range h _ _ | list h _ _ | inst h _
  | keyed h _ _ _ =>
    exact .inl ⟨rfl, by simp only [given_index_cell heap i _ h,bind_ok]⟩

end Lemma.Link.Lists
