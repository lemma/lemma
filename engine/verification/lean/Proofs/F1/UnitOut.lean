module
public import Proofs.F1.Units
public import Proofs.Steps.ListsCells

/-! `try_unit_product`, `try_sizes_of` and `unit_out` of `engine/src/core/eval/units.rs`
(`Ir.unitProduct`, `Ir.unitOut`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem mapM_numOf_iff : ∀ {xs : List Value} {qs : List ℚ},
    xs.mapM numOf = some qs ↔ List.Forall₂ (fun x q => numOf x = some q) xs qs
  | [], qs => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil
    · intro h; exact (List.forall₂_nil_left_iff.mp h).symm
  | x :: xs, qs => by
    cases hx : numOf x with
    | none =>
      simp only [List.mapM_cons, hx]
      constructor
      · intro h; simp at h
      · intro h
        obtain ⟨a, b, hab, _, _⟩ := List.forall₂_cons_left_iff.mp h
        simp [hx] at hab
    | some q =>
      simp only [List.mapM_cons, hx]
      cases hr : xs.mapM numOf with
      | none =>
        constructor
        · intro h; simp at h
        · intro h
          obtain ⟨a, b, hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
          have := (mapM_numOf_iff (xs := xs) (qs := b)).mpr hrest
          simp [hr] at this
      | some qs' =>
        have ih := (mapM_numOf_iff (xs := xs) (qs := qs')).mp hr
        constructor
        · intro h
          have : q :: qs' = qs := by simpa using h
          subst this
          exact .cons hx ih
        · intro h
          obtain ⟨a, b, hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
          have e1 : a = q := by rw [hx] at hab; exact (Option.some.inj hab).symm
          subst e1
          have e2 : b = qs' := by
            have := (mapM_numOf_iff (xs := xs) (qs := b)).mpr hrest
            rw [hr] at this
            exact (Option.some.inj this).symm
          subst e2
          simp

/-- The sizes of units that values are: as many as the units, each greater than zero. -/
noncomputable def qsOf (xs : List Value) (count : Nat) : Option (List ℚ) :=
  (xs.mapM numOf).bind fun qs => if qs.length = count ∧ ∀ q ∈ qs, 0 < q then some qs else none

theorem forall₂_and_iff {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β},
    List.Forall₂ (fun a b => R a b ∧ S a b) l m ↔ List.Forall₂ R l m ∧ List.Forall₂ S l m
  | [], m => by
    constructor
    · intro h; have := List.forall₂_nil_left_iff.mp h; subst this; exact ⟨.nil, .nil⟩
    · rintro ⟨h1, _⟩; have := List.forall₂_nil_left_iff.mp h1; subst this; exact .nil
  | a :: l, m => by
    constructor
    · intro h
      obtain ⟨b, m', hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
      have ih := forall₂_and_iff.mp hrest
      exact ⟨.cons hab.1 ih.1, .cons hab.2 ih.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨b, m', hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h1
      obtain ⟨b2, m2, hab2, hrest2, he⟩ := List.forall₂_cons_left_iff.mp h2
      have e1 : b2 = b := (List.cons.inj he).1.symm
      have e2 : m2 = m' := (List.cons.inj he).2.symm
      subst e1 e2
      exact .cons ⟨hab, hab2⟩ (forall₂_and_iff.mpr ⟨hrest, hrest2⟩)

theorem forall₂_pos {R : Value → ℚ → Prop} {xs : List Value} {qs : List ℚ}
    (h : List.Forall₂ R xs qs) (hp : ∀ q ∈ qs, 0 < q) :
    List.Forall₂ (fun (_ : Value) (q : ℚ) => 0 < q) xs qs := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (hp _ (by simp)) (ih (fun q hq => hp q (by simp [hq])))

theorem pos_of_forall₂ {xs : List Value} {qs : List ℚ}
    (h : List.Forall₂ (fun (_ : Value) (q : ℚ) => 0 < q) xs qs) : ∀ q ∈ qs, 0 < q := by
  induction h with
  | nil => simp
  | cons hq _ ih =>
    intro q hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hq
    · exact ih q hq'

theorem qsOf_eq_some {xs : List Value} {count : Nat} {qs : List ℚ} :
    qsOf xs count = some qs ↔
      List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) xs qs ∧ qs.length = count := by
  unfold qsOf
  constructor
  · intro h
    cases hm : xs.mapM numOf with
    | none => simp [hm] at h
    | some qs' =>
      simp only [hm, Option.bind_some] at h
      by_cases hc : qs'.length = count ∧ ∀ q ∈ qs', 0 < q
      · have h' : qs' = qs := by simp [hc] at h; exact h.2
        subst h'
        exact ⟨forall₂_and_iff.mpr ⟨mapM_numOf_iff.mp hm, forall₂_pos (mapM_numOf_iff.mp hm) hc.2⟩, hc.1⟩
      · simp [hc] at h
  · rintro ⟨h1, h2⟩
    have h1' := forall₂_and_iff.mp h1
    rw [mapM_numOf_iff.mpr h1'.1]
    have hp := pos_of_forall₂ h1'.2
    have hc : qs.length = count ∧ ∀ q ∈ qs, 0 < q := ⟨h2, hp⟩
    show (if qs.length = count ∧ ∀ q ∈ qs, 0 < q then some qs else none) = some qs
    split_ifs
    rfl

open Lemma.Ir.Execution

/-- Each prefix represents the partial product, or the first arithmetic
failure in the original sequence of factors. -/
def ProductRep (target : Except (Op × Cause) ℚ) : eval.units.Product → Prop
  | .Done r => Rational.Valid r ∧ target = .ok (Rational.toQ r)
  | .Fails op => target = .error (opIr op, .beyondExact)

private theorem unit_unroll {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M)
    (acc : math.rationals.Rational) (sizes : Slice math.rationals.Rational) (exps : Slice I64)
    (i : Usize) :
    eval.units.try_unit_product_loop slot s acc sizes exps i = (do
      let action ← eval.units.try_unit_product_loop.body slot sizes exps s acc i
      match action with
      | .cont t => eval.units.try_unit_product_loop slot t.1 t.2.1 sizes exps t.2.2
      | .done z => ok z) := by
  unfold eval.units.try_unit_product_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

private theorem unit_product_loop_checked (sizes : Slice math.rationals.Rational) (exps : Slice I64)
    (qs : List ℚ) (ks : List Int)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length)
    (a : math.rationals.Rational) (ha : Rational.Valid a) (j : Usize) :
    ∃ r events, ProductRep (unitProduct (Rational.toQ a) ((qs.zip ks).drop j.val)) r ∧
      UnitProductWrites (ks.drop j.val) events ∧
      LimbResult (fun slot s => eval.units.try_unit_product_loop slot s a sizes exps j) r events := by
  have hsl := hs.length_eq
  have hel : exps.val.length = ks.length := by simpa using congrArg List.length he
  have hl1 := Slice.len_val sizes
  by_cases hlt : j.val < qs.length
  case neg =>
    have hjl : j ≥ Slice.len sizes := by scalar_tac
    rw [List.drop_of_length_le (l := qs.zip ks) (by simp; omega),
      List.drop_of_length_le (l := ks) (by omega)]
    refine ⟨.Done a,[],⟨ha,rfl⟩,.empty,?_⟩
    intro M trace slot state prior fresh live
    dsimp only
    rw [unit_unroll]
    simp only [eval.units.try_unit_product_loop.body,hjl,ite_true,bind_ok,List.append_nil]
    exact CopyTrace.done _ live
  have hjl : ¬ j ≥ Slice.len sizes := by scalar_tac
  have hjs : j.val < sizes.val.length := by omega
  have hjk : j.val < ks.length := by omega
  obtain ⟨rj, hrj⟩ : ∃ x, sizes.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjs⟩
  obtain ⟨qj, hqj⟩ : ∃ x, qs[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨kj, hkj⟩ : ∃ x, exps.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hrep := forall₂_getElem?' hs hrj hqj
  have hk : ks[j.val]? = some kj.val := by
    rw [← he]; simp [hkj]
  have ixs : Slice.index_usize sizes j = ok rj := by simp [Slice.index_usize, hrj]
  have ixe : Slice.index_usize exps j = ok kj := by simp [Slice.index_usize, hkj]
  obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_from_i64_ok kj
  have hz : Rational.toQ rj ≠ 0 ∨ 0 ≤ kj.val := Or.inl (by rw [hrep.2.1]; exact hrep.2.2)
  obtain ⟨x,powers,exactPower,wp,first⟩ := power_checked hrep.1 hr1v hr1q hz
  have hxi : Exact.Is (Rational.toQ rj ^ kj.val) x := exactly_is exactPower
  have atFactor : (qs.zip ks)[j.val]? = some (qj, kj.val) := by
    simp [List.getElem?_zip_eq_some, hqj, hk]
  obtain ⟨lt,atPair⟩ := List.getElem?_eq_some_iff.mp atFactor
  rw [List.drop_eq_getElem_cons lt,atPair, List.drop_eq_getElem_cons hjk,
    (List.getElem?_eq_some_iff.mp hk).choose_spec, ← hrep.2.1, unitProduct]
  cases x with
  | TooLarge =>
    have fail : ¬ Fits (Rational.toQ rj ^ kj.val) := hxi
    refine ⟨.Fails .Pow,powers,by simp [ProductRep,fail,opIr],.power wp,?_⟩
    apply LimbResult.map first
    · intro M slot u v call
      rw [unit_unroll]
      simp [eval.units.try_unit_product_loop.body,hjl,ixe,ixs,hr1,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason stop
      rw [unit_unroll]
      simp [eval.units.try_unit_product_loop.body,hjl,ixe,ixs,hr1,stop,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Value p =>
    obtain ⟨hpv, hpq, hpf⟩ := hxi
    obtain ⟨y,products,exactMul,wm,second⟩ := product_checked ha hpv false (by simp)
    have mul : Exact.Is (Rational.toQ a * Rational.toQ p) y := exactly_is exactMul
    rw [ite_eq_left hpf,← hpq]
    cases y with
    | TooLarge =>
      have fail : ¬ Fits (Rational.toQ a * Rational.toQ p) := mul
      refine ⟨.Fails .Mul,powers ++ products,by rw [ite_eq_right fail]; rfl,.product wp wm,?_⟩
      intro M trace slot state prior fresh live
      dsimp only
      rw [unit_unroll,← List.append_assoc]
      simp only [eval.units.try_unit_product_loop.body,hjl,ite_false,ixe,ixs,hr1,bind_ok]
      apply (first fresh live).thenCall
      · intro t call here
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        apply (second fresh here).map
        · intro u success
          simp [success,uncurry]
        · intro u reason denied
          simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · intro t reason stop
        simp [stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Value next =>
      obtain ⟨valid,eq,fits⟩ := mul
      obtain ⟨j1,inc,idx⟩ := spec_imp_exists (show (j + 1#usize) ⦃ v => v.val = j.val + 1 ⦄ by step*)
      obtain ⟨r,rest,result,writes,last⟩ :=
        unit_product_loop_checked sizes exps qs ks hs he hlen next valid j1
      rw [idx,eq] at result
      rw [idx] at writes
      refine ⟨r,powers ++ (products ++ rest),by rw [ite_eq_left fits]; exact result,
        .next wp wm writes,?_⟩
      intro M trace slot state prior fresh live
      dsimp only
      rw [unit_unroll,← List.append_assoc]
      simp only [eval.units.try_unit_product_loop.body,hjl,ite_false,ixe,ixs,hr1,bind_ok]
      apply (first fresh live).thenCall
      · intro t call here
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,← List.append_assoc]
        apply (second fresh here).thenCall
        · intro u success granted
          simp only [success,uncurry,bind_ok,inc]
          exact last fresh granted
        · intro u reason denied
          simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · intro t reason stop
        simp [stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
termination_by qs.length - j.val
decreasing_by omega

theorem unit_product_checked (sizes : Slice math.rationals.Rational) (exps : Slice I64)
    (qs : List ℚ) (ks : List Int)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length)
    (acc : math.rationals.Rational) (hacc : Rational.Valid acc) :
    ∃ r events, ProductRep (unitProduct (Rational.toQ acc) (qs.zip ks)) r ∧
      UnitProductWrites ks events ∧
      LimbResult (fun slot s => eval.units.try_unit_product slot s acc sizes exps) r events :=
  unit_product_loop_checked sizes exps qs ks hs he hlen acc hacc 0#usize

theorem qsOf_none_of_bad {xs : List Value} {count : Nat} {j : Nat} {x : Value}
    (hx : xs[j]? = some x) (hbad : numOf x = none ∨ ∃ q, numOf x = some q ∧ ¬ 0 < q) :
    qsOf xs count = none := by
  cases h : qsOf xs count with
  | none => rfl
  | some qs =>
    exfalso
    obtain ⟨h1, _⟩ := qsOf_eq_some.mp h
    have hl := h1.length_eq
    obtain ⟨q, hq⟩ : ∃ q, qs[j]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hx).1; omega)⟩
    obtain ⟨hn, hp⟩ := forall₂_getElem?' h1 hx hq
    rcases hbad with hb | ⟨q', hq', hnp⟩
    · rw [hb] at hn; simp at hn
    · rw [hq'] at hn
      have : q' = q := Option.some.inj hn
      exact hnp (this ▸ hp)

/-- A successful pass preserves the exact magnitudes in operand order.
The first nonnumeric or nonpositive operand invalidates the whole pass. -/
def SizesRep (xs : List Value) (count : Nat)
    (r : Option (alloc.vec.Vec math.rationals.Rational)) : Prop :=
  match qsOf xs count, r with
  | none, none => True
  | some qs, some sizes => List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) sizes.val qs
  | _, _ => False

private theorem sizes_unroll {M : Type} (slot : plan.premises.TableBuffer M U32)
    (heap : eval.heap.Heap) (vs : Slice Usize) (s : M)
    (w : alloc.vec.Vec math.rationals.Rational) (j : Usize) :
    eval.units.try_sizes_of_loop slot heap vs s w j = (do
      let action ← eval.units.try_sizes_of_loop.body slot heap vs s w j
      match action with
      | .cont t => eval.units.try_sizes_of_loop slot heap vs t.1 t.2.1 t.2.2
      | .done z => ok z) := by
  unfold eval.units.try_sizes_of_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

private theorem sizes_loop_checked {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep nodes heap vs xs)
    (w : alloc.vec.Vec math.rationals.Rational) (j : Usize)
    (hj : j.val ≤ xs.length) (qs : List ℚ)
    (hq1 : List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) (xs.take j.val) qs)
    (hq2 : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) w.val qs) :
    ∃ r events, SizesRep xs xs.length r ∧
      ArithmeticCall (fun slot s => eval.units.try_sizes_of_loop slot heap vs s w j) r events := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  have hl1 := Slice.len_val vs
  have hql : qs.length = j.val := by
    have := hq1.length_eq
    simp only [List.length_take] at this
    omega
  by_cases hlt : j.val < xs.length
  case neg =>
    have finish : j ≥ Slice.len vs := by scalar_tac
    have done : j.val = xs.length := by omega
    rw [done,List.take_length] at hq1
    have good := qsOf_eq_some.mpr ⟨hq1,hql.trans done⟩
    refine ⟨some w,[],?_,.pure ?_⟩
    · simpa only [SizesRep,good] using hq2
    intro M slot s
    rw [sizes_unroll]
    simp [eval.units.try_sizes_of_loop.body,finish]
  have more : ¬ j ≥ Slice.len vs := by scalar_tac
  obtain ⟨a, ha⟩ : ∃ a, vs.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x, hx⟩ : ∃ x, xs[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  have rep : ValueRep nodes heap a.val x := forall₂_getElem?' hvs (by simp [ha]) hx
  have index : Slice.index_usize vs j = ok a := by simp [Slice.index_usize, ha]
  obtain ⟨o,events,read,value⟩ := magnitude_call rep
  have denied : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M) reason,
      eval.cells.try_num_of slot heap a s = ok (.Err reason,t) →
      eval.units.try_sizes_of_loop slot heap vs s w j = ok (.Err reason,t) := by
    intro M slot s t reason stop
    rw [sizes_unroll]
    simp [eval.units.try_sizes_of_loop.body,more,index,stop,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  cases hn : numOf x with
  | none =>
    rw [hn] at value
    subst o
    refine ⟨none,events,?_,read.map ?_ denied⟩
    · simp [SizesRep,qsOf_none_of_bad (count := xs.length) hx (Or.inl hn)]
    intro M slot s t call
    rw [sizes_unroll]
    simp [eval.units.try_sizes_of_loop.body,more,index,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | some q =>
    rw [hn] at value
    obtain ⟨r,rfl,hrv,hrq⟩ := value
    obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hrv.wf
    obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hrv.wf
    rw [hrq] at hzb hngb
    by_cases positive : 0 < q
    case neg =>
      refine ⟨none,events,?_,read.map ?_ denied⟩
      · simp [SizesRep,qsOf_none_of_bad (count := xs.length) hx (Or.inr ⟨q,hn,positive⟩)]
      intro M slot s t call
      rw [sizes_unroll]
      rcases lt_or_eq_of_le (le_of_not_gt positive) with lt | eq
      · have zero : z = false := Bool.eq_false_iff.mpr (fun h => lt.ne (hzb.mp h))
        simp [eval.units.try_sizes_of_loop.body,more,index,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,hz,zero,hng,hngb.mpr lt]
      · simp [eval.units.try_sizes_of_loop.body,more,index,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,hz,hzb.mpr eq]
    have zero : z = false := Bool.eq_false_iff.mpr (fun h => positive.ne' (hzb.mp h))
    have neg : ng = false := Bool.eq_false_iff.mpr (fun h => positive.not_gt (hngb.mp h))
    have room : w.val.length < vs.val.length := by have := hq2.length_eq; omega
    obtain ⟨w1,push,hw⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w r (room.trans_le vs.property))
    obtain ⟨j1,inc,idx⟩ := spec_imp_exists (show (j + 1#usize) ⦃ v => v.val = j.val + 1 ⦄ by step*)
    have htake : xs.take j1.val = xs.take j.val ++ [x] := by
      rw [idx,List.take_add_one,hx]; simp
    obtain ⟨out,tail,meaning,rest⟩ :=
      sizes_loop_checked hvs w1 j1 (by omega) (qs ++ [q])
        (by rw [htake]; exact Lemma.Ir.AbsStep.f2_append_one hq1 ⟨hn,positive⟩)
        (by rw [hw]; exact Lemma.Ir.AbsStep.f2_append_one hq2 ⟨hrv,hrq,positive⟩)
    refine ⟨out,events ++ tail,meaning,read.next rest ?_ denied⟩
    intro M slot s t call
    rw [sizes_unroll]
    simp [eval.units.try_sizes_of_loop.body,more,index,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,hz,zero,hng,neg,push,inc]
termination_by xs.length - j.val
decreasing_by omega

theorem sizes_of_checked {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize) (stride : Nat) :
    ∃ r events, SizesRep xs count.val r ∧ UnitSizeWrites stride vs.val.length count.val events ∧
      ∀ {M : Type} {trace : CopyTrace M} {slot : plan.premises.TableBuffer M U32}
        {buf : plan.premises.TableBuffer M math.rationals.Rational} {state : M} {prior : List Event},
        trace.Fresh buf stride → trace.Fresh slot 4 → trace.live state prior →
        trace.Returns (prior ++ events) (eval.units.try_sizes_of buf slot heap vs count state) r := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  have hl1 := Slice.len_val vs
  by_cases same : Slice.len vs = count
  have hsl : vs.length = vs.val.length := rfl
  case neg =>
    have diff : vs.val.length ≠ count.val := by
      intro eq
      apply same
      apply UScalar.eq_of_val_eq
      exact hl1.trans eq
    have bad : qsOf xs count.val = none := by
      cases hq : qsOf xs count.val with
      | none => rfl
      | some qs =>
        obtain ⟨rep,length⟩ := qsOf_eq_some.mp hq
        have := rep.length_eq
        omega
    refine ⟨none,[],by simp [SizesRep,bad],.mismatch diff,?_⟩
    intro M trace slot buf state prior storage fresh live
    simp [eval.units.try_sizes_of,same]
    exact CopyTrace.done _ live
  have eq := congrArg UScalar.val same
  obtain ⟨out,events,meaning,read⟩ :=
    sizes_loop_checked hvs (alloc.vec.Vec.new math.rationals.Rational) 0#usize
      (by simp) [] (by simp) (by simp [alloc.vec.Vec.new])
  have length : xs.length = count.val := by omega
  rw [length] at meaning
  refine ⟨out,_,meaning,.read (by omega) read.writes,?_⟩
  intro M trace slot buf state prior storage fresh live
  rw [← List.append_assoc]
  apply (storage live count).thenCall
  · intro t call here
    simp [eval.units.try_sizes_of,same,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    simpa only [List.append_assoc] using read.call fresh here
  · intro t reason stop
    simp [eval.units.try_sizes_of,same,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem sizes_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize) :
    ∃ r, eval.units.try_sizes_of
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer math.rationals.Rational)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) heap vs count () =
        ok (.Ok r,()) ∧ SizesRep xs count.val r := by
  obtain ⟨r,events,meaning,_,run⟩ := sizes_of_checked hvs count 64
  have call := CopyTrace.direct_ok (run (prior := []) (state := ())
    (CopyTrace.direct_fresh math.rationals.Rational 64) (CopyTrace.direct_fresh U32 4) trivial)
  exact ⟨r,call,meaning⟩

theorem unitOut_eq (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (es : List Int) (d : Dimension)
    (xs : List Value) :
    unitOut c Φ names es d xs = (qsOf xs names.length).bind fun qs =>
      match unitProduct 1 (qs.zip es) with
      | .ok p => some (.val (.amt p (.dimension d)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 xs)) := by
  unfold unitOut qsOf
  cases hm : xs.mapM numOf with
  | none => rfl
  | some qs =>
    simp only [Option.bind_some]
    split_ifs <;> rfl

/-- The product of the sizes of units to their exponents, as an amount. -/
theorem unit_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value}
    {es : List Int} {d : Dimension} {names : List (Nat × Nat)}
    (hexps : exps.val.map (·.val) = es) (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hnames : names.length = es.length) :
    eval.units.unit_out ctx heap frame exps dim vs ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (unitOut c Φ names es d xs) ⦄ := by
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.unit_out
  rw [unitOut_eq]
  have hl := Slice.len_val exps
  obtain ⟨o,read,ho⟩ := sizes_of_spec hvs (Slice.len exps)
  simp only [eval.units.try_convert,eval.units.try_calculate,
    read, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  unfold SizesRep at ho
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq : qsOf xs names.length with
  | none =>
    rw [hq] at ho
    cases o with
    | none => simp only [eval.units.direct_conversion,bind_ok,uncurry,spec_ok]; exact ⟨(Lists.Grew.refl hwf).mono (by omega), trivial⟩
    | some _ => exact ho.elim
  | some qs =>
    rw [hq] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      simp only [Option.bind_some]
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq
      have hqs := hqf
      obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_one_ok
      rw [hr1]
      simp only [bind_ok]
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [Lemma.Proofs.deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      obtain ⟨pr,events,hpr,_,run⟩ :=
        unit_product_checked (alloc.vec.Vec.deref sizes) exps qs es hsz hexps hqe r1 hr1v
      have product := run.direct
      simp only [product,bind_ok,uncurry]
      cases pr with
      | Done p1 =>
        simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte,
          plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount, Std.bind_assoc]
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hr1q] at hp1e
        have hmeas : HeapSpec.MeasDraftRep (.Dimension dim) (.dimension d) := hdim
        obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
          (.Dimension dim) _ (.dimension d) hwf (by omega) hp1v rfl hmeas)
        simp only at hg hrv
        rw [hp1e]
        simp only [HeapSpec.number_draft_eq,bind_ok,uncurry,hint,
          eval.units.direct_conversion]
        refine (spec_ok _).2 ?_
        exact ⟨hg.mono (by omega), OutcomeRep.val hrv⟩
      | Fails op =>
        rw [hr1q] at hpr
        rw [hpr]
        simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,Std.bind_assoc]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op)
            (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise hp hT rfl hwf hW.1 (by omega) hsm hfr hreq
          (by simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens])
          as ⟨o2, h1, h2, h3, h4, h5⟩
        simp only [bind_ok,uncurry,
          eval.units.direct_conversion,spec_ok]
        exact ⟨⟨h1, h2, h3, fun _ => h4⟩, h5⟩

end Lemma.Link.F1
