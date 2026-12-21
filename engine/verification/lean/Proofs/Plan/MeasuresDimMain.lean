module
public import Proofs.Plan.MeasuresDimStep

/-! `dim_wide` and `dim` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem wval_via_map (a : List (Usize × plan.measures.Wide)) (m : Nat) :
    wval a m = (((a.map (fun p => (p.1.val, wint p.2))).filter fun q => q.1 == m).map Prod.snd).sum := by
  unfold wval
  rw [List.filter_map, List.map_map]
  rfl

theorem wval_eq_of_map {a b : List (Usize × plan.measures.Wide)}
    (h : a.map (fun p => (p.1.val, wint p.2)) = b.map (fun p => (p.1.val, wint p.2))) (m : Nat) :
    wval a m = wval b m := by
  rw [wval_via_map, wval_via_map, h]

/-- The dimension of every measure of a closed set of measures is that of the next fuel once it is
that of the one before (the fixpoint is reached). -/
theorem stab_step {P : Program} {ids : List Usize} (hlt : ∀ y ∈ ids, y.val < P.measures.length)
    (hcl : Closed P ids) (f : Nat) (hf : ∀ x ∈ ids, P.dimFuel (f + 1) x.val = P.dimFuel f x.val) :
    ∀ x ∈ ids, P.dimFuel (f + 2) x.val = P.dimFuel (f + 1) x.val := by
  intro x hx
  have hxn := hlt x hx
  obtain ⟨pm, hpm⟩ : ∃ pm, P.measures[x.val]? = some pm := ⟨P.measures[x.val], by simp [hxn]⟩
  cases pm with
  | own => rw [dimFuel_own P (f + 1) x.val hpm, dimFuel_own P f x.val hpm]
  | derived fs =>
    rw [dimFuel_derived P (f + 1) x.val fs hpm, dimFuel_derived P f x.val fs hpm]
    congr 1
    apply List.map_congr_left
    intro y hy
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hjf : j < fcount P x.val := by simp [fcount, hpm, hj]
    have hfy : fs[j]? = some y := by rw [List.getElem?_eq_getElem hj, hjy]
    by_cases hy1 : y.1 < P.measures.length
    · obtain ⟨z, hz, hzy⟩ := hcl x hx j hjf fs y hpm hfy hy1
      rw [← hzy, hf z hz]
    · have : P.measures[y.1]? = none := by
        rw [List.getElem?_eq_none_iff]; omega
      rw [dimFuel_none P _ _ this, dimFuel_none P _ _ this]

theorem stab {P : Program} {ids : List Usize} (hlt : ∀ y ∈ ids, y.val < P.measures.length)
    (hcl : Closed P ids) (f : Nat) (hf : ∀ x ∈ ids, P.dimFuel (f + 1) x.val = P.dimFuel f x.val) :
    ∀ j, ∀ x ∈ ids, P.dimFuel (f + j) x.val = P.dimFuel f x.val := by
  have key : ∀ j, ∀ x ∈ ids, P.dimFuel (f + j + 1) x.val = P.dimFuel (f + j) x.val := by
    intro j
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      have := stab_step hlt hcl (f + j) ih
      intro x hx
      have := this x hx
      simpa [Nat.add_assoc] using this
  intro j
  induction j with
  | zero => intro x hx; rfl
  | succ j ih => intro x hx; rw [← Nat.add_assoc, key j x hx, ih x hx]

theorem init_spec (P : Program) (ids : alloc.vec.Vec Usize) :
    plan.measures.empty_dimensions (alloc.vec.Vec.new _) ids.len ⦃ cur => CurOk P P.measures.length 0 ids.val cur.val ⦄ := by
  unfold plan.measures.empty_dimensions plan.measures.empty_dimensions_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide)) × Usize) =>
      ids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ids.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ e ∈ q.1.val, e.val = [])
  · rintro ⟨cu, i⟩ ⟨hi, hl, hall⟩
    simp only at hi hl hall
    dsimp only
    unfold plan.measures.empty_dimensions_loop.body
    by_cases hlt : i.val < ids.val.length
    · have hl2 : i < alloc.vec.Vec.len ids := by scalar_tac
      simp only [hl2, ↓reduceIte]
      have hmax : ids.val.length ≤ Usize.max := ids.property
      step as ⟨cu', hcu'⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hcu']; simp [hl]; omega
      · intro e he
        rw [hcu'] at he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact hall e he
        · subst he; simp [alloc.vec.Vec.new]
    · have hl2 : ¬ i < alloc.vec.Vec.len ids := by scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      have : i.val = ids.val.length := by omega
      refine ⟨by omega, ?_⟩
      intro i' x v hx hv
      have hv' : v ∈ cu.val := List.mem_of_getElem? hv
      have := hall v hv'
      refine ⟨⟨?_, ?_⟩, fun m => ?_⟩
      · rw [this]; simp
      · intro q hq; rw [this] at hq; simp at hq
      · rw [this]; simp [wval, Program.dimFuel]
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], ?_⟩
    intro e he; simp [alloc.vec.Vec.new] at he

theorem compare_spec
    (cur next : Slice (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (hl : next.val.length = cur.val.length)
    (hwf : ∀ a ∈ cur.val, ∀ p ∈ a.val, Natural.Wf p.2.magnitude)
    (hwf2 : ∀ a ∈ next.val, ∀ p ∈ a.val, Natural.Wf p.2.magnitude)
    (stable : Bool) (k : Usize) (hk : k.val ≤ next.val.length) :
    plan.measures.dimensions_stable_loop cur next stable k ⦃ r => r = true →
      stable = true ∧ ∀ (i : Nat) (a b : alloc.vec.Vec (Usize × plan.measures.Wide)),
        k.val ≤ i → next.val[i]? = some a → cur.val[i]? = some b →
          ∀ m, wval a.val m = wval b.val m ⦄ := by
  unfold plan.measures.dimensions_stable_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => next.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ next.val.length ∧
      (q.1 = true → stable = true ∧ ∀ (i : Nat) (a b : alloc.vec.Vec (Usize × plan.measures.Wide)),
        k.val ≤ i → i < q.2.val → next.val[i]? = some a → cur.val[i]? = some b →
          ∀ m, wval a.val m = wval b.val m))
  · rintro ⟨st, j⟩ ⟨hj, hst⟩
    simp only at hj hst
    dsimp only
    unfold plan.measures.dimensions_stable_loop.body
    cases st with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]; intro h; simp at h
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : j.val < next.val.length
      · have hl2 : j < Slice.len next := by scalar_tac
        simp only [hl2, ↓reduceIte]
        have hn1 : next.val[j.val]? = some next.val[j.val] := List.getElem?_eq_getElem hlt
        have hjc : j.val < cur.val.length := by omega
        have hc1 : cur.val[j.val]? = some (cur.val[j.val]'hjc) := List.getElem?_eq_getElem hjc
        rw [Lemma.Link.slice_at j hn1]
        simp only [bind_ok]
        rw [Lemma.Link.slice_at j hc1]
        simp only [bind_ok]
        have hsame := wide_dim_same_spec (alloc.vec.Vec.deref next.val[j.val])
          (alloc.vec.Vec.deref (cur.val[j.val]'hjc))
          (by intro p hp; rw [deref_val] at hp; exact hwf2 _ (List.getElem_mem hlt) p hp)
          (by intro p hp; rw [deref_val] at hp; exact hwf _ (List.getElem_mem hjc) p hp)
        step with hsame as ⟨b, hb⟩
        step as ⟨j', hj'⟩
        refine ⟨by omega, ?_, by omega⟩
        intro hbt
        obtain ⟨hs0, hall⟩ := hst rfl
        refine ⟨hs0, ?_⟩
        intro i a b2 hki hij hna hcb
        rcases Nat.lt_or_ge i j.val with hl3 | hl3
        · exact hall i a b2 hki hl3 hna hcb
        · have : i = j.val := by omega
          subst this
          rw [hn1] at hna; rw [hc1] at hcb
          have ha := Option.some.inj hna; have hb2 := Option.some.inj hcb
          subst ha; subst hb2
          intro m
          apply wval_eq_of_map
          simpa using hb hbt
      · have hl2 : ¬ j < Slice.len next := by scalar_tac
        simp only [hl2, ↓reduceIte, spec_ok]
        intro _
        obtain ⟨hs0, hall⟩ := hst rfl
        refine ⟨hs0, ?_⟩
        intro i a b2 hki hna hcb
        exact hall i a b2 hki (by have := (List.getElem?_eq_some_iff.mp hna).1; omega) hna hcb
  · refine ⟨hk, fun h => ⟨h, ?_⟩⟩
    intro i a b hki hlt; simp only at hlt; omega

theorem curOk_wf {P : Program} {n k : Nat} {ids : List Usize}
    {cur : List (alloc.vec.Vec (Usize × plan.measures.Wide))} (h : CurOk P n k ids cur) :
    ∀ a ∈ cur, ∀ p ∈ a.val, Natural.Wf p.2.magnitude := by
  intro a ha p hp
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  have hil : i < ids.length := by rw [← h.1]; exact hi
  have := (h.2 i ids[i] a (List.getElem?_eq_getElem hil) (by rw [List.getElem?_eq_getElem hi, hia])).1
  exact (this.2 p hp).2.1

open SC.DiscoveryWriter

theorem loop1_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (ids : Slice Usize) (hcl : Closed P ids.val)
    (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (cur spare : alloc.vec.Vec Terms) (fuel : Usize)
    (capacity : spare.val.length = ids.val.length)
    (stable : Bool) (hcur : CurOk P P.measures.length fuel.val ids.val cur.val)
    (hf : fuel.val ≤ P.measures.length)
    (hst : stable = true → 1 ≤ fuel.val ∧
      ∀ x ∈ ids.val, P.dimFuel fuel.val x.val = P.dimFuel (fuel.val - 1) x.val) :
    ∃ r, LocalRead (fun inst state =>
      plan.measures.dimension_rounds_loop inst.MeasureBufferInst state rp ids cur spare fuel stable) r ∧
      ∃ f, f ≤ P.measures.length ∧ CurOk P P.measures.length f ids.val r.val ∧
        ∀ x ∈ ids.val, P.dimFuel f x.val = P.dimFuel P.measures.length x.val := by
  by_cases stop : stable = true
  · obtain ⟨h1,h2⟩ := hst stop
    refine ⟨cur,Checks.constant _ ?_,fuel.val,hf,hcur,?_⟩
    · intro M inst state
      unfold plan.measures.dimension_rounds_loop
      rw [loop.eq_def]
      simp [plan.measures.dimension_rounds_loop.body,stop]
    · have hfix := stab hlt hcl (fuel.val - 1) (by
        intro x hx; have := h2 x hx; rwa [show fuel.val - 1 + 1 = fuel.val by omega])
      intro x hx
      have := hfix (P.measures.length - (fuel.val - 1)) x hx
      rw [show fuel.val - 1 + (P.measures.length - (fuel.val - 1)) = P.measures.length by omega] at this
      rw [this, ← h2 x hx]
  have len := meas_len h
  by_cases more : fuel < rp.measures.len
  · obtain ⟨nx,round,hnx⟩ := dim_step_spec h hp hC fuel.val hf ids cur.deref hcl hlt spare capacity
      (by simpa using hcur)
    obtain ⟨flag,compare,stableEq⟩ := spec_imp_exists (compare_spec cur.deref nx.deref
      (by simp [hnx.1,hcur.1]) (by simpa using curOk_wf hcur) (by simpa using curOk_wf hnx) true 0#usize
      (by simp))
    obtain ⟨next,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := fuel) (y := 1#usize) (by scalar_tac))
    have step : next.val = fuel.val + 1 := by simpa using eq
    have previous : flag = true → 1 ≤ next.val ∧
        ∀ x ∈ ids.val, P.dimFuel next.val x.val = P.dimFuel (next.val - 1) x.val := by
      intro yes
      have hall := (stableEq yes).2
      simp only [deref_val] at hall
      refine ⟨by omega,?_⟩
      intro x hx
      obtain ⟨i,hi,hix⟩ := List.getElem_of_mem hx
      have hil1 : i < nx.val.length := by rw [hnx.1]; exact hi
      have hil2 : i < cur.val.length := by rw [hcur.1]; exact hi
      have e1 := hnx.2 i x (nx.val[i]'hil1) (by rw [List.getElem?_eq_getElem hi,hix])
        (List.getElem?_eq_getElem hil1)
      have e2 := hcur.2 i x (cur.val[i]'hil2) (by rw [List.getElem?_eq_getElem hi,hix])
        (List.getElem?_eq_getElem hil2)
      have := hall i _ _ (by simp) (List.getElem?_eq_getElem hil1) (List.getElem?_eq_getElem hil2)
      rw [step, Nat.add_sub_cancel]
      apply Finsupp.ext
      intro m
      rw [← e1.2 m, ← e2.2 m]
      exact this m
    obtain ⟨r,tail,post⟩ := loop1_spec h hp hC ids hcl hlt nx cur next hcur.1 flag
      (by rw [step]; exact hnx) (by scalar_tac) previous
    refine ⟨r,round.thenCall tail ?_ ?_,post⟩
    · intro M inst state after call
      unfold plan.measures.dimension_rounds_loop
      rw [loop.eq_def]
      simp only [plan.measures.dimension_rounds_loop.body,Bool.false_eq_true,stop,more,↓reduceIte,call,bind_ok,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,plan.measures.dimensions_stable,compare,inc]
    · intro M inst state reason after denied
      unfold plan.measures.dimension_rounds_loop
      rw [loop.eq_def]
      simp [plan.measures.dimension_rounds_loop.body,stop,more,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · have eq : fuel.val = P.measures.length := by scalar_tac
    refine ⟨cur,Checks.constant _ ?_,fuel.val,hf,hcur,fun x _ => by rw [eq]⟩
    intro M inst state
    unfold plan.measures.dimension_rounds_loop
    rw [loop.eq_def]
    simp [plan.measures.dimension_rounds_loop.body,stop,more]
termination_by P.measures.length - fuel.val
decreasing_by scalar_tac

end Lemma.Link.Meas
