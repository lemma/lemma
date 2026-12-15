module
public import Specification.Link.Plan
public import Proofs.Plan.BoundRep
public import Proofs.Plan.Pl2Base
public import Proofs.Room.Q2Tab

/-! The frames of every definition (`plan::lengths::frames_of_all`): one iteration of the fuel is
a vector of the base counts, to which every occurrence that applies a definition adds the frames of
its scope; each count is saturated at `2^100`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- What an occurrence adds to the frames of the definition `d` in a scope of `F` frames. -/
def fcContrib (F d : Nat) (o : Expr × Nat × Bool × Ann) : Nat :=
  if appliesTo d o = true then occFrames F o else 0

theorem filter_sum_eq (d F : Nat) (ls : List (Expr × Nat × Bool × Ann)) :
    ((ls.filter (appliesTo d)).map (occFrames F)).sum = (ls.map (fcContrib F d)).sum := by
  induction ls with
  | nil => simp
  | cons o rest ih =>
    by_cases h : appliesTo d o = true
    · simp [h, ih, fcContrib]
    · simp [h, ih, fcContrib]

theorem clamp_add_cap (S a : Nat) : min (min S planCap + min a planCap) planCap = min (S + a) planCap := by
  omega

theorem fcContrib_not (F d : Nat) (x : Expr × Nat × Bool × Ann) (h : ∀ f nn a, x.1 ≠ .apply f nn a) :
    fcContrib F d x = 0 := by
  unfold fcContrib appliesTo
  cases hx : x.1 with
  | apply f nn a => exact absurd hx (h f nn a)
  | _ => simp

theorem fcContrib_apply (F d f nn : Nat) (a) (x : Expr × Nat × Bool × Ann) (h : x.1 = .apply f nn a) :
    fcContrib F d x = if f = d then occFrames F x else 0 := by
  unfold fcContrib appliesTo
  rw [h]
  simp

/-- The innermost loop: every occurrence of one definition adds the frames of its scope to the
definition that it applies. -/
theorem fa_inner_spec (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (i : Usize) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (n : Usize) (frames next : alloc.vec.Vec U128) (p : Usize)
    (v2 : alloc.vec.Vec plan.occurrences.Occurrence) (ls : List (Expr × Nat × Bool × Ann))
    (F : Nat) (Fv : U128) (S0 : Nat → Nat)
    (hocc : occs.val[p.val]? = some v2)
    (hrep : List.Forall₂ (OccurrenceRep ⟨e, v, v1, i⟩ ra) v2.val ls)
    (hf : frames.val[p.val]? = some Fv) (hFv : Fv.val = min F planCap)
    (hlen : next.val.length = n.val)
    (hnext : ∀ d, d < n.val → ∃ x, next.val[d]? = some x ∧ x.val = min (S0 d) planCap) :
    plan.lengths.frames_of_all_loop1_loop1_loop0 e v v1 i occs n frames next p 0#usize ⦃ r =>
      r.val.length = n.val ∧ ∀ d, d < n.val → ∃ x, r.val[d]? = some x ∧
        x.val = min (S0 d + (ls.map (fcContrib F d)).sum) planCap ⦄ := by
  unfold plan.lengths.frames_of_all_loop1_loop1_loop0 plan.lengths.frames_of_all_loop1_loop1_loop0.body
  have hlsl : v2.val.length = ls.length := hrep.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => ls.length - q.2.val)
    (inv := fun q => q.2.val ≤ ls.length ∧ q.1.val.length = n.val ∧
      ∀ d, d < n.val → ∃ x, q.1.val[d]? = some x ∧
        x.val = min (S0 d + ((ls.take q.2.val).map (fcContrib F d)).sum) planCap)
  · rintro ⟨nx, j⟩ ⟨hj, hl, hinv⟩
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index] at hj hl hinv ⊢
    rw [slice_at p hocc]
    simp only [bind_ok]
    by_cases hjl : j.val < ls.length
    · have hjl' : j < alloc.vec.Vec.len v2 := (vec_len_lt v2 j).mpr (by omega)
      simp only [hjl', ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ls[j.val]? = some x := ⟨ls[j.val], by simp [hjl]⟩
      obtain ⟨o, ho, hro⟩ := forall₂_getElem?' hrep hx
      rw [vec_idx j ho]
      simp only [bind_ok]
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hro
      step with applied_spec ⟨e, v, v1, i⟩ o.expr x.1 hr1 as ⟨o1, ho1⟩
      have hj1 : (j.val + 1 ≤ ls.length) := by omega
      obtain ⟨here, hhere, hhle, hhs⟩ := here_ex o x F Fv hr2 hFv
      rcases ho1 with ⟨f, nn, a, u, hxe, rfl, hu⟩ | ⟨rfl, hne⟩
      · simp only
        by_cases hfn : u < n
        · simp only [hfn, ↓reduceIte]
          rw [vec_idx p hf]
          simp only [bind_ok]
          rw [hhere]
          simp only [bind_ok]
          have hud : u.val < n.val := by scalar_tac
          obtain ⟨xu, hxu, hxuv⟩ := hinv u.val hud
          rw [vec_idx u hxu]
          simp only [bind_ok]
          step with sat_add_spec xu here hhle as ⟨i4, hi4⟩
          rw [vec_idx_mut u hxu]
          simp only [bind_ok]
          step as ⟨j1, hj1'⟩
          have hlt : u.val < nx.val.length := by omega
          have hsetlen : (nx.set u i4).val.length = n.val := by simp [hl]
          refine ⟨by omega, hsetlen, ?_, by omega⟩
          intro d hd
          have hxj := take_succ_sum (fcContrib F d) ls j.val x hx
          rw [hj1', hxj]
          by_cases hdu : d = u.val
          · subst hdu
            have hc : fcContrib F u.val x = occFrames F x := by
              rw [fcContrib_apply F u.val f nn a x hxe]; simp [hu.1]
            refine ⟨i4, ?_, ?_⟩
            · simp [hlt]
            · rw [hi4, hxuv, hc, hhs]
              congr 1
              omega
          · have hc : fcContrib F d x = 0 := by
              rw [fcContrib_apply F d f nn a x hxe]
              have : f ≠ d := by rw [← hu.1]; omega
              simp [this]
            obtain ⟨xd, hxd, hxdv⟩ := hinv d hd
            refine ⟨xd, ?_, ?_⟩
            · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
              have : ¬ u.val = d := fun h => hdu h.symm
              simp [this, hxd]
            · rw [hxdv, hc, Nat.add_zero]
        · simp only [hfn, ↓reduceIte]
          step as ⟨j1, hj1'⟩
          refine ⟨by omega, hl, ?_, by omega⟩
          intro d hd
          have hxj := take_succ_sum (fcContrib F d) ls j.val x hx
          rw [hj1', hxj]
          have hc : fcContrib F d x = 0 := by
            rw [fcContrib_apply F d f nn a x hxe]
            have : f ≠ d := by rw [← hu.1]; scalar_tac
            simp [this]
          obtain ⟨xd, hxd, hxdv⟩ := hinv d hd
          exact ⟨xd, hxd, by rw [hxdv, hc, Nat.add_zero]⟩
      · simp only
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, hl, ?_, by omega⟩
        intro d hd
        have hxj := take_succ_sum (fcContrib F d) ls j.val x hx
        rw [hj1', hxj]
        have hc : fcContrib F d x = 0 := fcContrib_not F d x hne
        obtain ⟨xd, hxd, hxdv⟩ := hinv d hd
        exact ⟨xd, hxd, by rw [hxdv, hc, Nat.add_zero]⟩
    · have hjl' : ¬ j < alloc.vec.Vec.len v2 := by
        rw [vec_len_lt]; omega
      simp only [hjl', ↓reduceIte, spec_ok]
      refine ⟨hl, ?_⟩
      have hjeq : j.val = ls.length := by omega
      intro d hd
      obtain ⟨xd, hxd, hxdv⟩ := hinv d hd
      refine ⟨xd, hxd, ?_⟩
      rw [hxdv, hjeq, List.take_length]
  · refine ⟨by simp, hlen, ?_⟩
    intro d hd
    obtain ⟨x, hx, hv⟩ := hnext d hd
    exact ⟨x, hx, by simpa using hv⟩

/-- What the definitions before `p` add to the frames of `d`. -/
def fcBefore (Lq : Nat → List (Expr × Nat × Bool × Ann)) (Fq : Nat → Nat) (d p : Nat) : Nat :=
  ((List.range p).map fun q => ((Lq q).map (fcContrib (Fq q) d)).sum).sum

/-- The loop over the definitions that apply: each adds what its occurrences give. -/
theorem fa_mid_spec (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (i : Usize) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence))
    (n : Usize) (frames next : alloc.vec.Vec U128)
    (Lq : Nat → List (Expr × Nat × Bool × Ann)) (Fq : Nat → Nat) (S0 : Nat → Nat)
    (hocc : ∀ q, q < n.val → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep ⟨e, v, v1, i⟩ ra) v2.val (Lq q))
    (hfr : ∀ q, q < n.val → ∃ Fv, frames.val[q]? = some Fv ∧ Fv.val = min (Fq q) planCap)
    (hlen : next.val.length = n.val)
    (hnext : ∀ d, d < n.val → ∃ x, next.val[d]? = some x ∧ x.val = min (S0 d) planCap) :
    plan.lengths.frames_of_all_loop1_loop1 e v v1 i occs n frames next 0#usize ⦃ r =>
      r.val.length = n.val ∧ ∀ d, d < n.val → ∃ x, r.val[d]? = some x ∧
        x.val = min (S0 d + fcBefore Lq Fq d n.val) planCap ⦄ := by
  unfold plan.lengths.frames_of_all_loop1_loop1 plan.lengths.frames_of_all_loop1_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = n.val ∧
      ∀ d, d < n.val → ∃ x, q.1.val[d]? = some x ∧
        x.val = min (S0 d + fcBefore Lq Fq d q.2.val) planCap)
  · rintro ⟨nx, p⟩ ⟨hp, hl, hinv⟩
    simp only at hp hl hinv ⊢
    by_cases hpn : p < n
    · simp only [hpn, ↓reduceIte]
      have hpn' : p.val < n.val := hpn
      obtain ⟨v2, hv2, hrep⟩ := hocc p.val hpn'
      obtain ⟨Fv, hFv, hFvv⟩ := hfr p.val hpn'
      step with fa_inner_spec e v v1 i ra occs n frames nx p v2 (Lq p.val) (Fq p.val) Fv
        (fun d => S0 d + fcBefore Lq Fq d p.val) hv2 hrep hFv hFvv hl hinv as ⟨nx1, hnx1, hnx2⟩
      step as ⟨p1, hp1⟩
      refine ⟨by omega, hnx1, ?_, by omega⟩
      intro d hd
      obtain ⟨x, hx, hxv⟩ := hnx2 d hd
      refine ⟨x, hx, ?_⟩
      rw [hxv, hp1]
      unfold fcBefore
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · simp only [hpn, ↓reduceIte, spec_ok]
      refine ⟨hl, ?_⟩
      have : p.val = n.val := by have : ¬ p.val < n.val := hpn; omega
      intro d hd
      obtain ⟨x, hx, hxv⟩ := hinv d hd
      exact ⟨x, hx, by rw [hxv, this]⟩
  · refine ⟨by simp, hlen, ?_⟩
    intro d hd
    obtain ⟨x, hx, hxv⟩ := hnext d hd
    exact ⟨x, hx, by simpa [fcBefore] using hxv⟩

/-- The frames that the root and a request give a definition, before any application. -/
def fcBase (RB : Nat → Bool) (rows root k : Nat) : Nat :=
  (if k = root then 1 else 0) + (if RB k = true then 2 * rows else 0)

/-- The loop that makes the base counts. -/
theorem fa_base_spec (i : Usize) (request_rows : Slice Bool) (rows n : Usize) (RB : Nat → Bool)
    (hrr : ∀ k, k < n.val → request_rows.val[k]? = some (RB k)) :
    plan.lengths.frames_of_all_loop1_loop0 i request_rows rows n (alloc.vec.Vec.new U128) 0#usize ⦃ r =>
      r.val.length = n.val ∧ ∀ k, k < n.val → ∃ x, r.val[k]? = some x ∧
        x.val = min (fcBase RB rows.val i.val k) planCap ⦄ := by
  unfold plan.lengths.frames_of_all_loop1_loop0 plan.lengths.frames_of_all_loop1_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧
      ∀ k, k < q.2.val → ∃ x, q.1.val[k]? = some x ∧ x.val = min (fcBase RB rows.val i.val k) planCap)
  · rintro ⟨nx, d⟩ ⟨hd, hl, hinv⟩
    simp only at hd hl hinv ⊢
    by_cases hdn : d < n
    · simp only [hdn, ↓reduceIte]
      have hdn' : d.val < n.val := hdn
      rw [slice_at d (hrr d.val hdn')]
      simp only [bind_ok]
      obtain ⟨c, hc, hcv⟩ : ∃ c : U128, (if d = i then ok 1#u128 else ok 0#u128 : Result U128) = ok c ∧
          c.val = (if d.val = i.val then 1 else 0) := by
        by_cases h : d = i
        · exact ⟨1#u128, by simp [h], by simp [h]⟩
        · have : ¬ d.val = i.val := fun h' => h (by scalar_tac)
          exact ⟨0#u128, by simp [h], by simp [this]⟩
      rw [hc]
      simp only [bind_ok]
      have hpush : nx.val.length < Usize.max := by scalar_tac
      obtain ⟨cnt, hcnt, hcntv⟩ : ∃ cnt : U128, (if RB d.val = true then (do
                let i1 ← lift (UScalar.cast UScalarTy.U128 rows)
                let i2 ← 2#u128 * i1
                plan.bound.sat_add c i2) else ok c : Result U128) = ok cnt ∧
          cnt.val = min (fcBase RB rows.val i.val d.val) planCap := by
        by_cases hb : RB d.val = true
        · simp only [hb, ↓reduceIte, lift, bind_ok]
          have h64 : rows.val < 2 ^ 64 := by
            have h1 := rows.hBounds
            have h2 : UScalarTy.Usize.numBits ≤ 64 := by
              cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
            have h3 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2
            omega
          obtain ⟨i2, hi2, hi2v⟩ : ∃ i2 : U128, 2#u128 * UScalar.cast UScalarTy.U128 rows = ok i2 ∧
              i2.val = 2 * rows.val := by
            have := UScalar.mul_spec (x := 2#u128) (y := UScalar.cast UScalarTy.U128 rows)
              (by
                rw [cast_usize_u128]
                have h2v : (2#u128).val = 2 := rfl
                simp only [UScalar.max, UScalarTy.numBits, h2v]
                omega)
            obtain ⟨r, hr, hrv⟩ := Lemma.Proofs.spec_imp_exists this
            exact ⟨r, hr, by rw [hrv, cast_usize_u128]; rfl⟩
          rw [hi2]
          simp only [bind_ok]
          have := sat_add_spec c i2 (by
            rw [hi2v]
            have : (2 : Nat) ^ 65 ≤ planCap := by unfold planCap; norm_num
            omega)
          obtain ⟨r, hr, hrv⟩ := Lemma.Proofs.spec_imp_exists this
          refine ⟨r, hr, ?_⟩
          rw [hrv, hi2v, hcv]
          simp [fcBase, hb]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨c, by simp, ?_⟩
          rw [hcv]
          simp [fcBase, hb]
          have : (if d.val = i.val then 1 else 0) ≤ planCap := by split <;> unfold planCap <;> omega
          omega
      rw [hcnt]
      simp only [bind_ok]
      step with alloc.vec.Vec.push_spec nx cnt hpush as ⟨nx1, hnx1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hnx1]; simp [hl, hd1]
      · intro k hk
        by_cases hkd : k = d.val
        · subst hkd
          refine ⟨cnt, ?_, hcntv⟩
          rw [hnx1]
          simp [hl]
        · have hk' : k < d.val := by omega
          obtain ⟨xk, hxk, hxkv⟩ := hinv k hk'
          refine ⟨xk, ?_, hxkv⟩
          rw [hnx1, List.getElem?_append_left (by omega)]
          exact hxk
    · simp only [hdn, ↓reduceIte, spec_ok]
      have : d.val = n.val := by have : ¬ d.val < n.val := hdn; omega
      refine ⟨by rw [hl, this], ?_⟩
      intro k hk
      exact hinv k (by omega)
  · refine ⟨by simp, by simp, ?_⟩
    intro k hk
    simp at hk

/-- The zero counts. -/
theorem fa_zero_spec (n : Usize) (frames : alloc.vec.Vec U128) (d : Usize)
    (hd : d.val ≤ n.val) (hf : frames.val = List.replicate d.val 0#u128) :
    plan.lengths.frames_of_all_loop0 n frames d ⦃ r => r.val = List.replicate n.val 0#u128 ⦄ := by
  unfold plan.lengths.frames_of_all_loop0 plan.lengths.frames_of_all_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val 0#u128)
  · rintro ⟨nx, d⟩ ⟨hd, hl⟩
    simp only at hd hl ⊢
    by_cases hdn : d < n
    · simp only [hdn, ↓reduceIte]
      have hpush : nx.val.length < Usize.max := by
        have : nx.val.length = d.val := by rw [hl]; simp
        scalar_tac
      step with alloc.vec.Vec.push_spec nx 0#u128 hpush as ⟨nx1, hnx1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hnx1, hl, hd1, List.replicate_succ']
    · simp only [hdn, ↓reduceIte, spec_ok]
      have : d.val = n.val := by have : ¬ d.val < n.val := hdn; omega
      rw [hl, this]
  · exact ⟨hd, hf⟩

/-- The fuel loop: each iteration is the base counts plus what the occurrences add. -/
theorem fa_fuel_spec (e : ir.program.Exprs) (v : alloc.vec.Vec ir.program.Definition)
    (v1 : alloc.vec.Vec ir.program.MeasureDecl) (i : Usize) (ra : ir.annotations.Annotations)
    (occs : Slice (alloc.vec.Vec plan.occurrences.Occurrence)) (request_rows : Slice Bool)
    (rows n : Usize) (frames : alloc.vec.Vec U128)
    (Lq : Nat → List (Expr × Nat × Bool × Ann)) (RB : Nat → Bool) (FQ : Nat → Nat → Nat)
    (hn : n.val < Usize.max)
    (hocc : ∀ q, q < n.val → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep ⟨e, v, v1, i⟩ ra) v2.val (Lq q))
    (hrr : ∀ k, k < n.val → request_rows.val[k]? = some (RB k))
    (hstep : ∀ k d, FQ (k + 1) d = fcBase RB rows.val i.val d + fcBefore Lq (FQ k) d n.val)
    (hlen : frames.val.length = n.val)
    (hinit : ∀ d, d < n.val → ∃ x, frames.val[d]? = some x ∧ x.val = min (FQ 0 d) planCap) :
    plan.lengths.frames_of_all_loop1 e v v1 i occs request_rows rows n frames 0#usize ⦃ r =>
      r.val.length = n.val ∧ ∀ d, d < n.val → ∃ x, r.val[d]? = some x ∧
        x.val = min (FQ (n.val + 1) d) planCap ⦄ := by
  unfold plan.lengths.frames_of_all_loop1 plan.lengths.frames_of_all_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ n.val + 1 ∧ q.1.val.length = n.val ∧
      ∀ d, d < n.val → ∃ x, q.1.val[d]? = some x ∧ x.val = min (FQ q.2.val d) planCap)
  · rintro ⟨fr, fuel⟩ ⟨hf, hl, hinv⟩
    simp only at hf hl hinv ⊢
    step as ⟨n1, hn1⟩
    by_cases hfn : fuel < n1
    · simp only [hfn, ↓reduceIte]
      have hfn' : fuel.val < n.val + 1 := by scalar_tac
      step with fa_base_spec i request_rows rows n RB hrr as ⟨nb, hnb1, hnb2⟩
      obtain ⟨nm, hcall, hnm1, hnm2⟩ := Lemma.Proofs.spec_imp_exists
        (fa_mid_spec e v v1 i ra occs n fr nb Lq (FQ fuel.val)
          (fcBase RB rows.val i.val) hocc hinv hnb1 hnb2)
      rw [hcall]
      simp only [bind_ok]
      step with RoomQ.same_sites fr nm as ⟨same, heq⟩
      by_cases hs : same = true
      · simp only [hs, ↓reduceIte, spec_ok]
        have hfix := heq hs
        subst nm
        refine ⟨hl, ?_⟩
        -- Reapply the same deterministic round to the unchanged saturated vector.
        -- The unsaturated mathematical counts may still grow above the cap.
        have stable : ∀ k, fuel.val ≤ k → ∀ d, d < n.val → ∃ x,
            fr.val[d]? = some x ∧ x.val = min (FQ k d) planCap := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hinv
          | succ k _ ih =>
            obtain ⟨next, hnext, -, hvals⟩ := Lemma.Proofs.spec_imp_exists
              (fa_mid_spec e v v1 i ra occs n fr nb Lq (FQ k)
                (fcBase RB rows.val i.val) hocc ih hnb1 hnb2)
            rw [hcall] at hnext
            cases Result.ok_injective hnext
            intro d hd
            rw [hstep]
            exact hvals d hd
        exact stable _ hf
      · rw [ite_eq_right hs]
        step as ⟨f1, hf1⟩
        refine ⟨by omega, hnm1, ?_, by omega⟩
        intro d hd
        obtain ⟨x, hx, hxv⟩ := hnm2 d hd
        refine ⟨x, hx, ?_⟩
        rw [hxv, hf1, hstep]
    · simp only [hfn, ↓reduceIte, spec_ok]
      have : fuel.val = n.val + 1 := by
        have : ¬ fuel.val < n1.val := hfn
        scalar_tac
      refine ⟨hl, ?_⟩
      intro d hd
      obtain ⟨x, hx, hxv⟩ := hinv d hd
      exact ⟨x, hx, by rw [hxv, this]⟩
  · refine ⟨by simp, hlen, ?_⟩
    intro d hd
    exact hinit d hd

end Lemma.Link
