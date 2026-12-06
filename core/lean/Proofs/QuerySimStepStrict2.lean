module
public import Proofs.QuerySimStepStrict1

/-! The strict rules of a place that read places of their own frame (P3 of the simulation,
RFC-violations §7): `prim`, `range`, `lower`, `upper`, `member`, `violate`, `append`, `top` and
`lookup`.

Their reads are the operands in the frame of the place, so the reads of a related target place are
the same expressions in the related frame: distinct in the target exactly when distinct in the
source. The target memo gives each a related outcome, or a `present` violation for a list covered
through a `present` source (`fmemo`, `tgt`). Then the target outcome is related (`strict_exact`),
or it has a `present` source (`strict_present`), and the source outcome is covered at a place that
may have a `present` source: a scalar or a violation by `free`, a list by the elements of the lists
it was made of, an instance (`lookup`) by `pick`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepStrict

open QuerySimStepBasic

/-! ## Reads of one frame -/

theorem gets_sim {w : World} {M : Memo} {Φ Ψ : Frame} :
    ∀ {xs : List Expr} {os : List Outcome}, Gets M (xs.map fun e => ⟨Φ, e⟩) os →
      ∃ os', Gets (fmemo w Φ Ψ M) (xs.map fun e => ⟨Ψ, e⟩) os' ∧
        List.Forall₂ (fun o o' => ∃ y ∈ xs, M ⟨Φ, y⟩ = some o ∧ o' = tgt w ⟨Ψ, y⟩ o) os os'
  | [], _, h => by cases h; exact ⟨[], .nil, .nil⟩
  | y :: ys, _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons hM hr =>
      obtain ⟨os', hg, hf⟩ := gets_sim (w := w) (Ψ := Ψ) hr
      refine ⟨tgt w ⟨Ψ, y⟩ _ :: os', .cons (by rw [fmemo_at, hM]; rfl) hg,
        .cons ⟨y, List.mem_cons_self, hM, rfl⟩ (hf.imp fun a b hab => ?_)⟩
      obtain ⟨z, hz, h1, h2⟩ := hab
      exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩

theorem gets_vals {M : Memo} {Φ : Frame} :
    ∀ {xs : List Expr} {vs : List Value}, Gets M (xs.map fun e => ⟨Φ, e⟩) (vs.map Outcome.val) →
      List.Forall₂ (fun y u => M ⟨Φ, y⟩ = some (.val u)) xs vs
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | y :: ys, u :: us, h => by
    rw [List.map_cons, List.map_cons] at h
    cases h with
    | cons hM hr => exact .cons hM (gets_vals hr)

/-- The rule of a strict operator over operands of its own frame, followed into a related target
frame: the target reads the same expressions, its outcome is related to the source's, or it has a
`present` source and the source outcome is covered by `hpres`. -/
theorem strict_case {w₂ : World} {M : Memo} {Φ Ψ : Frame} {x : Expr} {xs : List Expr}
    {os : List Outcome} {o : Outcome} {f f' : List Value → Option Outcome}
    (hcov : ∀ y o', y ∈ xs → M ⟨Φ, y⟩ = some o' → Covered w₂ ⟨Ψ, y⟩ o')
    (hgets : Gets M (xs.map fun e => ⟨Φ, e⟩) os) (ho : strict os f = some o)
    (hf : ∀ vs vs', List.Forall₂ (VRel w₂) vs vs' → f vs = some o →
      ∃ o', f' vs' = some o' ∧ ORel w₂ o o')
    (hA : ∀ {os' o'}, Gets (fmemo w₂ Φ Ψ M) (xs.map fun e => ⟨Ψ, e⟩) os' →
      strict os' f' = some o' → (ORel w₂ o o' ∨ o'.HasPresent) →
      AStep w₂ (fmemo w₂ Φ Ψ M) ⟨Ψ, x⟩ (xs.map fun e => ⟨Ψ, e⟩) o')
    (hpres : ∀ v, o = .val v → MayBePresent w₂ ⟨Ψ, x⟩ →
      (∀ y ∈ xs, MayRead' w₂ ⟨Ψ, x⟩ ⟨Ψ, y⟩) →
      (∃ y ∈ xs, ∃ u o₁, M ⟨Φ, y⟩ = some (.val u) ∧ (¬ u.Rigid ∧ ∀ j, u ≠ .inst j) ∧
        MayOut w₂ ⟨Ψ, y⟩ o₁ ∧ o₁.HasPresent) →
      Covered w₂ ⟨Ψ, x⟩ (.val v))
    (hΦ : FRel w₂ Φ Ψ) : StepCov w₂ ⟨Ψ, x⟩ (xs.map fun e => ⟨Φ, e⟩) o := by
  obtain ⟨os', hg', hD⟩ := gets_sim (w := w₂) (Ψ := Ψ) hgets
  have hfr : ∀ r ∈ xs.map (fun e => (⟨Φ, e⟩ : Place)), r.frame = Φ := by
    intro r hr
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hr
    rfl
  have hcov' : ∀ y o', M ⟨Φ, y⟩ = some o' →
      (⟨Φ, y⟩ : Place) ∈ xs.map (fun e => (⟨Φ, e⟩ : Place)) → Covered w₂ ⟨Ψ, y⟩ o' := by
    intro y o' hM hm
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
    simp only [Place.mk.injEq, true_and] at he
    subst he
    exact hcov z o' hz hM
  have hhr := fmemo_hr (w := w₂) hfr hcov'
  have hmap : (xs.map fun e => (⟨Φ, e⟩ : Place)).map (rl Ψ) = xs.map fun e => ⟨Ψ, e⟩ := by
    simp [rl, Function.comp_def]
  rw [hmap] at hhr
  have hrd : ∀ {o'}, strict os' f' = some o' → (ORel w₂ o o' ∨ o'.HasPresent) →
      ∀ r ∈ xs.map (fun e => (⟨Φ, e⟩ : Place)), ∃ r', PRel w₂ r r' ∧ MayRead' w₂ ⟨Ψ, x⟩ r' := by
    intro o' hs hor r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact ⟨⟨Ψ, y⟩, ⟨rfl, hΦ⟩, MayRead'.step (hA hg' hs hor) hhr (List.mem_map_of_mem hy)⟩
  have hJ : List.Forall₂ (fun a b => ORel w₂ a b ∨
      ((∃ y ∈ xs, M ⟨Φ, y⟩ = some a ∧ b = tgt w₂ ⟨Ψ, y⟩ a) ∧ b.HasPresent ∧
        ∃ u, a = .val u ∧ ¬ u.Rigid ∧ ∀ j, u ≠ .inst j)) os os' := by
    refine hD.imp fun a b hab => ?_
    obtain ⟨y, hy, hM, rfl⟩ := hab
    rcases JRel.of_tgt (tgt_spec (hcov y a hy hM)).2 with h | ⟨hp, u, rfl, hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨y, hy, hM, rfl⟩, hp, u, rfl, hu⟩
  rcases forall₂_or hJ with hO | ⟨a, -, b, hb, ⟨y, hy, hM, rfl⟩, hp, u, rfl, hu⟩
  · obtain ⟨o', hs, hor⟩ := strict_exact hO ho hf
    exact ⟨Or.inl ⟨o', MayOut.step (hA hg' hs (Or.inl hor)) hhr, hor⟩, hrd hs (Or.inl hor)⟩
  · obtain ⟨o', hs, hp'⟩ := strict_present (f' := f') hb hp
    have hm := MayOut.step (hA hg' hs (Or.inr hp')) hhr
    refine ⟨?_, hrd hs (Or.inr hp')⟩
    cases o with
    | violation S hS => exact Covered.free ⟨o', hm, hp'⟩ (fun v hv => by cases hv)
    | val v =>
      exact hpres v rfl ⟨o', hm, hp'⟩
        (fun z hz => MayRead'.step (hA hg' hs (Or.inr hp')) hhr (List.mem_map_of_mem hz))
        ⟨y, hy, u, _, hM, hu, (tgt_spec (hcov y _ hy hM)).1, hp⟩

/-! ## What the operators give -/

theorem appendOut_inv {vs : List Value} {v : Value} (h : appendOut vs = some (.val v)) :
    ∃ a b x y, vs = [a, b] ∧ a.asList? = some x ∧ b.asList? = some y ∧ v = .list (x ++ y) := by
  unfold appendOut at h
  split at h
  · rename_i a b
    cases ha : a.asList? with
    | none => rw [ha] at h; simp at h
    | some x =>
      cases hb : b.asList? with
      | none => rw [ha, hb] at h; simp at h
      | some y =>
        rw [ha, hb] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq, Outcome.val.injEq] at h
        exact ⟨a, b, x, y, rfl, ha, hb, h.symm⟩
  · cases h

theorem lookupOut_inv {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : lookupOut c Φ vs = some (.val v)) :
    ∃ rows ks r key, vs = .keyed rows :: ks ∧ v = .inst r ∧ (r, key) ∈ rows ∧
      ∀ u ∈ ks, u.Rigid := by
  unfold lookupOut at h
  split at h
  · rename_i rows ks
    cases hm : ks.mapM scOf with
    | none => rw [hm] at h; simp at h
    | some ss =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hks : ∀ u ∈ ks, u.Rigid := by
        intro u hu
        have hs := mapM_isSome (f := scOf) (by rw [hm]; rfl) u hu
        refine .scalar fun hn => ?_
        simp [scOf, hn] at hs
      split at h
      · rename_i hx
        simp only [Outcome.val.injEq] at h
        obtain ⟨key, hmem, -⟩ := hx.choose_spec
        exact ⟨rows, ks, _, key, rfl, h.symm, hmem, hks⟩
      · simp [Ctx.raise] at h
  · cases h

/-! ## Ranges that hold lists -/

theorem asList_scOf {v : Value} {ts : List Thunk} (h : v.asList? = some ts) : scOf v = none := by
  cases v <;> simp_all [Value.asList?, scOf, view]

/-- A rigid value that a place may have out of nothing and that no operator orders. -/
def holeVal : Value := .range (.bool true) (.bool true)

theorem holeVal_rigid : holeVal.Rigid := .range (.scalar (by simp [view])) (.scalar (by simp [view]))

/-- A covered value has, at the place, a value that the place may have and that it holds holes
for: a related one, or one that no operator orders, for a value that no operator orders. -/
theorem hole_of_cov {w : World} {ρ : Place} {a : Value} (h : Covered w ρ (.val a)) :
    ∃ a', MayOut w ρ (.val a') ∧ VHole w ρ a a' ∧
      (VRel w a a' ∨ (scOf a = none ∧ scOf a' = none)) := by
  have hfree : MayBePresent w ρ → MayOut w ρ (.val holeVal) := by
    rintro ⟨o₁, h₁, hp₁⟩
    exact .free h₁ hp₁ (fun v hv => by cases hv; exact holeVal_rigid)
  rcases h with ⟨o', ho', hr⟩ | ⟨hp, v, ts, he, hv, hel⟩ | ⟨hp, v, v', he, hm, hh⟩
  · cases hr with
    | val hvv => exact ⟨_, ho', .rel hvv, Or.inl hvv⟩
  · cases he
    exact ⟨holeVal, hfree hp, .list hv hel, Or.inr ⟨asList_scOf hv, rfl⟩⟩
  · cases he
    cases hh with
    | rel hvv => exact ⟨_, hm, .rel hvv, Or.inl hvv⟩
    | list hv hel => exact ⟨holeVal, hfree hp, .list hv hel, Or.inr ⟨asList_scOf hv, rfl⟩⟩
    | range ha hb => exact ⟨_, hm, .range ha hb, Or.inr ⟨rfl, rfl⟩⟩

theorem orderedRange_none {a b : Value} (h : scOf a = none ∨ scOf b = none) :
    orderedRange a b = .range a b := by
  unfold orderedRange opCmp
  rcases h with h | h <;> simp [h]

/-- `range` of two covered values, at a place that may have a `present` source. -/
theorem range_cov {w : World} {Ψ : Frame} {lo hi : Expr} {a b : Value}
    (hca : Covered w ⟨Ψ, lo⟩ (.val a)) (hcb : Covered w ⟨Ψ, hi⟩ (.val b)) (hab : lo = hi → a = b)
    (hp : MayBePresent w ⟨Ψ, .range lo hi⟩) :
    Covered w ⟨Ψ, .range lo hi⟩ (.val (orderedRange a b)) := by
  obtain ⟨a', hma, hha, hra⟩ := hole_of_cov hca
  obtain ⟨b', hmb, hhb, hrb⟩ : ∃ b', MayOut w ⟨Ψ, hi⟩ (.val b') ∧ VHole w ⟨Ψ, hi⟩ b b' ∧
      (VRel w b b' ∨ (scOf b = none ∧ scOf b' = none)) ∧ (lo = hi → b' = a') := by
    by_cases hlh : lo = hi
    · subst hlh
      cases hab rfl
      exact ⟨a', hma, hha, hra, fun _ => rfl⟩
    · obtain ⟨b', h1, h2, h3⟩ := hole_of_cov hcb
      exact ⟨b', h1, h2, h3, fun h => absurd h hlh⟩
  let M2 : Memo := fun r => if r = ⟨Ψ, lo⟩ then some (.val a') else
    if r = ⟨Ψ, hi⟩ then some (.val b') else none
  have hMa : M2 ⟨Ψ, lo⟩ = some (.val a') := by simp [M2]
  have hMb : M2 ⟨Ψ, hi⟩ = some (.val b') := by
    by_cases hlh : lo = hi
    · subst hlh
      rw [hrb.2 rfl]
      simp [M2]
    · have hne : (⟨Ψ, hi⟩ : Place) ≠ ⟨Ψ, lo⟩ := by
        intro h
        cases h
        exact hlh rfl
      simp [M2, hne]
  have hg : Gets M2 [⟨Ψ, lo⟩, ⟨Ψ, hi⟩] [.val a', .val b'] := .cons hMa (.cons hMb .nil)
  have hst : strict [.val a', .val b'] rangeOut = some (.val (orderedRange a' b')) := by
    simp [strict, Outcome.IsVal, Outcome.value?, rangeOut]
  have hA : AStep w M2 ⟨Ψ, .range lo hi⟩ [⟨Ψ, lo⟩, ⟨Ψ, hi⟩] (.val (orderedRange a' b')) :=
    AStep.step (Step.range hg hst) (by rintro ⟨k, hk, -⟩; cases hk) (p3_noChange rfl) (by
      have hda : Value.DepthLE w.depthLimit a' := MayOut.depth hma
      have hdb : Value.DepthLE w.depthLimit b' := MayOut.depth hmb
      show Value.DepthLE w.depthLimit (orderedRange a' b')
      unfold orderedRange
      split
      · exact .range hdb hda
      · exact .range hda hdb)
  have hr : ∀ r ∈ [(⟨Ψ, lo⟩ : Place), ⟨Ψ, hi⟩], ∀ o', M2 r = some o' → MayOut w r o' := by
    intro r hr o' hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hMa] at hM; cases hM; exact hma
    · rw [hMb] at hM; cases hM; exact hmb
  have hm := MayOut.step hA hr
  have hrda : MayRead' w ⟨Ψ, .range lo hi⟩ ⟨Ψ, lo⟩ := MayRead'.step hA hr (by simp)
  have hrdb : MayRead' w ⟨Ψ, .range lo hi⟩ ⟨Ψ, hi⟩ := MayRead'.step hA hr (by simp)
  have hhole : (scOf a = none ∧ scOf a' = none) ∨ (scOf b = none ∧ scOf b' = none) →
      Covered w ⟨Ψ, .range lo hi⟩ (.val (orderedRange a b)) := by
    intro h
    rw [orderedRange_none (h.imp (·.1) (·.1))]
    rw [orderedRange_none (h.imp (·.2) (·.2))] at hm
    exact Covered.of_hole hp hm (.range (hha.pass hrda (Or.inl rfl)) (hhb.pass hrdb (Or.inr rfl)))
  rcases hra with hra | hra
  · rcases hrb.1 with hrb | hrb
    · exact Or.inl ⟨_, hm, .val (orderedRange_rel hra hrb)⟩
    · exact hhole (Or.inr hrb)
  · exact hhole (Or.inl hra)

/-- An end of a range nests no deeper than the range. -/
theorem p4_endOut_depth {n : Nat} {upper : Bool} {r : Value} {o : Outcome}
    (hr : Value.DepthLE n r) (h : endOut upper [r] = some o) : o.DepthLE n := by
  cases r with
  | range lo hi =>
    simp only [endOut, Option.some.injEq] at h
    subst h
    cases hr with
    | range ha hb => cases upper <;> assumption
  | _ => simp [endOut] at h

/-- `lower` and `upper` of a covered range, at a place that may have a `present` source. -/
theorem end_cov {w : World} {Ψ : Frame} {e x : Expr} {upper : Bool} {lo hi : Value}
    (hc : Covered w ⟨Ψ, e⟩ (.val (.range lo hi)))
    (hA : ∀ {M' : Memo} {os' : List Outcome} {o' : Outcome}, Gets M' [⟨Ψ, e⟩] os' →
      strict os' (endOut upper) = some o' → o'.DepthLE w.depthLimit →
      AStep w M' ⟨Ψ, x⟩ [⟨Ψ, e⟩] o')
    (hp : MayBePresent w ⟨Ψ, x⟩) (hfx : Place.Flows ⟨Ψ, x⟩ ⟨Ψ, e⟩) :
    Covered w ⟨Ψ, x⟩ (.val (if upper then hi else lo)) := by
  have hstep : ∀ r', MayOut w ⟨Ψ, e⟩ (.val r') → ∀ o', endOut upper [r'] = some o' →
      MayOut w ⟨Ψ, x⟩ o' ∧ MayRead' w ⟨Ψ, x⟩ ⟨Ψ, e⟩ := by
    intro r' hm o' ho'
    have hst : strict [.val r'] (endOut upper) = some o' := by
      simpa [strict, Outcome.IsVal, Outcome.value?] using ho'
    have hA' := hA (M' := memo1 ⟨Ψ, e⟩ (.val r')) (.cons (memo1_self _ _) .nil) hst
      (p4_endOut_depth (MayOut.depth hm) ho')
    exact ⟨MayOut.step hA' (memo1_hr hm _), MayRead'.step hA' (memo1_hr hm _) (by simp)⟩
  have hexact : ∀ r', MayOut w ⟨Ψ, e⟩ (.val r') → VRel w (.range lo hi) r' →
      Covered w ⟨Ψ, x⟩ (.val (if upper then hi else lo)) := by
    intro r' hm hvv
    have he : endOut upper [.range lo hi] = some (.val (if upper then hi else lo)) := by
      cases upper <;> rfl
    obtain ⟨o', ho', hor⟩ := endOut_sim (.cons hvv .nil) he
    exact Or.inl ⟨o', (hstep r' hm o' ho').1, hor⟩
  rcases hc with ⟨o', ho', hr⟩ | ⟨-, v, ts, he, hv, -⟩ | ⟨-, v, v', he, hm, hh⟩
  · cases hr with
    | val hvv => exact hexact _ ho' hvv
  · cases he
    simp [Value.asList?] at hv
  · cases he
    cases hh with
    | rel hvv => exact hexact _ hm hvv
    | list hv => simp [Value.asList?] at hv
    | @range _ _ lo' hi' hlo hhi =>
      have he : endOut upper [.range lo' hi'] = some (.val (if upper then hi' else lo')) := by
        cases upper <;> rfl
      obtain ⟨hm', hrd⟩ := hstep _ hm _ he
      cases upper
      · exact Covered.of_hole hp hm' (hlo.pass hrd hfx)
      · exact Covered.of_hole hp hm' (hhi.pass hrd hfx)

end QuerySimStepStrict

end Lemma.Ir
