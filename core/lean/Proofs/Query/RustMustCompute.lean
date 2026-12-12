module
public import Proofs.Query.RustMustFormSet
public import Proofs.Query.RustMustParts

/-! Part C10b of goal 5, run 2: **`Musts::compute`** (`machine.rs`): the rule of the form of a place
(`form_set`), joined with the sets of its strict parts (`strict_parts`, `union_of`): `mustRule`, or
the canonical place (not computed) of a place it needs, with those of the other member places of a
projection on `wanted`. The bound: `compB`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-- **The bound of `compute`** on the measure of the world. -/
noncomputable def compB (gE g : Nat → Nat) (D : Finset Place) (x : Expr) (n : Nat) : Nat :=
  (mF gE g D)^[x.strictParts.length] (formB gE g D x n) + x.strictParts.length

theorem grows_compB {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place)
    (x : Expr) : Grows (compB gE g D x) := by
  have hI := grows_iterate (grows_mF hgE hg D) x.strictParts.length
  have hf := grows_formB hgE hg D x
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold compB
    have := hI.1 (hf.1 hab)
    omega
  · unfold compB
    have := hI.2 (formB gE g D x n)
    have := hf.2 n
    omega

theorem unionUpTo_all (S : Place → Set Key) (Φ : Frame) (E : List Expr) :
    unionUpTo S Φ E E.length = {k | ∃ p ∈ E, k ∈ S ⟨Φ, p⟩} := by
  ext k
  simp only [unionUpTo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, -, e, he, hk⟩
    exact ⟨e, List.mem_of_getElem? he, hk⟩
  · rintro ⟨p, hp, hk⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨i, hi, _, List.getElem?_eq_getElem hi, hk⟩

/-- **`Musts::compute`** of a place whose needs are asked for: `mustRule` of the place, or the
canonical place (not computed) of a place it needs, with the others of a projection on `wanted`. -/
theorem compute_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hg : Grows g) (hc : WCtx nodes ctx w)
    (hR : RecallFSpec nodes w false g)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + 2 * compB gE g D π.expr (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.compute ms W heap p wanted ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧ MustsRep r.2.2.1 w A ps' ms ∧
      wl r.2.1 r.2.2.1 ps' T' ≤ compB gE g D π.expr (wl W heap ps T) ∧
      (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧ KSet r.2.2.1 s (mustRule w (mustSet w A) π)) ∧
      (∀ y, r.1 = .Err y → GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w π) y ∧
        ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧
          extra.length ≤ compB gE g D π.expr (wl W heap ps T) ∧ ∀ z ∈ extra, GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w π) z) ⦄ := by
  obtain ⟨Φ, x⟩ := π
  have hF := grows_mF hgE hg D
  have hf := grows_formB hgE hg D x
  have hroom' : wanted.val.length + 2 * compB gE g D x (wl W heap ps T) + 2 ≤ Usize.max := hroom
  have hBc : formB gE g D x (wl W heap ps T) ≤ compB gE g D x (wl W heap ps T) := by
    unfold compB
    have := le_iterate hF x.strictParts.length (formB gE g D x (wl W heap ps T))
    omega
  unfold eval.query.machine.Musts.compute
  refine spec_bind (form_set_spec hwe hgE hg hc hR hens hcan hM hms hp hAsk (by
    show _ + 2 * formB gE g D x (wl W heap ps T) + 2 ≤ _; omega)) ?_
  rintro ⟨r, W1, heap1, wanted1⟩ ⟨ps1, T1, hst1, hms1, hwl1, hok, herr⟩
  dsimp only at hst1 hms1 hwl1 hok herr
  cases r with
  | Err y =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_err', bind_ok]
    show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
    rw [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps1, T1, hst1, hms1, hwl1.trans hBc, (fun s h => by cases h),
      fun y' h => ?_⟩
    cases h
    obtain ⟨g1, ex, h1, h2, h3⟩ := herr y rfl
    exact ⟨g1, ex, h1, h2.trans hBc, h3⟩
  | Ok val =>
    obtain ⟨hw1, hval⟩ := hok val rfl
    subst hw1
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_ok', bind_ok]
    dsimp only
    obtain ⟨hΦ, hx⟩ := hp
    dsimp only at hΦ hx
    rw [hM.hctx]
    obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
      cases hx <;> exact ⟨_, by assumption⟩
    have hn' : ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
      rw [← hc.nodes]; exact hn
    rw [vec_index_ok hn', bind_ok]
    have hsr := strictIds_rep hx hn
    have hsl : (strictIds n).length = x.strictParts.length := hsr.length_eq
    refine spec_bind (strict_parts_spec n (by unfold compB at hroom'; omega)) ?_
    intro parts hparts
    have hcan1 : ∀ k, (canF gE D)^[k] (wl W1 heap1 ps1 T1) ≤
        (mF gE g D)^[k] (formB gE g D x (wl W heap ps T)) := fun k =>
      (iterate_le_of_le hF (canF_le_mF hgE D) k _).trans (iterate_mono hF k hwl1)
    refine spec_bind (union_of_spec (E := x.strictParts) hwe hgE hens hst1.state hms1
      (frameRep_mono (nodesMono_refl nodes) hst1.ext hΦ)
      (by simpa [alloc.vec.Vec.deref, hparts] using hsr)
      (fun T' h1 h2 e he => hAsk T' (hst1.tpre.trans h1) h2 _ (.strict he)) hcan
      (by have := hcan1 x.strictParts.length; unfold compB at hroom'; omega)) ?_
    rintro ⟨r1, W2, heap2⟩ ⟨ps2, T2, hst2, hms2, hwl2, hok2, herr2⟩
    dsimp only at hst2 hms2 hwl2 hok2 herr2
    have hwl2' : wl W2 heap2 ps2 T2 ≤ compB gE g D x (wl W heap ps T) := by
      have := hcan1 x.strictParts.length
      unfold compB
      omega
    have hst := hst1.trans hst2
    cases r1 with
    | Err y =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_err', bind_ok]
      show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
      rw [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps2, T2, hst, hms2, hwl2', (fun s h => by cases h), fun y' h => ?_⟩
      cases h
      refine ⟨getErr_imp (fun σ h => ?_) (herr2 y rfl), [], by simp, by simp, fun z hz => nomatch hz⟩
      obtain ⟨e, he, rfl⟩ := h
      exact .strict he
    | Ok val1 =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok val1 : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_ok', bind_ok]
      dsimp only
      have hcells : heap2.cells.val.length + ps2.length + 2 ≤ wl W2 heap2 ps2 T2 :=
        cells_le_wl W2 heap2 ps2 T2
      refine spec_bind (ks_union_spec (kSet_mono hst2.ext hval) (hok2 val1 rfl)
        (by omega)) ?_
      intro ks hks
      rw [spec_ok]
      refine ⟨ps2, T2, hst, hms2, hwl2', fun s h => ⟨rfl, ?_⟩, fun y h => by cases h⟩
      cases h
      unfold mustRule
      rw [← unionUpTo_all]
      exact hks

end Lemma.Link.QueryMust
