module
public import Proofs.Query.RustMustFormSetL
public import Proofs.Query.RustMustCompute

/-! Route B, layer 6 (rd-run-19): **`Musts::compute` in the ledger** (`compute_specL`): the rule of
the form of a place joined with the sets of its strict parts; no bound on the world, the places
added to `wanted` at most `nd π` (rd-run-23). -/

@[expose] public section

open Classical Lemma.Machine

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- A form error stops before strict parts. A strict error discards both
the completed form and the partial union. Only success builds the last union. -/
def ComputePath (ms : eval.query.machine.Musts) (W : eval.query.world.World)
    (h : eval.heap.Heap) (p : eval.outcome.Place) (wanted : alloc.vec.Vec eval.outcome.Place)
    (r : KeyAnswer) (V : eval.query.world.World) (hv : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) : Prop :=
  ∃ form X hx inst n, ms.form_set W h p wanted = ok (form,X,hx,more) ∧
    eval.cells.frame_instance h p.frame = ok inst ∧ W.ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
    FormPath ms W h wanted p.frame inst n form X hx more ∧
    match form with
    | .Err q => r = .Err q ∧ V = X ∧ hv = hx
    | .Ok own => more = wanted ∧ ∃ parts strict,
        StrictAt n parts ∧
        ms.union_of X hx p.frame parts.deref = ok (strict,V,hv) ∧
        UnionPath ms p.frame parts.deref X hx strict V hv ∧
        match strict with
        | .Err q => r = .Err q
        | .Ok s => ∃ out, eval.query.machine.KeySet.union own s = ok out ∧
            StoredKeys out ∧ r = .Ok out

/-- **`Musts::compute`** of a place whose needs are asked for: `mustRule` of the place, or the
canonical place (not computed) of a place it needs, with the others of a projection on `wanted`. -/
theorem compute_specL {Ask : List Key → Place → Prop}
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    (hheld : GivenHeld heap π) (hU : FormFrames nodes heap w π) (hK : π.expr.strictParts.length ≤ Usize.max)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + S Λ.P Λ.A Λ.N ≤ Usize.max) :
    eval.query.machine.Musts.compute ms W heap p wanted ⦃ r =>
      (wanted.val = [] → π.expr.strictParts.length ≤ 2^28 →
        ComputePath ms W heap p wanted r.1 r.2.1 r.2.2.1 r.2.2.2) ∧ ∃ ps' T',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧ MustsRep r.2.2.1 w A ps' ms ∧
      (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧ KSet r.2.2.1 s (mustRule w (mustSet w A) π) ∧
        ∃ a b, eval.query.machine.KeySet.union a b = ok s) ∧
      (∀ y, r.1 = .Err y → GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) y ∧
        ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧
          extra.length ≤ nd w π ∧ ∀ z ∈ extra, GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) z) ⦄ := by
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.machine.Musts.compute
  refine spec_bind (with_call (form_set_specL hwe hc hens hcan cache hM hms hp hAsk hheld hU hroom)) ?_
  rintro ⟨r, W1, heap1, wanted1⟩ ⟨form,inst,n,frame,hn,path,ps1, T1, hst1, hms1, hok, herr⟩
  dsimp only at hst1 hms1 hok herr
  have node : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
    rw [hM.hctx,← hc.nodes]
    exact hn
  cases r with
  | Err y =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_err', bind_ok]
    show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
    rw [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun empty _ => ⟨_,_,_,inst,n,form,frame,node,path empty,rfl,rfl,rfl⟩,ps1, T1, hst1, hms1, (fun s h => by cases h), fun y' h => ?_⟩
    cases h
    exact herr y rfl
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
    have hn' : ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
      rw [← hc.nodes]; exact hn
    rw [vec_index_ok hn', bind_ok]
    have hsr := strictIds_rep hx hn
    have hsl : (strictIds n).length = x.strictParts.length := hsr.length_eq
    refine spec_bind (with_call (strict_parts_spec n (by dsimp only at hK; omega))) ?_
    rintro parts ⟨made,hparts⟩
    have size : parts.val.length = x.strictParts.length := by
      rw [← hsl,← hparts,List.length_map]
    refine spec_bind (with_call (union_of_specL (E := x.strictParts) hwe hens cache hst1.stateL hms1
      (frameRep_mono (nodesMono_refl nodes) hst1.ext hΦ)
      (by simpa [alloc.vec.Vec.deref, hparts] using hsr)
      (fun T' h1 h2 e he => hAsk T' (hst1.tpre.trans h1) h2 _ (.strict he)) hcan)) ?_
    rintro ⟨r1, W2, heap2⟩ ⟨call,fold,ps2, T2, hst2, hms2, hok2, herr2⟩
    dsimp only at hst2 hms2 hok2 herr2
    have hst := hst1.trans hst2
    cases r1 with
    | Err y =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_err', bind_ok]
      show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
      rw [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun empty limit => ⟨_,_,_,inst,n,form,frame,node,path empty,rfl,parts,_,
        strictAt made (size.le.trans limit),call,fold,rfl⟩,ps2, T2, hst, hms2, (fun s h => by cases h), fun y' h => ?_⟩
      cases h
      refine ⟨getErr_imp (fun σ h => ?_) (herr2 y rfl), [], by simp, by simp, fun z hz => nomatch hz⟩
      obtain ⟨e, he, rfl⟩ := h
      exact .strict he
    | Ok val1 =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok val1 : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_ok', bind_ok]
      dsimp only
      obtain ⟨hcells, hR18⟩ := hst.stateL.small_le
      refine spec_bind (with_call (ks_union_spec (kSet_mono hst2.ext hval) (hok2 val1 rfl)
        (by omega))) ?_
      rintro ks ⟨joined,hks⟩
      rw [spec_ok]
      refine ⟨fun empty limit => ⟨_,_,_,inst,n,form,frame,node,path empty,rfl,parts,_,
        strictAt made (size.le.trans limit),call,fold,ks,joined,
        unionKeys hst.stateL.ok.h64 joined (keySetRoom hks (mustHeap hst.stateL)),rfl⟩,
        ps2, T2, hst, hms2, fun s h => ⟨rfl, ?_⟩, fun y h => by cases h⟩
      cases h
      refine ⟨?_,val,val1,joined⟩
      unfold mustRule
      rw [← unionUpTo_all]
      exact hks

end Lemma.Link.QueryMust
