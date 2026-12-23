module
public import Proofs.Machine.Value
public import Proofs.Machine.Roots
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.Top
public import Proofs.Machine.ScanCore
public import Proofs.Machine.RunPlace

/-! `sweep_place`, the run from a swept place and the places its value
gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem sweep_place_spec (named : NamedModel) {ctx : eval.context.Ctx}
    {c : Ctx} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {p : eval.outcome.Place} (hdet : Determinism c)
    (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) + E.length ≤
        W + named.size trail.named)
    (hid : ∀ es', RunDone c E es0 es' π0 → ∀ w, Memo.ofEntries es' π0 = some (.val w) →
      InstDefinedIn c w)
    (henv : AnswerEnv ctx heap c memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hswept : Swept c (Memo.ofEntries es0) π0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hkept : trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named) :
    eval.machine.sweep_place ctx heap memo trail p ⦃ r =>
      match r.1 with
      | .Err reason => Stopped W reason
      | .Ok out => ∃ es, RunDone c E es0 es π0 ∧ HeapExtends heap r.2.1 ∧
        r.2.1.cells.val.length + named.size trail.named ≤ heap.cells.val.length +
          named.size r.2.2.2.named + rates.entry * (es.length - es0.length) +
            (supSum c es - supSum c es0) + E.length ∧
        AnswerEnv ctx r.2.1 c r.2.2.1 es ∧
        KeptOk ctx.program.exprs.nodes.val r.2.1 trail.keep trail.reads r.2.2.2.reads es ∧
        TrailKept named trail r.2.2.2 ∧
        named.Inv ctx c r.2.1 (Memo.ofEntries es) r.2.2.2.named ∧
        ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) out.val ps ∧
          ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧
          ps.length ≤ heapRoom + Usize.max / 2 ∧
          ∀ π, π ∈ ps ↔ ∃ w, Memo.ofEntries es π0 = some (.val w) ∧ FoundBy c w π ⦄ := by
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  have hπE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0 := by
    obtain ⟨e, he, hep⟩ := hEL π0 (Swept.mono hle0 hswept)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨i, e, hi, hep⟩
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hmem : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2 := by
    intro D hD
    have space := henv.2.2.1.1.items
    have members : D.members.length ≤ c.prog.memberCount :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨D, hD, rfl⟩)
    omega
  unfold eval.machine.sweep_place
  obtain ⟨⟨res, heap1, memo1, trail1⟩, call, post⟩ := spec_imp_exists
    (run_place_on_spec named hdet hE hEall hDB hNum hHas valid hW trail hkey (by omega) henv hsub
      hp hπE hkept hninv)
  simp only [call, bind_ok, uncurry]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok u =>
  obtain ⟨es, hext, hlen, henv1, hdone, hkept1, htk, hinv1⟩ := post
  simp only at hext hlen henv1 hkept1 htk hinv1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hn : WfExprs ctx.program.exprs.nodes.val := henv1.2.1.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
  have hm : MemoRep c ctx.program.exprs.nodes.val heap1 memo1 es := henv1.2.2.2.2.2.1
  have hA : IsAnswer c es := henv1.2.2.2.2.2.2.1
  have hp1 : PlaceRep ctx.program.exprs.nodes.val heap1 p π0 := Lemma.Link.HeapSpec.heapExtends_place hext hp
  have hSes := supSum_le_of_ref hA hdone.2.2.1 valid.values
  have hnewle : es.length - es0.length ≤ E.length - es0.length := by
    have := entries_le hE hA hdone.2.2.1
    omega
  have hmul := Nat.mul_le_mul_left rates.entry hnewle
  have hsz := named.size_le hinv1
  have hWlen := hW.len
  obtain ⟨o, hoeq, ho⟩ := spec_imp_exists (value_of_place_spec hn hw hm hA.1 hp1)
  rw [hoeq]
  simp only [bind_ok]
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨es, hdone, hext, by omega, henv1, hkept1, htk, hinv1, [], by simp, List.nodup_nil,
      by simp, by simp, ?_⟩
    intro π
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨w, hw1, -⟩
    exact ho.2 rfl w hw1
  | some x =>
    obtain ⟨w, hw1, hvr⟩ := ho.1 x rfl
    obtain ⟨new, hnew⟩ := hdone.2.1
    have hsw : Swept c (Memo.ofEntries es) π0 := by
      refine Swept.mono ?_ hswept
      rw [hnew]
      exact ofEntries_le_append es0 new
    have hlesE := ofEntries_le_ref hdet hA hE hdone.2.2.1
    have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π := by
      intro π hπ
      exact hEL π (Swept.mono hlesE (swept_of_found hsw hw1 hπ))
    obtain ⟨⟨res2, heap2, ⟨⟩⟩, call2, post2⟩ := spec_imp_exists
      (swept_by_value_spec henv1.2.1 henv1.1 henv1.2.2.2.2.2.2.2.1 hmem hvr (hid es hdone w hw1))
    simp only [directReader, directReaderFor, directSweep, directWriter, directScan] at call2
    simp only [call2, bind_ok, uncurry]
    obtain ⟨hext2, hwf2, hcs2, psk, hndk, hfk, hlen2, hbig, hres⟩ := post2
    simp only at hext2 hwf2 hcs2 hlen2 hres
    have hpsk : psk.length ≤ E.length :=
      nodup_places_length_le hndk (fun π hπ => hfound π (hfk π hπ))
    cases res2 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨hres.1, ?_⟩
      have := hres.2
      omega
    | Ok out =>
      simp only [bind_ok, spec_ok]
      refine ⟨es, hdone, HeapSpec.heapExtends_trans hext hext2, by omega,
        stepEnv_extend henv1 hext2 hwf2 (memoRep_mono' hext2 hm) hA hcs2 henv1.doubled,
        keptOk_mono hext2 hkept1, htk, named.inv_mono hinv1 hext2 hwf2 (fun _ _ h => h),
        psk, hres.1, hndk, fun π hπ => hfound π (hfk π hπ), hbig, ?_⟩
      intro π
      constructor
      · intro h; exact ⟨w, hw1, hfk π h⟩
      · rintro ⟨w', hw', h⟩
        rw [hw1] at hw'
        simp only [Option.some.injEq, Outcome.val.injEq] at hw'
        subst hw'
        exact hres.2.1 π h

end Lemma.Machine
