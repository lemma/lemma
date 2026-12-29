module
public import Proofs.Machine.Extend
public import Proofs.Unbounded.Total
public import Proofs.Unbounded.TotalPlaced

/-! The run of `total` for every place of the request, with the stop for the indices said of what
the run holds (`FoundTotal`) and not of the work of an answer: the loop of `run_total` over the
queue, `run_total`, `total` on a heap of the context, and `total` of the Rust on an admitted
request (`total_found`).

The proofs are those of `Lemma.Machine.run_placed_loop_spec`, `Lemma.Machine.run_total_spec` and
`Lemma.Machine.total_from`. Where those bound the figure of a check by the work, these keep the
figure: the cells of the heap of the call at `start_room`, and the places of the queue at the check
of its length. No statement of this file has a premise on the work of an answer in order to
return; the work `W` bounds the counts of the loop from above and is in no stop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

/-- What a run of `total` from a later heap has found, a run from an earlier heap has found. -/
theorem FoundTotal.from {c : Ctx} {E : List Entry} {start later : eval.heap.Heap}
    {reason : eval.storage.Stop} (ext : HeapExtends start later)
    (found : FoundTotal c E later reason) : FoundTotal c E start reason := by
  rcases found with found | found
  · exact Or.inl (Found.from ext found)
  · exact Or.inr found

/-- The loop of `run_total` over the queue, as `Lemma.Machine.run_placed_loop_spec` has it, with
the stop for the indices said of what the run holds (`FoundTotal`): the check of the length of the
queue gives the places of the queue, each a place of the answer `E`. -/
theorem run_placed_loop_found (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {base : Nat} {psR : List Place}
    (hroots : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : base + c.requestPaths + rates.entry * E.length + rates.supplied +
      rates.push * E.length + 6 * E.length + 2 * (E.length * E.length) + psR.length ≤ W)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (queue : alloc.vec.Vec eval.outcome.Place)
    (trail : eval.machine.Trail) (processed : eval.table.KeyTable) (head : Usize)
    (hinv : PlacedInv named ctx c E heap0 base psR rates
      (heap, memo, queue, trail, processed, head))
    {M : Type} {ops : eval.machine.TotalHost M} (model : QueueModelFound ops c E heap0 W)
    (host : M) (live : model.live host) :
    eval.machine.run_total_loop ops ctx.program ctx.annotations ctx.tables ctx.request heap memo
        queue host trail processed head ⦃ r =>
      match r.1 with
      | .Err s => model.blocked s
      | .Ok final => model.live final ∧ PlacedPost ctx c E heap0 base rates r.2 ⦄ := by
  unfold eval.machine.run_total_loop
  set Q : Nat := psR.length + E.length * E.length with hQ
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      M × eval.machine.Trail × eval.table.KeyTable × Usize) =>
      (E.length - q.2.2.2.2.2.1.entries.val.length) * (Q + 1) + (Q - q.2.2.2.2.2.2.val))
    (inv := fun st => model.live st.2.2.2.1 ∧ PlacedInv named ctx c E heap0 base psR rates
      (st.1, st.2.1, st.2.2.1, st.2.2.2.2))
  · rintro ⟨heap, memo, queue, host, trail, processed, head⟩ ⟨active,hinv'⟩
    obtain ⟨hh, es, qL, pL, eL, hext, hgrow, heLnd, heLE, heLO, henv, hkept, hsub, hcl, hq, hp,
      hpnd, hpl, hpE, hprev, hclos, hroot, hqlen, hplh, hkeep, hkey, hninv⟩ := hinv'
    simp only at hh hext hgrow henv hkept hsub hcl hq hp hprev hqlen hplh hkeep hkey hninv ⊢
    unfold eval.machine.run_total_loop.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    simp only [hctx]
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
    have hqL : qL.length = queue.val.length := (List.Forall₂.length_eq hq).symm
    have hpL : pL.length = processed.entries.val.length := (placesHeld_length hp).symm
    have hpl_le : pL.length ≤ E.length := by
      refine nodup_places_length_le hpnd (fun π hπ => ?_)
      obtain ⟨e, he, hep⟩ := (hpE π hπ).1
      obtain ⟨e', he', hp'⟩ := hsub e he
      exact ⟨e', he', hp'.trans hep⟩
    have hesE := entries_le hE hA hsub
    have hSes := supSum_le_of_ref hA hsub valid.values
    have hmul : pL.length * E.length ≤ E.length * E.length := Nat.mul_le_mul_right _ hpl_le
    have heLl : eL.length ≤ E.length := nodup_places_length_le heLnd heLE
    have hQle : queue.val.length ≤ Q := by omega
    by_cases hlt : head < alloc.vec.Vec.len queue
    · have hhq : head.val < queue.val.length := by simpa using hlt
      simp only [show ¬ head ≥ alloc.vec.Vec.len queue from not_le.mpr hlt, ite_false]
      obtain ⟨r1, hr1, hpost1⟩ := room_len_spec queue
      rw [hr1]
      cases r1 with
      | Err s1 =>
        have hle := ofEntries_le_ref hdet hA hE hsub
        have inE : ∀ π ∈ qL, ∃ e ∈ E, e.place = π := fun π hπ =>
          hEP π ((hpl π hπ).mono (fun π o h => hle π o h))
        have hlong : heapRoom < qL.length := by rw [hqL]; exact hpost1.2
        have hst : FoundTotal c E heap0 s1 := Or.inr ⟨hpost1.1, qL, inE, hlong⟩
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using model.limit hst
      | Ok u1 =>
      have hqroom : queue.val.length ≤ heapRoom := hpost1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨p, hp0⟩
      step as ⟨head1, hh1⟩
      obtain ⟨π, hπ⟩ : ∃ π, qL[head.val]? = some π :=
        ⟨qL[head.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have hprep : PlaceRep ctx.program.exprs.nodes.val heap p π := by
        have h1 := (List.forall₂_iff_get.mp hq).2 head.val hhq (by omega)
        obtain ⟨_, h3⟩ := List.getElem?_eq_some_iff.mp hπ
        simp only [List.get_eq_getElem] at h1
        rw [hp0, ← h3]
        exact h1
      have hπq : π ∈ qL := List.mem_of_getElem? hπ
      have hπP : PlacedIn c es π := hpl π hπq
      have hle := ofEntries_le_ref hdet hA hE hsub
      have hroomP : π ∉ pL → pL.length + 2 ≤ Usize.max := by
        intro _
        omega
      obtain ⟨rs, hrs, hrt⟩ := hp
      obtain ⟨⟨b, processed1⟩, inserted, hins⟩ := spec_imp_exists
        (places_insert_spec hn hw processed hrs hrt hprep hroomP)
      obtain ⟨⟨marked,mid,updated⟩,write,afterMark⟩ := spec_imp_exists
        (model.mark active (by rw [← hpL]; exact hpl_le) inserted)
      simp only [write, bind_ok, uncurry]
      cases marked with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using afterMark
      | Ok added =>
      obtain ⟨ready,same,eq⟩ := afterMark
      simp only at ready same eq
      subst added updated
      simp only [bind_ok]
      rcases hins with ⟨rfl, hnot, hkt1, hsa⟩ | ⟨rfl, hmem, rfl⟩
      swap
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hA1 : head1.val ≤ queue.val.length := by omega
        refine ⟨ready,⟨hA1, es, qL, pL, eL, hext, hgrow, heLnd, heLE, heLO, henv, hkept, hsub, hcl, hq,
          ⟨rs, hrs, hrt⟩, hpnd, hpl, hpE, ?_, hclos, hroot, hqlen, by dsimp only; omega, hkeep,
          hkey, hninv⟩,
          Nat.add_lt_add_left (by omega) _⟩
        intro k π' hk hk'
        simp only at hk
        by_cases hkh : k = head.val
        · subst hkh; rw [hπ] at hk'; cases hk'; exact hmem
        · exact hprev k π' (by omega) hk'
      · simp only [↓reduceIte]
        have remaining := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesE)
        rw [Nat.mul_add] at remaining
        have hπE : ∃ e ∈ E, e.place = π := hEP π (hπP.mono (fun π o h => hle π o h))
        have hpl1 : (pL ++ [π]).length ≤ E.length := by
          refine nodup_places_length_le
            (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨e, he, hep⟩ := (hpE x hx).1
              obtain ⟨e', he', hp'⟩ := hsub e he
              exact ⟨e', he', hp'.trans hep⟩
            · simp only [List.mem_singleton] at hx; subst hx
              exact hπE
        simp only [List.length_append, List.length_singleton] at hpl1
        have hmul1 : (pL.length + 1) * E.length = pL.length * E.length + E.length :=
          Nat.succ_mul _ _
        have hmul2 : (pL.length + 1) * (2 * E.length) =
            pL.length * (2 * E.length) + 2 * E.length := Nat.succ_mul _ _
        have hmul3 : (pL.length + 1) * E.length ≤ E.length * E.length :=
          Nat.mul_le_mul_right _ hpl1
        have hmul4 : (pL.length + 1) * (2 * E.length) ≤ 2 * (E.length * E.length) := by
          rw [Nat.mul_left_comm]
          exact Nat.mul_le_mul_left 2 hmul3
        have hbud' : heap.cells.val.length + c.requestPaths +
            rates.entry * (E.length - es.length) + rates.push * E.length +
            (rates.supplied - supSum c es) + 5 * E.length ≤ W + named.size trail.named := by
          omega
        obtain ⟨⟨res, heap1, memo1, trail1⟩, call, post⟩ := spec_imp_exists
          (placed_from_found named hdet hE hEall hEP hDB hNum hHas valid hW trail hkey hkeep hbud'
            hTF henv hsub hcl hπP hkept hprep hninv model.toTotalModelFound hext mid ready)
        simp only [call, bind_ok, uncurry]
        cases res with
        | Err s =>
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using post
        | Ok pair =>
        obtain ⟨found,visited⟩ := pair
        obtain ⟨current,es', ⟨new, hnew⟩, hext1, ⟨el, helnd, helE, helO, hlen1⟩, henv1, hkept1, htk,
          hinv1, hsub1, hcl1, hhas1, hop1, ps, hps1, hnd, hpsE1, hpsbig, hiff⟩ := post
        simp only at hext1 hlen1 henv1 hkept1 htk hinv1 hps1
        simp only [bind_ok]
        have hw1 : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
        have hfl : ps.length ≤ E.length := nodup_places_length_le hnd hpsE1
        have hfl' : found.val.length = ps.length := (List.Forall₂.length_eq hps1)
        have hrs1 : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) (rs ++ [p])
            (pL ++ [π]) :=
          List.rel_append (placesMono hext1 hrs)
            (List.Forall₂.cons (Lemma.Link.HeapSpec.heapExtends_place hext1 hprep) List.Forall₂.nil)
        obtain ⟨writer,slot,beginQueue,next,stop⟩ := model.enqueue current (bound := Q) (by omega)
        obtain ⟨⟨queued,queue1,final⟩,push,afterPush⟩ := spec_imp_exists
          (run_total_inner_spec hn hw1 queue found processed1 hrs1 hkt1 hps1 (by omega)
            writer visited beginQueue (by omega))
        rw [slot] at push
        simp only [push,uncurry,bind_ok]
        cases queued with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using stop reason afterPush
        | Ok _ =>
        obtain ⟨alive,add,aL,hq1,hadd,hal,hasub,hacl⟩ := afterPush
        simp only [bind_ok,spec_ok]
        have hA' : IsAnswer c es' := henv1.2.2.2.2.2.2.1
        have hesl : es.length ≤ es'.length := by rw [hnew]; simp
        have charged := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesl)
        rw [Nat.mul_add] at charged
        have hSS : supSum c es ≤ supSum c es' := supSum_ext ⟨new, hnew⟩
        have hdisj : ∀ x ∈ eL, ∀ y ∈ el, x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          obtain ⟨π1, hπ1, h1⟩ := heLO x hx
          have := elemOf_inj h1 (helO x hy)
          subst this
          exact hnot hπ1
        have heL1nd : (eL ++ el).Nodup := List.nodup_append.mpr ⟨heLnd, helnd, hdisj⟩
        have hqq : queue1.val.length = queue.val.length + aL.length := by
          rw [hq1, List.length_append, List.Forall₂.length_eq hadd]
        have hpr1 : processed1.entries.val.length = processed.entries.val.length + 1 := by
          rw [tableHolds_length hkt1, tableHolds_length hrt]; simp
        have hhd1 : head1.val = head.val + 1 := hh1
        have hhasE : ∀ x, HasEntry es x → HasEntry es' x := by
          rintro x ⟨e, he, hep⟩
          exact ⟨e, by rw [hnew]; exact List.mem_append_left _ he, hep⟩
        refine ⟨next final alive,⟨?_, es', qL ++ aL, pL ++ [π], eL ++ el, HeapSpec.heapExtends_trans hext hext1, ?_,
          heL1nd, ?_, ?_, henv1, hkept1, hsub1, hcl1, ?_, ⟨rs ++ [p], hrs1, hkt1⟩, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, htk.1.trans hkeep, by rw [htk.2.1]; exact hkey, hinv1⟩, ?_⟩
        · dsimp only; omega
        · dsimp only; simp only [List.length_append, List.length_singleton]; rw [hmul2]; omega
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact heLE x hx
          · exact helE x hx
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨π1, hπ1, h1⟩ := heLO x hx
            exact ⟨π1, List.mem_append_left _ hπ1, h1⟩
          · exact ⟨π, List.mem_append_right _ (List.mem_singleton_self π), helO x hx⟩
        · rw [hq1]
          exact List.rel_append (placesMono hext1 hq) hadd
        · exact List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnot (h ▸ hx)⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rw [hnew]; exact (hpl x hx).append
          · have hπ' : PlacedIn c es' π := by rw [hnew]; exact hπP.append
            exact placedIn_of_step hπ' hhas1 (hiff.sound x (hasub x hx))
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨h1, h2, h3⟩ := hpE x hx
            exact ⟨hhasE x h1, fun l b hb => hhasE _ (h2 l b hb), List.mem_append_left _ h3⟩
          · simp only [List.mem_singleton] at hx; subst hx
            exact ⟨hhas1, hop1, List.mem_append_left _ hπq⟩
        · intro k x hk hkx
          simp only at hk
          have hkl : k < qL.length := by omega
          rw [List.getElem?_append_left hkl] at hkx
          by_cases hkh : k = head.val
          · subst hkh; rw [hπ] at hkx; cases hkx; exact List.mem_append_right _ (by simp)
          · exact List.mem_append_left _ (hprev k x (by omega) hkx)
        · intro x hx x' hstep
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨h1, h2, -⟩ := hpE x hx
            rw [hnew] at hstep ⊢
            exact ((hclos x hx x' (PlacedStep.antimono hA h1 h2 hstep)).append new).enlarge
              (fun _ m => List.mem_append_left _ m)
          · simp only [List.mem_singleton] at hx; subst hx
            refine (hiff.cover x' hstep).enlarge ?_
            intro y hy
            rcases hacl y hy with h | h
            · exact List.mem_append_right _ h
            · rcases List.mem_append.mp h with h | h
              · exact List.mem_append_left _ (hpE y h).2.2
              · simp only [List.mem_singleton] at h; subst h
                exact List.mem_append_left _ hπq
        · intro x hx; exact List.mem_append_left _ (hroot x hx)
        · simp only [List.length_append, List.length_singleton]; rw [hqq, hmul1]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · have hmeq : (E.length - processed.entries.val.length) * (Q + 1) =
              (E.length - processed1.entries.val.length) * (Q + 1) + (Q + 1) := by
            have : E.length - processed.entries.val.length =
                (E.length - processed1.entries.val.length) + 1 := by
              omega
            rw [this, Nat.succ_mul]
          omega
    · have hhq : queue.val.length ≤ head.val := by simpa using hlt
      simp only [show head ≥ alloc.vec.Vec.len queue from le_of_not_gt hlt, ite_true, spec_ok]
      have hdone : ∀ π ∈ qL, π ∈ pL := by
        intro π hπ
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hπ
        have hkl : k < qL.length := (List.getElem?_eq_some_iff.mp hk).1
        exact hprev k π (by omega) hk
      have hall : ∀ π, PlacedIn c es π → π ∈ qL := by
        intro π hπ
        refine placed_least hA (S := fun x => x ∈ qL) (fun x hx => hroot x (hroots x hx)) ?_ ?_ hπ
        · intro x x' hx _ hst
          exact sweep_closed hA (fun y hy => hclos y (hdone y hy)) hx hst
        · intro x ts t e Φ hx _ _ _
          exact (hpE x (hdone x hx)).1
      refine ⟨active, es, hext, ?_, henv, hsub, hcl, fun π hπ => ?_⟩
      · have h1 := named.size_le hninv
        have h2 : pL.length * (2 * E.length) ≤ 2 * (E.length * E.length) := by
          rw [Nat.mul_left_comm]
          exact Nat.mul_le_mul_left 2 hmul
        dsimp only
        omega
      exact (hpE π (hdone π (hall π hπ))).1
  · exact ⟨live,hinv⟩

/-- `run_total`, as `Lemma.Machine.run_total_spec` has it, with the stop for the indices said of
what the run holds (`FoundTotal`). -/
theorem run_total_found (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c memo0 [])
    {roots : alloc.vec.Vec eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + c.requestPaths + rates.entry * E.length + rates.supplied +
      rates.push * E.length + 6 * E.length + 2 * (E.length * E.length) + psR.length ≤ W)
    {M : Type} {ops : eval.machine.TotalHost M} (model : QueueModelFound ops c E heap0 W)
    (host : M) (live : model.live host) :
    eval.machine.run_total ops ctx heap0 memo0 roots host ⦃ r =>
      match r.1 with
      | .Err s => model.blocked s
      | .Ok final => model.live final ∧ PlacedPost ctx c E heap0 heap0.cells.val.length rates r.2 ⦄ := by
  unfold eval.machine.run_total
  have hml : memo0.entries.val.length = 0 := by
    have := List.Forall₂.length_eq henv0.2.2.2.2.2.1.1
    simpa using this
  step as ⟨b, hb⟩
  have hbt : b = true := by
    rw [hb]
    simpa [alloc.vec.Vec.is_empty] using hml
  subst hbt
  simp only [massert_True, bind_ok]
  step with trail_new_spec named henv0.1 (Memo.ofEntries []) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  obtain ⟨kt,empty,hkt0⟩ := spec_imp_exists tableHolds_new
  obtain ⟨⟨result,next⟩,call,post⟩ := spec_imp_exists (model.start live empty)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok table =>
  obtain ⟨ready,rfl⟩ := post
  simp only [bind_ok]
  refine run_placed_loop_found named (ctx := ctx) hdet hE hEall hEP hDB hNum hHas valid hW hTF
    (heap0 := heap0) (base := heap0.cells.val.length) (psR := psR) hrootsC hbud heap0 memo0 roots
    trail table 0#usize ?_ model next ready
  refine ⟨by simp, [], psR, [], [], HeapSpec.heapExtends_refl _, by dsimp only; omega,
    List.nodup_nil, by simp, by simp, henv0, by rw [hreads]; simp [KeptRep, alloc.vec.Vec.new],
    by simp, fun i e h => by simp at h, hroots,
    ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_, by simp, by simp, by simp,
    fun π h => h, ?_, by simp, hkeep, hkey, hninv⟩
  · intro π hπ; exact PlacedIn.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hroots; simp [this]

/-- `total` from any heap of the context whose cells are small, as `Lemma.Machine.total_from` has
it, with the stop said of what the run holds (`FoundTotal`): the cells of the heap of the call at
`start_room`, or a check of the run for every place of the request. -/
theorem total_from_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hcs : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E) :
    ∃ r heap', eval.total ctx heap = ok (r, heap') ∧
      match r with
      | .Err s => FoundTotal c E heap s
      | .Ok memo => ∃ es, HeapExtends heap heap' ∧ AnswerEnv ctx heap' c memo es ∧
          TotalLaw c es := by
  have hall := hE.placedIn
  have hDB := Lemma.F1.f1_dimBounded_answer hset hE.1 hall
  have hNum := numsFit_answer hset hE.1 hall
  have hHas := placesInProgram_answer hset hE.1 hall
  have valid := ratesOf_valid (hdet c) hE.1
  unfold eval.total
  obtain ⟨r0, hr0, hpost0⟩ := start_room_spec hrep hrepr
  rw [hr0]
  cases r0 with
  | Err s =>
    have found : FoundTotal c E heap s := Or.inl (Found.cells hpost0.1 hpost0.2)
    exact ⟨.Err s, heap, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], found⟩
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, ⟨D, hD, order⟩, hiff⟩ :=
      start_roots_ordered hrep hwf hcs hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have hroots : psR.length ≤ rootMembers c := by
      simp [rootMembers, hD, order, memberPlaces]
    have hw0 := machineWork_total c E (cells := rootMembers c + 1) (by omega) hroots
    have hbud : heap1.cells.val.length + c.requestPaths + (ratesOf c E).entry * E.length +
        (ratesOf c E).supplied + (ratesOf c E).push * E.length + 6 * E.length +
        2 * (E.length * E.length) + psR.length ≤ heap.cells.val.length + machineWork c E := by
      omega
    obtain ⟨⟨result, h2, m2⟩, call, post⟩ := spec_imp_exists
      (run_total_found (rustNamed hS hC) (hdet c) hE.1 hall hE.cover hDB hNum hHas valid
        ((machineWork_for c E).mono (Nat.le_add_left _ _)) (instDefined_placed hset) henv0
        (roots := roots) (psR := psR)
        hpsR (fun π h => (hiff π).mpr h)
        (fun π h => (hiff π).mp h) hbud (directTotalFound c E heap1 _) () trivial)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrp,
      MemoSpec.memo_capacity_eq, hm0, call, uncurry]
    cases result with
    | Err reason =>
      have found : FoundTotal c E heap reason := FoundTotal.from hext post
      exact ⟨.Err reason, h2, by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], found⟩
    | Ok v =>
      obtain ⟨es, hext2, -, henv, -, hcl, hcover⟩ := post.2
      exact ⟨.Ok m2, h2, by simp, es, HeapSpec.heapExtends_trans hext hext2, henv,
        totalLaw_of_cover henv.2.2.2.2.2.2.1 hcl hcover⟩

/-- A stop of `total` of the Rust names what the run holds: the cells of its heap, the entries of
its memo, the rows of a list of its memo, the places that a rule reads with the cost of the value
that the request supplies there, or a vector of places of the answer (`FoundTotal`). The answer `T`
is named for its places only: no work of `T` is compared. -/
theorem total_found {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true) :
    ∃ T, TotalLaw c T ∧ ∀ reason out, eval.total ctx heap = ok (.Err reason, out) →
      FoundTotal c T heap reason := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have fits := admitted_fits planRep planned hc
  obtain ⟨T, law⟩ := setup.structural.total
  refine ⟨T, law, fun reason out run => ?_⟩
  obtain ⟨r, heap', call, post⟩ := total_from_found stepRefines stepCursor_proof determinism
    rep wf small fits hd setup law
  rw [call] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact post

end Lemma.Unbounded
