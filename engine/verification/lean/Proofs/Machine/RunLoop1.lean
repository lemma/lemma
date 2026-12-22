module
public import Proofs.Machine.SweepPlace
public import Proofs.Machine.RunLoop0
public import Proofs.Machine.TrailNew

/-! The loop of `run` over the queue of swept places, and `run` with the sweep. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem run_loop1_inner_spec (queue found : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hk : k.val ≤ found.val.length)
    (hcap : queue.val.length + (found.val.length - k.val) ≤ Usize.max) :
    eval.machine.run_loop0_loop0 queue found k ⦃ r => r.val = queue.val ++ found.val.drop k.val ⦄ := by
  unfold eval.machine.run_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧
      q.1.val.length + (found.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ found.val.drop q.2.val = queue.val ++ found.val.drop k.val)
  · rintro ⟨a, j⟩ ⟨hj, ha, hea⟩
    simp only at hj ha hea ⊢
    unfold eval.machine.run_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len found
    · have hj' : j.val < found.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨p, hp⟩
      step with alloc.vec.Vec.push_spec a p (by omega) as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      have hdrop : found.val.drop j.val = p :: found.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj', hp]
      have hl1 : a1.val.length = a.val.length + 1 := by rw [ha1]; simp
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [← hea, hdrop, ha1, hj1]
      simp
    · have hj' : found.val.length ≤ j.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      have hjn : j.val = found.val.length := by omega
      rw [hjn] at hea
      simpa using hea
  · exact ⟨hk, hcap, rfl⟩

/-- A table of keys holds the keys of places that stand for the places `pL` of the Lean, in order. -/
def PlacesHeld (nodes : List ir.program.Node) (heap : eval.heap.Heap) (t : eval.table.KeyTable)
    (pL : List Place) : Prop :=
  ∃ rs : List eval.outcome.Place, List.Forall₂ (PlaceRep nodes heap) rs pL ∧
    TableHolds t (rs.map placeKey)

theorem placesHeld_length {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {t : eval.table.KeyTable} {pL : List Place} (h : PlacesHeld nodes heap t pL) :
    t.entries.val.length = pL.length := by
  obtain ⟨rs, hrs, ht⟩ := h
  rw [tableHolds_length ht, List.length_map]
  exact List.Forall₂.length_eq hrs

/-- The state of the loop over the queue: the cells are within `base`, the paths found, the entries
and the places that the swept values gave. -/
def Loop1Inv (named : NamedModel) (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry)
    (heap0 : eval.heap.Heap) (base : Nat) (psR : List Place) (rates : RunRates)
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.machine.Trail × eval.table.KeyTable × Usize) : Prop :=
  st.2.2.2.2.2.val ≤ st.2.2.1.val.length ∧
  ∃ (es : List Entry) (qL pL : List Place), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length ≤ base + named.size st.2.2.2.1.named + rates.entry * es.length +
      supSum c es + pL.length * E.length ∧
    AnswerEnv ctx st.1 c st.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    ClaimedSwept c es ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val st.1) st.2.2.1.val qL ∧
    PlacesHeld ctx.program.exprs.nodes.val st.1 st.2.2.2.2.1 pL ∧
    pL.Nodup ∧ (∀ π ∈ qL, Swept c (Memo.ofEntries es) π) ∧
    (∀ π ∈ pL, HasEntry es π ∧ π ∈ qL) ∧
    (∀ (k : Nat) (π : Place), k < st.2.2.2.2.2.val → qL[k]? = some π → π ∈ pL) ∧
    (∀ π ∈ pL, ∀ w, Memo.ofEntries es π = some (.val w) → ∀ π', FoundBy c w π' → π' ∈ qL) ∧
    (∀ π ∈ psR, π ∈ qL) ∧ st.2.2.1.val.length ≤ psR.length + pL.length * E.length ∧
    pL.length ≤ st.2.2.2.2.2.val ∧
    st.2.2.2.1.keep = false ∧ st.2.2.2.1.key.val = c.prog.maxKey ∧
    named.Inv ctx c st.1 (Memo.ofEntries es) st.2.2.2.1.named

/-- What the loop over the queue ends with. -/
def Loop1Post (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry)
    (heap0 : eval.heap.Heap) (r : eval.heap.Heap × eval.outcome.Memo) : Prop :=
  ∃ es : List Entry, HeapExtends heap0 r.1 ∧
    AnswerEnv ctx r.1 c r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedSwept c es ∧
    ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π

theorem run_loop1_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {base : Nat} {psR : List Place}
    (hroots : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : base + c.requestPaths + rates.entry * E.length + rates.supplied +
      rates.push * E.length + E.length + E.length * E.length + psR.length ≤ W)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (queue : alloc.vec.Vec eval.outcome.Place)
    (trail : eval.machine.Trail) (processed : eval.table.KeyTable) (head : Usize)
    (hinv : Loop1Inv named ctx c E heap0 base psR rates
      (heap, memo, queue, trail, processed, head)) :
    eval.machine.run_loop0 ctx.program ctx.annotations ctx.tables ctx.request heap memo queue
        trail processed head ⦃ r =>
      match r.1 with
      | .Err s => Stopped W s
      | .Ok _ => Loop1Post ctx c E heap0 r.2 ⦄ := by
  unfold eval.machine.run_loop0
  set Q : Nat := psR.length + E.length * E.length with hQ
  have hword : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.machine.Trail × eval.table.KeyTable × Usize) =>
      (E.length - q.2.2.2.2.1.entries.val.length) * (Q + 1) + (Q - q.2.2.2.2.2.val))
    (inv := fun st => Loop1Inv named ctx c E heap0 base psR rates st)
  · rintro ⟨heap, memo, queue, trail, processed, head⟩ hinv'
    obtain ⟨hh, es, qL, pL, hext, hgrow, henv, hsub, hcl, hq, hp, hpnd, hsw, hpE, hprev, hclos,
      hroot, hqlen, hplh, hkeep, hkey, hninv⟩ := hinv'
    simp only at hh hext hgrow henv hsub hcl hq hp hprev hqlen hplh hkeep hkey hninv ⊢
    unfold eval.machine.run_loop0.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    simp only [hctx]
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
    have hqL : qL.length = queue.val.length := (List.Forall₂.length_eq hq).symm
    have hpL : pL.length = processed.entries.val.length := (placesHeld_length hp).symm
    have hlesE := ofEntries_le_ref hdet hA hE hsub
    have hpl_le : pL.length ≤ E.length := by
      refine nodup_places_length_le hpnd (fun π hπ => ?_)
      exact hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2))
    have hesE := entries_le hE hA hsub
    have hSes := supSum_le_of_ref hA hsub valid.values
    have hmul : pL.length * E.length ≤ E.length * E.length := Nat.mul_le_mul_right _ hpl_le
    have hQle : queue.val.length ≤ Q := by omega
    by_cases hlt : head < alloc.vec.Vec.len queue
    · have hhq : head.val < queue.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      obtain ⟨r1, hr1, hpost1⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len queue))
      have hqv : (alloc.vec.Vec.len queue).val = queue.val.length := by simp
      rw [hr1]
      cases r1 with
      | Err s1 =>
        have hst : Stopped W s1 := ⟨hpost1.1, by have := hpost1.2; omega⟩
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using hst
      | Ok u1 =>
      have hqroom : queue.val.length ≤ heapRoom := by
        have h : (alloc.vec.Vec.len queue).val ≤ heapRoom := hpost1
        omega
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
      have hroomP : π ∉ pL → pL.length + 2 ≤ Usize.max := by
        intro _
        omega
      obtain ⟨rs, hrs, hrt⟩ := hp
      step with places_insert_spec hn hw processed hrs hrt hprep hroomP as ⟨b, processed1, hins⟩
      rcases hins with ⟨rfl, hnot, hkt1, hsa⟩ | ⟨rfl, hmem, rfl⟩
      swap
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hA1 : head1.val ≤ queue.val.length := by omega
        refine ⟨⟨hA1, es, qL, pL, hext, hgrow, henv, hsub, hcl, hq, ⟨rs, hrs, hrt⟩, hpnd, hsw, hpE, ?_,
          hclos, hroot, hqlen, by dsimp only; omega, hkeep, hkey, hninv⟩,
          Nat.add_lt_add_left (by omega) _⟩
        intro k π' hk hk'
        simp only at hk
        by_cases hkh : k = head.val
        · subst hkh; rw [hπ] at hk'; cases hk'; exact hmem
        · exact hprev k π' (by omega) hk'
      · simp only [↓reduceIte]
        have hswept : Swept c (Memo.ofEntries es) π := hsw π hπq
        have remaining := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesE)
        rw [Nat.mul_add] at remaining
        have hpl1 : (pL ++ [π]).length ≤ E.length := by
          refine nodup_places_length_le
            (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hEL x (Swept.mono hlesE (hsw x (hpE x hx).2))
            · simp only [List.mem_singleton] at hx; subst hx
              exact hEL x (Swept.mono hlesE hswept)
        simp only [List.length_append, List.length_singleton] at hpl1
        have hmul1 : (pL.length + 1) * E.length = pL.length * E.length + E.length := Nat.succ_mul _ _
        have hmul2 : (pL.length + 1) * E.length ≤ E.length * E.length :=
          Nat.mul_le_mul_right _ hpl1
        have hbud' : heap.cells.val.length + c.requestPaths +
            rates.entry * (E.length - es.length) + rates.push * E.length +
            (rates.supplied - supSum c es) + E.length ≤ W + named.size trail.named := by omega
        have hidd : ∀ es', RunDone c E es es' π → ∀ w, Memo.ofEntries es' π = some (.val w) →
            InstDefinedIn c w := by
          intro es' hd w hw'
          obtain ⟨e, he, hep, heo⟩ := Lemma.Link.Lists.kd_ofEntries_exists hw'
          exact hTF es' hd.1 (claimedSwept_extend hswept hcl hd) e he w heo
        obtain ⟨⟨res, heap1, memo1, trail1⟩, call, post⟩ := spec_imp_exists
          (sweep_place_spec named hdet hE hEall hEL hDB hNum hHas valid hW trail hkey hbud' hidd
            henv hsub hswept hprep (fun h => by rw [hkeep] at h; cases h) hninv)
        simp only [call, bind_ok, uncurry]
        cases res with
        | Err s =>
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using post
        | Ok found =>
        obtain ⟨es', hdone, hext1, hlen1, henv1, -, htk, hinv1, ps, hps, hnd, hpsE, hbig, hiff⟩ :=
          post
        simp only at hext1 hlen1 henv1 htk hinv1 hps
        simp only [bind_ok]
        have hfl : ps.length ≤ E.length := nodup_places_length_le hnd hpsE
        have hfl' : found.val.length = ps.length := (List.Forall₂.length_eq hps)
        step with run_loop1_inner_spec queue found 0#usize (by simp) (by simp; omega) as ⟨queue1, hq1⟩
        obtain ⟨new, hnew⟩ := hdone.2.1
        have hle' : Memo.Le (Memo.ofEntries es) (Memo.ofEntries es') := by
          rw [hnew]; exact ofEntries_le_append es new
        have hesl : es.length ≤ es'.length := by rw [hnew]; simp
        have charged := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesl)
        rw [Nat.mul_add] at charged
        have hS1 : supSum c es ≤ supSum c es' := supSum_ext hdone.2.1
        have hqq : queue1.val.length = queue.val.length + found.val.length := by rw [hq1]; simp
        have hpr1 : processed1.entries.val.length = processed.entries.val.length + 1 := by
          rw [tableHolds_length hkt1, tableHolds_length hrt]; simp
        have hhd1 : head1.val = head.val + 1 := hh1
        refine ⟨⟨?_, es', qL ++ ps, pL ++ [π], HeapSpec.heapExtends_trans hext hext1, ?_, henv1,
          hdone.2.2.1, claimedSwept_extend hswept hcl hdone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          htk.1.trans hkeep, by rw [htk.2.1]; exact hkey, hinv1⟩, ?_⟩
        · dsimp only; omega
        · dsimp only; simp only [List.length_append, List.length_singleton]; rw [hmul1]; omega
        · rw [hq1]; simp only [List.drop_zero]
          exact List.rel_append (placesMono hext1 hq) hps
        · exact ⟨rs ++ [p], List.rel_append (placesMono hext1 hrs)
            (List.Forall₂.cons (Lemma.Link.HeapSpec.heapExtends_place hext1 hprep) List.Forall₂.nil), hkt1⟩
        · exact List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnot (h ▸ hx)⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact Swept.mono hle' (hsw x hx)
          · obtain ⟨w, hw1, hfd⟩ := (hiff x).mp hx
            exact swept_of_found (Swept.mono hle' hswept) hw1 hfd
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨⟨e, he, hep⟩, hxq⟩ := hpE x hx
            exact ⟨⟨e, by rw [hnew]; exact List.mem_append_left _ he, hep⟩,
              List.mem_append_left _ hxq⟩
          · simp only [List.mem_singleton] at hx; subst hx
            exact ⟨hdone.2.2.2.1, List.mem_append_left _ hπq⟩
        · intro k x hk hkx
          simp only at hk
          have hkl : k < qL.length := by omega
          rw [List.getElem?_append_left hkl] at hkx
          by_cases hkh : k = head.val
          · subst hkh; rw [hπ] at hkx; cases hkx; exact List.mem_append_right _ (by simp)
          · exact List.mem_append_left _ (hprev k x (by omega) hkx)
        · intro x hx w hxw x' hx'
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨e, he, hep⟩ := (hpE x hx).1
            have h1 : Memo.ofEntries es x = some e.outcome := by
              rw [← hep]; exact Memo.ofEntries_of_mem hA.1 he
            have h2 := hle' x _ h1
            rw [hxw] at h2
            have h3 : e.outcome = .val w := (Option.some.inj h2).symm
            rw [h3] at h1
            exact List.mem_append_left _ (hclos x hx w h1 x' hx')
          · simp only [List.mem_singleton] at hx; subst hx
            exact List.mem_append_right _ ((hiff x').mpr ⟨w, hxw, hx'⟩)
        · intro x hx; exact List.mem_append_left _ (hroot x hx)
        · simp only [List.length_append, List.length_singleton]; rw [hqq, hfl']; rw [hmul1]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · have hmeq : (E.length - processed.entries.val.length) * (Q + 1) =
              (E.length - processed1.entries.val.length) * (Q + 1) + (Q + 1) := by
            have : E.length - processed.entries.val.length =
                (E.length - processed1.entries.val.length) + 1 := by
              omega
            rw [this, Nat.succ_mul]
          omega
    · have hhq : queue.val.length ≤ head.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      have hall : ∀ π, Swept c (Memo.ofEntries es) π → π ∈ qL := by
        intro π hπ
        refine swept_least (S := fun x => x ∈ qL) (fun x hx => hroot x (hroots x hx)) ?_ hπ
        intro x w x' hx hxw hf
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
        have hkl : k < qL.length := (List.getElem?_eq_some_iff.mp hk).1
        exact hclos x (hprev k x (by omega) hk) w hxw x' hf
      refine ⟨es, hext, henv, hsub, hcl, fun π hπ => ?_⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hall π hπ)
      have hkl : k < qL.length := (List.getElem?_eq_some_iff.mp hk).1
      exact (hpE π (hprev k π (by omega) hk)).1
  · exact hinv

/-- `run` with the sweep, against an answer of the law of `sweep`: it stops only for the work, and
what it returns is the memo of an answer for the swept places. -/
theorem run_sweep_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π)
    (hbud : heap0.cells.val.length + 2 * c.requestPaths + rates.entry * E.length +
      rates.supplied + rates.push * E.length + E.length + E.length * E.length + psR.length ≤ W) :
    eval.machine.run ctx heap0 memo0 roots true ⦃ r =>
      match r.1 with
      | .Err s => Stopped W s
      | .Ok _ => Loop1Post ctx c E heap0 r.2 ⦄ := by
  unfold eval.machine.run
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have h0 := run_roots_spec named hdet hE hEall hDB hNum hHas valid hW henv0
    (wanted := c.RootPlace) (fun _ _ h => by simp at h) (by simp) (by omega) hroots
    hrootsP hrootsE boundedWork stack trivial
    (by change StackOk stack E.length; refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]) hs2
  obtain ⟨⟨result, heap1, memo1, st⟩, call, post⟩ := spec_imp_exists h0
  simp only [call, bind_ok, uncurry]
  cases result with
  | Err reason =>
    have hst : Stopped W reason := by
      rcases post with post | post
      · exact ⟨post.1, by have := hW.len; have := post.2; omega⟩
      · exact post
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using hst
  | Ok u =>
  obtain ⟨⟨es, hext, hgrow, henv, hsub, hhas, hcl, -⟩, -⟩ := post
  simp only at hext hgrow henv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true]
  step with copy_places_spec roots as ⟨queue, hqueue⟩
  have hq : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) queue.val psR := by
    rw [hqueue]
    exact placesMono hext hroots
  have hcs : ClaimedSwept c es := by
    intro i e he
    rcases hcl i e he with h | h
    · exact Or.inl (.root h)
    · exact Or.inr h
  step with trail_new_spec named henv.1 (Memo.ofEntries es) false as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  step with tableHolds_new as ⟨kt, hkt0⟩
  refine run_loop1_spec named (ctx := ctx) hdet hE hEall hEL hDB hNum hHas valid hW hTF
    (heap0 := heap0) (base := heap0.cells.val.length + c.requestPaths) (psR := psR) hrootsC
    (by omega) heap1 memo1 queue trail kt 0#usize ?_
  refine ⟨by simp, es, psR, [], hext, by rw [hsz]; simpa using hgrow, henv, hsub, hcs, hq,
    ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_, by simp, by simp, by simp,
    fun π h => h, ?_, by simp, hkeep, hkey, hninv⟩
  · intro π hπ; exact Swept.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hq; simp [this]

end Lemma.Machine
