module
public import Proofs.Machine.RunLoop0

/-! The second loop of `run`, from the swept places, taken from a queue. -/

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

/-- The state of the loop over the queue. -/
def Loop1Inv (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (psR : List Place)
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize) (rates : RunRates := .native) : Prop :=
  st.2.2.2.2.val ≤ st.2.2.1.val.length ∧
  ∃ (es : List Entry) (qL pL : List Place), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length ≤ heap0.cells.val.length + rates.entry * es.length +
      supSum c es + pL.length * E.length ∧
    AnswerEnv ctx st.1 c L st.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    ClaimedSwept c es ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val st.1) st.2.2.1.val qL ∧
    PlacesHeld ctx.program.exprs.nodes.val st.1 st.2.2.2.1 pL ∧
    pL.Nodup ∧ (∀ π ∈ qL, Swept c (Memo.ofEntries es) π) ∧
    (∀ π ∈ pL, HasEntry es π ∧ π ∈ qL) ∧
    (∀ (k : Nat) (π : Place), k < st.2.2.2.2.val → qL[k]? = some π → π ∈ pL) ∧
    (∀ π ∈ pL, ∀ w, Memo.ofEntries es π = some (.val w) → ∀ π', FoundBy c w π' → π' ∈ qL) ∧
    (∀ π ∈ psR, π ∈ qL) ∧ st.2.2.1.val.length ≤ psR.length + pL.length * E.length ∧
    st.2.2.2.1.slots.val.length ≤ max 16 (4 * st.2.2.2.1.entries.val.length)

/-- What the loop over the queue ends with. -/
def Loop1Post (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (r : eval.heap.Heap × eval.outcome.Memo) (rates : RunRates) : Prop :=
  ∃ es : List Entry, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + rates.entry * es.length +
      supSum c es + E.length * E.length ∧
    AnswerEnv ctx r.1 c L r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedSwept c es ∧
    ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π

theorem run_loop1_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) (hB : E.length < Usize.max)
    (hE30 : E.length ≤ 2 ^ 30) (hsv : SweptValSpec ctx c E)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {psR : List Place} (hpsR : psR.length ≤ 2 ^ 32)
    (hroots : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + rates.entry * E.length + rates.supplied + rates.push * E.length +
      E.length + E.length * E.length + 2 ^ 45 ≤ Usize.max)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (queue : alloc.vec.Vec eval.outcome.Place)
    (processed : eval.table.KeyTable)
    (head : Usize) (hinv : Loop1Inv ctx c L E heap0 psR (heap, memo, queue, processed, head) rates) :
    eval.machine.run_loop0 ctx.program ctx.annotations ctx.tables ctx.request heap memo queue processed head ⦃ r => Loop1Post ctx c L E heap0 r rates ⦄ := by
  unfold eval.machine.run_loop0
  set Q : Nat := 2 ^ 32 + E.length * E.length with hQ
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize) =>
      (E.length - q.2.2.2.1.entries.val.length) * (Q + 1) + (Q - q.2.2.2.2.val))
    (inv := fun st => Loop1Inv ctx c L E heap0 psR st rates)
  · rintro ⟨heap, memo, queue, processed, head⟩ hinv'
    obtain ⟨hh, es, qL, pL, hext, hgrow, henv, hsub, hcl, hq, hp, hpnd, hsw, hpE, hprev, hclos,
      hroot, hqlen, hslP⟩ := hinv'
    simp only at hh hext hgrow henv hsub hcl hq hp hprev hqlen hslP ⊢
    unfold eval.machine.run_loop0.body
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
    have hqL : qL.length = queue.val.length := (List.Forall₂.length_eq hq).symm
    have hpL : pL.length = processed.entries.val.length := (placesHeld_length hp).symm
    have hlesE := ofEntries_le_ref hdet hA hE hsub
    have hpl_le : pL.length ≤ E.length := by
      refine places_le hE hpnd (fun π hπ => ?_)
      exact hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2))
    have hesE := entries_le hE hA hsub
    have hSes := supSum_le_of_ref hA hsub valid.values
    have hmul : pL.length * E.length ≤ E.length * E.length := Nat.mul_le_mul_right _ hpl_le
    have hQle : queue.val.length ≤ Q := by omega
    by_cases hlt : head < alloc.vec.Vec.len queue
    · have hhq : head.val < queue.val.length := by simpa using hlt
      simp only [hlt, ite_true]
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
        intro hnot
        have h1 : (pL ++ [π]).length ≤ E.length := by
          refine places_le hE (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hEL x (Swept.mono hlesE (hsw x (hpE x hx).2))
            · simp only [List.mem_singleton] at hx; subst hx
              exact hEL x (Swept.mono hlesE (hsw x hπq))
        simp only [List.length_append, List.length_singleton] at h1
        omega
      obtain ⟨rs, hrs, hrt⟩ := hp
      step with places_insert_spec hn hw processed hrs hrt hprep hroomP as ⟨b, processed1, hins⟩
      rcases hins with ⟨rfl, hnot, hkt1, hsa⟩ | ⟨rfl, hmem, rfl⟩
      swap
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hA1 : head1.val ≤ queue.val.length := by omega
        refine ⟨⟨hA1, es, qL, pL, hext, hgrow, henv, hsub, hcl, hq, ⟨rs, hrs, hrt⟩, hpnd, hsw, hpE, ?_,
          hclos, hroot, hqlen, hslP⟩, Nat.add_lt_add_left (by omega) _⟩
        intro k π' hk hk'
        simp only at hk
        by_cases hkh : k = head.val
        · subst hkh; rw [hπ] at hk'; cases hk'; exact hmem
        · exact hprev k π' (by omega) hk'
      · simp only [↓reduceIte]
        have hswept : Swept c (Memo.ofEntries es) π := hsw π hπq
        have remaining := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesE)
        rw [Nat.mul_add] at remaining
        have hbud' : heap.cells.val.length + rates.entry * (E.length - es.length) + rates.push * E.length +
            E.length + (rates.supplied - supSum c es) + 2 ^ 45 ≤ Usize.max := by omega
        have hidd : ∀ es', RunDone c E es es' π → ∀ w, Memo.ofEntries es' π = some (.val w) →
            InstDefinedIn c w := by
          intro es' hd w hw'
          obtain ⟨e, he, hep, heo⟩ := ofEntries_exists hw'
          exact hTF es' hd.1 (claimedSwept_extend hswept hcl hd) e he w heo
        have hsweep := sweep_place_spec hS hC hdet hE hEall hEL hDB hNum hHas valid hB hE30 hbud' hsv hidd henv hsub
          hswept hprep
        step with hsweep as ⟨found, heap1, memo1, es', hdone, hext1, hlen1, henv1, ps, hps, hnd,
          hpsE, hiff⟩
        have hfl : ps.length ≤ E.length := places_le hE hnd hpsE
        have hfl' : found.val.length = ps.length := (List.Forall₂.length_eq hps)
        step with run_loop1_inner_spec queue found 0#usize (by simp) (by simp; omega) as ⟨queue1, hq1⟩
        obtain ⟨new, hnew⟩ := hdone.2.1
        have hle' : Memo.Le (Memo.ofEntries es) (Memo.ofEntries es') := by
          rw [hnew]; exact ofEntries_le_append es new
        have hpl1 : (pL ++ [π]).length ≤ E.length := by
          refine places_le hE (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hEL x (Swept.mono hlesE (hsw x (hpE x hx).2))
            · simp only [List.mem_singleton] at hx; subst hx
              exact hEL x (Swept.mono hlesE hswept)
        simp only [List.length_append, List.length_singleton] at hpl1
        have hesl : es.length ≤ es'.length := by rw [hnew]; simp
        have charged := congrArg (rates.entry * ·) (Nat.add_sub_of_le hesl)
        rw [Nat.mul_add] at charged
        have hS1 : supSum c es ≤ supSum c es' := supSum_ext hdone.2.1
        have hmul1 : (pL.length + 1) * E.length = pL.length * E.length + E.length := Nat.succ_mul _ _
        have hqq : queue1.val.length = queue.val.length + found.val.length := by rw [hq1]; simp
        have hpr1 : processed1.entries.val.length = processed.entries.val.length + 1 := by
          rw [tableHolds_length hkt1, tableHolds_length hrt]; simp
        have hhd1 : head1.val = head.val + 1 := hh1
        refine ⟨⟨?_, es', qL ++ ps, pL ++ [π], HeapSpec.heapExtends_trans hext hext1, ?_, henv1,
          hdone.2.2.1, claimedSwept_extend hswept hcl hdone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ?_⟩
        · dsimp only; omega
        · dsimp only; simp only [List.length_append, List.length_singleton]; rw [hmul1]; omega
        · rw [hq1]; simp only [List.drop_zero]
          exact List.rel_append (placesMono hext1 hq) hps
        · exact ⟨rs ++ [p], List.rel_append (placesMono hext1 hrs)
            (List.Forall₂.cons (placeMono hext1 hprep) List.Forall₂.nil), hkt1⟩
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
        · have hup : processed1.slots.val.length ≤ max processed.slots.val.length
              (4 * (processed.entries.val.length + 1)) := hsa.le_max
          dsimp only
          rw [hpr1]
          omega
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
      refine ⟨es, hext, by dsimp only; omega, henv, hsub, hcl, fun π hπ => ?_⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hall π hπ)
      have hkl : k < qL.length := (List.getElem?_eq_some_iff.mp hk).1
      exact (hpE π (hprev k π (by omega) hk)).1
  · exact hinv

end Lemma.Machine
