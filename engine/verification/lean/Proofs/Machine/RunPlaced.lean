module
public import Proofs.Machine.RunLoop1
public import Proofs.Machine.PlacedFrom

/-! Package M (the machine): the loop of `run_total` over the queue, for every place of the request:
from the places of a queue, the run of each and the places that it gives (`placed_from`), until
every place of the request (`PlacedIn`) has an entry. The reads of the rule of each entry are kept
beside the memo (`KeptRep`), so that no rule is stepped again. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem run_total_inner_spec (queue found : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (hk : k.val ≤ found.val.length)
    (hcap : queue.val.length + (found.val.length - k.val) ≤ Usize.max) :
    eval.machine.run_total_loop1_loop0 queue found k ⦃ r =>
      r.val = queue.val ++ found.val.drop k.val ⦄ := by
  unfold eval.machine.run_total_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => found.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ found.val.length ∧
      q.1.val.length + (found.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ found.val.drop q.2.val = queue.val ++ found.val.drop k.val)
  · rintro ⟨a, j⟩ ⟨hj, ha, hea⟩
    simp only at hj ha hea ⊢
    unfold eval.machine.run_total_loop1_loop0.body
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

/-- The state of the loop over the queue, for every place of the request. -/
def PlacedInv (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (psR : List Place)
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize) : Prop :=
  st.2.2.2.2.2.val ≤ st.2.2.2.1.val.length ∧
  ∃ (es : List Entry) (qL pL eL : List Place), HeapExtends heap0 st.1 ∧
    st.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
      supSum c es + 3 * eL.length + pL.length * (2 * E.length) ∧
    eL.Nodup ∧ (∀ x ∈ eL, ∃ e ∈ E, e.place = x) ∧ (∀ x ∈ eL, ∃ π ∈ pL, ElemOf π x) ∧
    AnswerEnv ctx st.1 c L st.2.1 es ∧ KeptRep ctx.program.exprs.nodes.val st.1 st.2.2.1 es ∧
    (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val st.1) st.2.2.2.1.val qL ∧
    PlacesHeld ctx.program.exprs.nodes.val st.1 st.2.2.2.2.1 pL ∧
    pL.Nodup ∧ (∀ π ∈ qL, PlacedIn c es π) ∧
    (∀ π ∈ pL, HasEntry es π ∧
      (∀ l b, π.expr.bodyOp? = some (l, b) → HasEntry es ⟨π.frame, l⟩) ∧ π ∈ qL) ∧
    (∀ (k : Nat) (π : Place), k < st.2.2.2.2.2.val → qL[k]? = some π → π ∈ pL) ∧
    (∀ π ∈ pL, ∀ π', PlacedStep c es π π' → π' ∈ qL) ∧
    (∀ π ∈ psR, π ∈ qL) ∧ st.2.2.2.1.val.length ≤ psR.length + pL.length * E.length ∧
    st.2.2.2.2.1.slots.val.length ≤ max 16 (4 * st.2.2.2.2.1.entries.val.length)

/-- What the loop over the queue ends with, for every place of the request. -/
def PlacedPost (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (r : eval.heap.Heap × eval.outcome.Memo) : Prop :=
  ∃ es : List Entry, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
      supSum c es + 3 * E.length + 2 * (E.length * E.length) ∧
    AnswerEnv ctx r.1 c L r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
    ∀ π, PlacedIn c es π → HasEntry es π

theorem run_placed_loop_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx}
    {L : Limits} {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    (hPC : PlaceCostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40)
    (hB : E.length < Usize.max)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {psR : List Place} (hpsR : psR.length ≤ 2 ^ 32)
    (hroots : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * E.length + 3 * E.length +
      2 * (E.length * E.length) + 2 ^ 42 + (16 + 2 ^ 29 + 2 ^ 21) * E.length + 5 * E.length + 2 ^ 43 +
      2 ^ 45 ≤ Usize.max)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (queue : alloc.vec.Vec eval.outcome.Place) (processed : eval.table.KeyTable) (head : Usize)
    (hinv : PlacedInv ctx c L E heap0 psR (heap, memo, kept, queue, processed, head)) :
    eval.machine.run_total_loop1 ctx.program ctx.annotations ctx.tables ctx.request heap memo kept
      queue processed head ⦃ r => PlacedPost ctx c L E heap0 r ⦄ := by
  unfold eval.machine.run_total_loop1
  set Q : Nat := 2 ^ 32 + E.length * E.length with hQ
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize) =>
      (E.length - q.2.2.2.2.1.entries.val.length) * (Q + 1) + (Q - q.2.2.2.2.2.val))
    (inv := PlacedInv ctx c L E heap0 psR)
  · rintro ⟨heap, memo, kept, queue, processed, head⟩ hinv'
    obtain ⟨hh, es, qL, pL, eL, hext, hgrow, heLnd, heLE, heLO, henv, hkept, hsub, hcl, hq, hp,
      hpnd, hpl, hpE, hprev, hclos, hroot, hqlen, hslP⟩ := hinv'
    simp only at hh hext hgrow henv hkept hsub hcl hq hp hprev hqlen hslP ⊢
    unfold eval.machine.run_total_loop1.body
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
    have hqL : qL.length = queue.val.length := (List.Forall₂.length_eq hq).symm
    have hpL : pL.length = processed.entries.val.length := (placesHeld_length hp).symm
    have hpl_le : pL.length ≤ E.length := by
      refine places_le hE hpnd (fun π hπ => ?_)
      obtain ⟨e, he, hep⟩ := (hpE π hπ).1
      obtain ⟨e', he', hp'⟩ := hsub e he
      exact ⟨e', he', hp'.trans hep⟩
    have hesE := entries_le hE hA hsub
    have hmul : pL.length * E.length ≤ E.length * E.length := Nat.mul_le_mul_right _ hpl_le
    have hmul5 : pL.length * (2 * E.length) ≤ 2 * (E.length * E.length) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 2 hmul
    have heLl : eL.length ≤ E.length := nodup_places_length_le heLnd heLE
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
      have hπP : PlacedIn c es π := hpl π hπq
      have hle := ofEntries_le_ref hdet hA hE hsub
      have hroomP : π ∉ pL → pL.length + 2 ≤ Usize.max := by
        intro hnot
        have h1 : (pL ++ [π]).length ≤ E.length := by
          refine places_le hE (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨e, he, hep⟩ := (hpE x hx).1
              obtain ⟨e', he', hp'⟩ := hsub e he
              exact ⟨e', he', hp'.trans hep⟩
            · simp only [List.mem_singleton] at hx; subst hx
              exact hEP x (hπP.mono (fun π o h => hle π o h))
        simp only [List.length_append, List.length_singleton] at h1
        omega
      obtain ⟨rs, hrs, hrt⟩ := hp
      step with places_insert_spec hn hw processed hrs hrt hprep hroomP as ⟨b, processed1, hins⟩
      rcases hins with ⟨rfl, hnot, hkt1, hsa⟩ | ⟨rfl, hmem, rfl⟩
      swap
      · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hA1 : head1.val ≤ queue.val.length := by omega
        refine ⟨⟨hA1, es, qL, pL, eL, hext, hgrow, heLnd, heLE, heLO, henv, hkept, hsub, hcl, hq,
          ⟨rs, hrs, hrt⟩, hpnd, hpl, hpE, ?_, hclos, hroot, hqlen, hslP⟩,
          Nat.add_lt_add_left (by omega) _⟩
        intro k π' hk hk'
        simp only at hk
        by_cases hkh : k = head.val
        · subst hkh; rw [hπ] at hk'; cases hk'; exact hmem
        · exact hprev k π' (by omega) hk'
      · simp only [↓reduceIte]
        have hSes : supSum c es ≤ 2 ^ 40 := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub hSupE
        have hbud' : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es.length) +
            (16 + 2 ^ 29 + 2 ^ 21) * E.length + 5 * E.length + 2 ^ 43 + 2 ^ 45 ≤ Usize.max := by
          have hK : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
              (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es.length) =
              (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * E.length := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hpf := placed_from_spec hS hC hdet hE hEall hEP hDB hNum hCost hHas hPC hSh hSupE hB hbud'
          hTF henv hsub hcl hπP hkept hprep
        refine spec_bind hpf ?_
        rintro ⟨found, heap1, memo1, kept1⟩ ⟨es', ⟨new, hnew⟩, hext1, ⟨el, helnd, helE, helO, hlen1⟩,
          henv1, hkept1, hsub1, hcl1, hhas1, hop1, ps, hps1, hnd, hpsE1, hiff⟩
        simp only at hext1 hlen1 henv1 hkept1 hps1 ⊢
        have hfl : ps.length ≤ E.length := places_le hE hnd hpsE1
        have hfl' : found.val.length = ps.length := (List.Forall₂.length_eq hps1)
        step with run_total_inner_spec queue found 0#usize (by simp) (by simp; omega) as
          ⟨queue1, hq1⟩
        have hA' : IsAnswer c es' := henv1.2.2.2.2.2.2.1
        have hpl1 : (pL ++ [π]).length ≤ E.length := by
          refine places_le hE (List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, ?_⟩) ?_
          · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
            exact fun h => hnot (h ▸ hx)
          · intro x hx
            obtain ⟨e, he, hep⟩ : HasEntry es' x := by
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨e, he, hep⟩ := (hpE x hx).1
                exact ⟨e, by rw [hnew]; exact List.mem_append_left _ he, hep⟩
              · simp only [List.mem_singleton] at hx; subst hx
                exact hhas1
            obtain ⟨e', he', hp'⟩ := hsub1 e he
            exact ⟨e', he', hp'.trans hep⟩
        simp only [List.length_append, List.length_singleton] at hpl1
        have hesl : es.length ≤ es'.length := by rw [hnew]; simp
        have hSS : supSum c es ≤ supSum c es' := supSum_ext ⟨new, hnew⟩
        have hK2 : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
            (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es'.length - es.length) =
            (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es'.length := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmul1 : (pL.length + 1) * E.length = pL.length * E.length + E.length :=
          Nat.succ_mul _ _
        have hmul2 : (pL.length + 1) * (2 * E.length) = pL.length * (2 * E.length) + 2 * E.length :=
          Nat.succ_mul _ _
        have hdisj : ∀ x ∈ eL, ∀ y ∈ el, x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          obtain ⟨π1, hπ1, h1⟩ := heLO x hx
          have := elemOf_inj h1 (helO x hy)
          subst this
          exact hnot hπ1
        have heL1nd : (eL ++ el).Nodup := List.nodup_append.mpr ⟨heLnd, helnd, hdisj⟩
        have hqq : queue1.val.length = queue.val.length + found.val.length := by rw [hq1]; simp
        have hpr1 : processed1.entries.val.length = processed.entries.val.length + 1 := by
          rw [tableHolds_length hkt1, tableHolds_length hrt]; simp
        have hhd1 : head1.val = head.val + 1 := hh1
        have hhasE : ∀ x, HasEntry es x → HasEntry es' x := by
          rintro x ⟨e, he, hep⟩
          exact ⟨e, by rw [hnew]; exact List.mem_append_left _ he, hep⟩
        refine ⟨⟨?_, es', qL ++ ps, pL ++ [π], eL ++ el, HeapSpec.heapExtends_trans hext hext1, ?_,
          heL1nd, ?_, ?_, henv1, hkept1, hsub1, hcl1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
        · rw [hq1]; simp only [List.drop_zero]
          exact List.rel_append (placesMono hext1 hq) hps1
        · exact ⟨rs ++ [p], List.rel_append (placesMono hext1 hrs)
            (List.Forall₂.cons (placeMono hext1 hprep) List.Forall₂.nil), hkt1⟩
        · exact List.nodup_append.mpr ⟨hpnd, List.nodup_singleton π, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnot (h ▸ hx)⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rw [hnew]; exact (hpl x hx).append
          · have hπ' : PlacedIn c es' π := by rw [hnew]; exact hπP.append
            exact placedIn_of_step hπ' hhas1 ((hiff x).mp hx)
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
            rw [hnew] at hstep
            exact List.mem_append_left _ (hclos x hx x' (PlacedStep.antimono hA h1 h2 hstep))
          · simp only [List.mem_singleton] at hx; subst hx
            exact List.mem_append_right _ ((hiff x').mpr hstep)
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
      have hdone : ∀ π ∈ qL, π ∈ pL := by
        intro π hπ
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hπ
        have hkl : k < qL.length := (List.getElem?_eq_some_iff.mp hk).1
        exact hprev k π (by omega) hk
      have hall : ∀ π, PlacedIn c es π → π ∈ qL := by
        intro π hπ
        refine placed_least hA (S := fun x => x ∈ qL) (fun x hx => hroot x (hroots x hx)) ?_ ?_ hπ
        · intro x x' hx _ hst
          exact hclos x (hdone x hx) x' hst
        · intro x ts t e Φ hx _ _ _
          exact (hpE x (hdone x hx)).1
      refine ⟨es, hext, by dsimp only; omega, henv, hsub, hcl, fun π hπ => ?_⟩
      exact (hpE π (hdone π (hall π hπ))).1
  · exact hinv

end Lemma.Machine
