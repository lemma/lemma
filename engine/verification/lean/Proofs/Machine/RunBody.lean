module
public import Proofs.Machine.WorkStack
public import Proofs.Machine.ReadElision
public import Proofs.Machine.StepTop

/-! One round of the loop of `run_place`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A memo with one more entry, whose index agrees, stands for the answer with one more entry. -/
theorem memoRep_snoc {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m m' : eval.outcome.Memo} {es : List Entry} (hm : MemoRep c nodes heap m es)
    {entry : eval.outcome.Entry} {x : Entry} (hx : EntryRep nodes heap entry x)
    (hv : m'.entries.val = m.entries.val ++ [entry]) (hix : MemoIndexAgrees m')
    (hA : IsAnswer c (es ++ [x])) : MemoRep c nodes heap m' (es ++ [x]) := by
  refine ⟨?_, hA.2, hix⟩
  rw [hv]
  exact List.rel_append hm.1 (List.Forall₂.cons hx List.Forall₂.nil)

/-- A place of the memo that the rule does not have is not in the memo. -/
theorem index_of_none {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes heap m es) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hdup : (es.map (·.place)).Nodup)
    (hnone : Memo.ofEntries es π = none) :
    eval.outcome.Memo.index_of m p ⦃ r => r = none ⦄ := by
  have hspec := index_of_spec hn hw hm hp
  refine spec_mono hspec ?_
  intro r hr
  exact hr.1.mpr (ofEntries_none hdup hnone)

theorem run_place_body (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} [RunLayout c] {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap0 : eval.heap.Heap} (hdet : Determinism c)
    (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hbud : heap0.cells.val.length + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) + RunLayout.reserve c ≤ Usize.max)
    (keep : Bool) (kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) {S : Type} {ops : eval.stacks.WorkStack S}
    (model : WorkModel ops) (raw : S) (active : model.live raw)
    (hinv : RunInv ctx c L E heap0 es0 π0 keep kept0 (heap, memo, kept, model.view raw) rates) :
    eval.machine.run_on_stack_loop.body ops ctx.program ctx.annotations ctx.tables ctx.request
      keep heap memo kept raw ⦃ r =>
      match r with
      | .done (result,h,m,k,s) => match result with
        | .Err reason => model.stopped E.length reason
        | .Ok _ => RunPostK ctx c L E heap0 es0 π0 keep kept0 (h,m,k) rates ∧ model.live s ∧
          StackOk (model.view s) E.length ∧ (model.view s).top.val = 0
      | .cont (h,m,k,s) => (model.live s ∧
          RunInv ctx c L E heap0 es0 π0 keep kept0 (h,m,k,model.view s) rates) ∧
          RunMeasure E (h,m,k,model.view s) < RunMeasure E (heap,memo,kept,model.view raw) ⦄ := by
  obtain ⟨es, ps, is, hext0, hgrow, henv, hA, hsi, hkept⟩ := hinv
  simp only at hext0 hgrow henv hsi hkept
  unfold eval.machine.run_on_stack_loop.body
  have hok := hsi.1
  step with model.is_empty raw as ⟨b, hb⟩
  by_cases hbt : b = true
  · subst hbt
    have hb' : (model.view raw).top.val = 0 := by simpa using hb.symm
    have hps : ps = [] := by
      have hl := hsi.2.1.length_eq
      simp only [stackOf, hb', List.take_zero, List.reverse_nil, List.length_nil] at hl
      exact List.length_eq_zero_iff.mp hl.symm
    subst hps
    simp only [ite_true, spec_ok]
    refine ⟨?_, active, hok, hb'⟩
    refine ⟨es, hext0, by simp at hgrow ⊢; omega, henv, ⟨hA.ans, hA.ext, hA.sub, ?_⟩, hkept⟩
    rcases hA.root with ⟨hne, -⟩ | ⟨-, hent⟩
    · exact absurd rfl hne
    · refine ⟨hent, ?_⟩
      intro i e hi hge
      rcases hA.claimed i e hi hge with h | h | ⟨a, ha, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · simp at ha
  · have hbf : b = false := by simpa using hbt
    subst hbf
    simp only [Bool.false_eq_true, ite_false]
    have hne : (model.view raw).top.val ≠ 0 := by
      intro h0
      have : (false = decide ((model.view raw).top.val = 0)) := hb
      simp [h0] at this
    have hnil : ps ≠ [] := by
      intro h0
      subst h0
      have hl := hsi.2.1.length_eq
      simp only [stackOf, List.length_reverse, List.length_take, List.length_nil] at hl
      have := hok.1
      omega
    obtain ⟨p', ps', rfl⟩ := List.exists_cons_of_ne_nil hnil
    obtain ⟨i0, is', rfl⟩ : ∃ i0 is', is = i0 :: is' := by
      have hl := List.Forall₂.length_eq hA.onref
      cases is with
      | nil => simp at hl
      | cons i0 is' => exact ⟨i0, is', rfl⟩
    step with model.pop raw E.length active hok hne as ⟨p, raw1, active1, hr1, hr2, hr3⟩
    have hrTop : (model.view raw1).top.val + 1 = (model.view raw).top.val := hr2
    obtain ⟨hprep, hcur, hsi1⟩ := stackInv_pop (r := (p, (model.view raw1))) hsi hr1 hr2 hr3
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es := henv.2.2.2.2.2.1
    have hnone : Memo.ofEntries es p' = none := hA.nostack p' List.mem_cons_self
    have hprep' : PlaceRep ctx.program.exprs.nodes.val heap p.place p' := hprep
    have hcur' : CursorFrom ctx c L p.place heap memo p.cursor := hcur
    have hsi1' : StackInv ctx c L heap memo (model.view raw1) ps' E.length := hsi1
    have hSC : 16 + suppliedCost c p' + shapeCost p' ≤ rates.push := by
      obtain ⟨ep, hep, hpp⟩ := hA.onref.head
      rw [← hpp]
      exact valid.need ep (List.mem_of_getElem? hep)
    have room : ∀ n k, n ≤ E.length → k ≤ E.length →
        heap0.cells.val.length + rates.entry * (n - es0.length) + (rates.supplied - supSum c es0) +
          rates.push * k + RunLayout.reserve c ≤ Usize.max := by
      intro n k hn hk
      have := Nat.mul_le_mul_left rates.entry (Nat.sub_le_sub_right hn es0.length)
      have := Nat.mul_le_mul_left rates.push hk
      omega
    have hS0 : supSum c es0 ≤ supSum c es := by
      obtain ⟨new, hnew⟩ := hA.ext
      rw [hnew, supSum_append]
      omega
    have hSes : supSum c es ≤ rates.supplied :=
      le_trans (supSum_le_ref hA.ans.1 hA.sub) valid.values
    obtain ⟨heap1, hext1, hcs1, side, hwf1, hcase⟩ := step_on_top hS hC hdet hE hEall hDB hNum hHas henv hA hprep' hcur'
    have updated : heap1.cells.val.length + RunLayout.reserve c ≤ Usize.max → RunLayout.room c heap1 := by
      intro len
      refine RunLayout.room_of henv.2.2.1 henv.2.2.2.2.2.2.2.1 hwf1 len ?_
      intro writes prior used
      obtain ⟨ep, hep, hpp⟩ := hA.onref.head
      have hfits : ∀ q, p'.expr = .number q → Fits q :=
        fun q hq => hNum ep (List.mem_of_getElem? hep) q (by rw [hpp]; exact hq)
      have hhas : c.prog.HasExpr p'.expr ∨ ∃ m u, p'.expr = .sizeOf m u := by
        rw [← hpp]; exact hHas ep (List.mem_of_getElem? hep)
      have cursor := hC ctx heap c L memo es p.place p' p.cursor henv.step hprep' hfits hhas side hcur'
      have call : ∃ s, eval.steps.step ctx heap memo p.place 0#usize = ok (s,heap1) := by
        rw [← cursor]
        rcases hcase with ⟨rs,o,_,_,eq,_⟩ | ⟨q,k,_,_,eq,_⟩
        · exact ⟨_,eq⟩
        · exact ⟨_,eq⟩
      obtain ⟨s,eq⟩ := call
      exact writes.step henv.step hA.ans hE hEall hA.sub ⟨ep,List.mem_of_getElem? hep,hpp⟩
        side hprep' prior eq hext1 hwf1 hcs1 used
    have hext01 : HeapExtends heap0 heap1 := HeapSpec.heapExtends_trans hext0 hext1
    have hlt_es : es.length < E.length := Abs.length_lt hA
    have hmlen : memo.entries.val.length = es.length := List.Forall₂.length_eq hm.1
    have hm1 := memoRep_mono' hext1 hm
    have hstacklen : (model.view raw).top.val = ps'.length + 1 := by
      have hl := hsi.2.1.length_eq
      simp only [stackOf, List.length_reverse, List.length_take, List.length_cons] at hl
      have := hok.1
      omega
    have hbase : (model.view raw1).top.val = ps'.length := by omega
    rcases hcase with ⟨rs, o, rs', o', hst, hdone, hsd, hgr1⟩ |
      ⟨q, k', πq, j, hst, hq, hj, hA', hqnone, hqne, hgr1⟩
    · obtain ⟨actual,execution,keeps⟩ := step_kept_outcome keep hst
      rw [execution]
      simp only [bind_ok]
      have hnew : ∀ (i : Nat) (e : eval.outcome.Entry), memo.entries.val[i]? = some e →
          e.place ≠ p.place := by
        intro i e he hep
        obtain ⟨x, hx, hex⟩ := forall₂_getElem?_left hm.1 he
        have hxp : x.place = p' := (placeRep_eq_iff hw hn hex.1 hprep').mp hep
        have hof := Memo.ofEntries_of_mem hA.ans.1 (List.mem_of_getElem? hx)
        rw [hxp, hnone] at hof
        cases hof
      step with Lemma.Bytes.push_slots_spec memo
        ({ place := p.place, outcome := o } : eval.outcome.Entry) hm.2.2 hnew
        (by rw [hmlen]; omega) as ⟨m', hv, hix, hsadd⟩
      have hsi1h : StackInv ctx c L heap1 m' (model.view raw1) ps'
          E.length := stackInv_mono hsi1' hext1 (by rw [hv]; exact List.prefix_append _ _)
      have hentry : EntryRep ctx.program.exprs.nodes.val heap1
          ({ place := p.place, outcome := o } : eval.outcome.Entry) ⟨p', o', rs'⟩ :=
        ⟨placeMono hext1 hprep', hdone.2⟩
      have hA2 := Abs.done hE hA hsd
      have hmemo := memoRep_snoc hm1 hentry hv hix hA2.ans
      have hesl : es0.length ≤ es.length := by
        obtain ⟨new, hnew⟩ := hA.ext
        rw [hnew]; simp
      have hcost := valid.done (es ++ [(⟨p', o', rs'⟩ : Entry)]) hA2.ans
        (fun e he => hA2.sub e he) ⟨p', o', rs'⟩ (List.mem_append_right _ (by simp))
      simp only at hcost
      have hsn := supSum_snoc c es ⟨p', o', rs'⟩
      simp only at hsn
      have hgrow2 : heap1.cells.val.length ≤ heap0.cells.val.length +
          rates.entry * ((es ++ [(⟨p', o', rs'⟩ : Entry)]).length - es0.length) +
            (supSum c (es ++ [(⟨p', o', rs'⟩ : Entry)]) - supSum c es0) +
            rates.push * ps'.length := by
        have h1 : (es ++ [(⟨p', o', rs'⟩ : Entry)]).length - es0.length =
            (es.length - es0.length) + 1 := by simp; omega
        rw [h1, hsn]
        simp only [List.length_cons, Nat.mul_succ] at hgrow ⊢
        generalize es.length - es0.length = n at hgrow ⊢
        omega
      have hSes2 : supSum c (es ++ [(⟨p', o', rs'⟩ : Entry)]) ≤ rates.supplied :=
        le_trans (supSum_le_ref hA2.ans.1 hA2.sub) valid.values
      have hl2 : (es ++ [(⟨p', o', rs'⟩ : Entry)]).length = es.length + 1 := by simp
      have pushRoom := Nat.mul_le_mul_right E.length (show 16 ≤ rates.push by omega)
      have hmd2 : Lemma.Bytes.MemoDoubled m' :=
        henv.doubled.push hm.2.2 hv hsadd (by rw [hmlen]; omega)
      have hroom2 : RunLayout.room c heap1 := by
        apply updated
        have := room _ _ (show (es ++ [(⟨p', o', rs'⟩ : Entry)]).length ≤ E.length by omega) hA2.height
        omega
      have henv2 := stepEnv_extend henv hext1 hwf1 hmemo hA2.ans hroom2 hcs1 hmd2
      have hmeas : (E.length - (memo.entries.val ++ [({ place := p.place, outcome := o } :
            eval.outcome.Entry)]).length) * (E.length + 1) + (E.length - (model.view raw1).top.val) <
          (E.length - memo.entries.val.length) * (E.length + 1) + (E.length - (model.view raw).top.val) := by
        simp only [List.length_append, List.length_singleton, hmlen]
        have hk : (E.length - es.length) * (E.length + 1) =
            (E.length - (es.length + 1)) * (E.length + 1) + (E.length + 1) := by
          have : E.length - es.length = (E.length - (es.length + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]
        omega
      cases keep with
      | true =>
        rw [keeps rfl]
        simp only [ite_true]
        have hkl : kept.val.length < Usize.max := by
          have := List.Forall₂.length_eq (hkept.1 rfl)
          omega
        step with alloc.vec.Vec.push_spec kept rs hkl as ⟨kept1, hk1⟩
        refine ⟨active1, ⟨es ++ [⟨p', o', rs'⟩], ps', is', hext01, hgrow2, henv2, hA2, hsi1h,
          ⟨fun _ => ?_, fun h => by cases h⟩⟩, ?_⟩
        · show List.Forall₂ _ kept1.val _
          rw [hk1]
          exact List.rel_append (keptRep_mono hext1 (hkept.1 rfl))
            (List.Forall₂.cons hdone.1 List.Forall₂.nil)
        · unfold RunMeasure
          simpa only [hv] using hmeas
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        refine ⟨active1, ⟨es ++ [⟨p', o', rs'⟩], ps', is', hext01, hgrow2, henv2, hA2, hsi1h,
          ⟨fun h => (by cases h), fun _ => hkept.2 rfl⟩⟩, ?_⟩
        unfold RunMeasure
        simpa only [hv] using hmeas
    · rw [step_kept_need keep hst]
      simp only [bind_ok]
      step with index_of_none hn hwf1 hm1 hq hA.ans.1 hqnone as ⟨o1, ho1⟩
      subst ho1
      simp only [Option.isSome_none, Bool.false_eq_true,
        not_false_eq_true, massert_True, bind_ok]
      have hsi1h : StackInv ctx c L heap1 memo (model.view raw1) ps' E.length :=
        stackInv_mono hsi1' hext1 (List.prefix_refl _)
      have hsp := same_place_spec hn hwf1 (placeMono hext1 hprep') hq
      step with hsp as ⟨b3, hb3⟩
      have hb3f : b3 = false := by
        cases b3 with
        | false => rfl
        | true => exact absurd (hb3.mp rfl).symm hqne
      subst hb3f
      simp only [Bool.false_eq_true, not_false_eq_true, massert_True, bind_ok]
      have hhgt := hA'.height
      simp only [List.length_cons] at hhgt
      refine spec_bind (model.schedule raw1 E.length { p with cursor := k' } active1 hsi1h.1 (by omega) hB) ?_
      rintro ⟨result2,raw2⟩ scheduled2
      cases result2
      case Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using scheduled2
      dsimp only at scheduled2 ⊢
      obtain ⟨active2,hs2ok,hs2top,hs2⟩ := scheduled2
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (model.schedule raw2 E.length { place := q, cursor := 0#usize } active2 hs2ok (by omega) hB) ?_
      rintro ⟨result3,raw3⟩ scheduled3
      cases result3
      case Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using scheduled3
      dsimp only at scheduled3 ⊢
      obtain ⟨active3,hs3ok,hs3top,hs3⟩ := scheduled3
      simp [uncurry]
      have hgrow2 : heap1.cells.val.length ≤ heap0.cells.val.length +
          rates.entry * (es.length - es0.length) + (supSum c es - supSum c es0) +
            rates.push * (πq :: p' :: ps').length := by
        simp only [List.length_cons, Nat.mul_succ] at hgrow ⊢
        generalize es.length - es0.length = n at hgrow ⊢
        omega
      refine ⟨active3, ⟨es, πq :: p' :: ps', j :: i0 :: is', hext01, hgrow2,
        stepEnv_extend henv hext1 hwf1 hm1 hA.ans (updated (by have := room _ _ hlt_es.le hA'.height; omega)) hcs1
          henv.doubled, hA',
        stackInv_push2 (p := { p with cursor := k' }) (q := { place := q, cursor := 0#usize })
          hsi1h (placeMono hext1 hprep')
          (CursorFrom.need hcur' henv.step hprep' hst (HeapSpec.heapExtends_refl _) (List.prefix_refl _))
          hq (CursorFrom.start _ _) hs2 hs3ok hs3, keptOk_mono hext1 hkept⟩, ?_⟩
      unfold RunMeasure
      simp only []
      omega

end Lemma.Machine
