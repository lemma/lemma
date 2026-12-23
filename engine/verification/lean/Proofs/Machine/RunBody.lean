module
public import Proofs.Machine.WorkStack
public import Proofs.Machine.VisitModel
public import Proofs.Machine.StepTop
public import Proofs.Machine.Stops

/-! One round of the loop of `run_on_stack`: the place on top of the stack is checked for room
(`place_room`) and stepped (`NamedPaths::step`). The round stops only for a check that fails, which
is of a quantity of the work of the run, or for the stack. -/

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

set_option maxHeartbeats 400000 in
theorem run_place_body (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap0 : eval.heap.Heap} (hdet : Determinism c)
    (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail0 : eval.machine.Trail) (hkey : trail0.key.val = c.prog.maxKey)
    (hbud : heap0.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail0.named)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (trail : eval.machine.Trail)
    {S : Type} {ops : eval.stacks.WorkStack S}
    (model : WorkModel ops) (blocked : eval.storage.Stop → Prop)
    (failure : ∀ {reason}, model.failed E W reason → blocked reason)
    (limit : ∀ {reason}, Stopped W reason → blocked reason)
    (retain : trail0.keep = true → Keeps model ops.plantypingSlotSelfVecPlaceInst E.length blocked)
    (raw : S) (active : model.live raw)
    (hinv : RunInv named ctx c E heap0 es0 π0 trail0 rates (heap, memo, trail, model.view raw)) :
    eval.machine.run_on_stack_loop.body ops ctx.program ctx.annotations ctx.tables ctx.request
      heap memo trail raw ⦃ r =>
      match r with
      | .done (result,h,m,t,s) => match result with
        | .Err reason => blocked reason
        | .Ok _ => RunPost named ctx c E heap0 es0 π0 trail0 rates (h,m,t) ∧ model.live s ∧
          StackOk (model.view s) E.length ∧ (model.view s).top.val = 0
      | .cont (h,m,t,s) => (model.live s ∧
          RunInv named ctx c E heap0 es0 π0 trail0 rates (h,m,t,model.view s)) ∧
          RunMeasure E (h,m,t,model.view s) < RunMeasure E (heap,memo,trail,model.view raw) ⦄ := by
  obtain ⟨es, ps, is, hext0, hgrow, henv, hA, hsi, hkept, htk, hninv⟩ := hinv
  simp only at hext0 hgrow henv hsi hkept htk hninv
  unfold eval.machine.run_on_stack_loop.body
  have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
  simp only [hctx]
  have hok := hsi.1
  step with model.is_idle raw as ⟨b, hb⟩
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
    refine ⟨es, hext0, by simpa using hgrow, henv, ⟨hA.ans, hA.ext, hA.sub, ?_⟩, hkept, htk,
      hninv⟩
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
    step with model.take raw E.length active hok hne as ⟨p, raw1, active1, hr1, hr2, hr3⟩
    have hrTop : (model.view raw1).top.val + 1 = (model.view raw).top.val := hr2
    obtain ⟨hprep, hcur, hsi1⟩ := stackInv_pop (r := (p, (model.view raw1))) hsi hr1 hr2 hr3
    have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es := henv.2.2.2.2.2.1
    have hnone : Memo.ofEntries es p' = none := hA.nostack p' List.mem_cons_self
    have hprep' : PlaceRep ctx.program.exprs.nodes.val heap p.place p' := hprep
    have hcur' : named.Cursor ctx c p.place heap memo trail.named p.cursor := hcur
    have hsi1' : StackInv named ctx c heap memo trail.named (model.view raw1) ps' E.length := hsi1
    obtain ⟨ep0, hep0, hpp0⟩ := hA.onref.head
    have hSC : 18 + suppliedCost c p' + shapeCost p' ≤ rates.push := by
      rw [← hpp0]
      exact valid.need ep0 (List.mem_of_getElem? hep0)
    have hS0 : supSum c es0 ≤ supSum c es := by
      obtain ⟨new, hnew⟩ := hA.ext
      rw [hnew, supSum_append]
      omega
    have hSes : supSum c es ≤ rates.supplied :=
      le_trans (supSum_le_ref hA.ans.1 hA.sub) valid.values
    have hlt_es : es.length < E.length := Abs.length_lt hA
    have hle := ofEntries_le_ref hdet hA.ans hE hA.sub
    have budget : heap.cells.val.length + suppliedCost c p' + c.requestPaths ≤
        W + trail.named.found.val.length := by
      rw [← named.size_eq]
      obtain ⟨new,ext⟩ := hA.ext
      have already : es0.length ≤ es.length := by simp [ext]
      have hold := valid.done E hE (fun e he => ⟨e,he,rfl⟩) ep0 (List.mem_of_getElem? hep0)
      have h2 := Nat.mul_le_mul_left rates.entry
        (show es.length - es0.length + 1 ≤ E.length - es0.length by omega)
      rw [Nat.mul_add,Nat.mul_one] at h2
      have h3 := Nat.mul_le_mul_left rates.push hA.height
      omega
    have hcellsW : heap.cells.val.length ≤ W := by
      rw [← named.size_eq] at budget
      have := named.size_le hninv
      omega
    have hkey' : trail.key.val = c.prog.maxKey := by rw [htk.2.1]; exact hkey
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    refine spec_bind (place_room_spec henv hprep' trail.key hkey'
      (hpp0 ▸ hHas ep0 (List.mem_of_getElem? hep0))) ?_
    intro r1 hpr
    cases r1 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact limit ⟨hpr.1, placeRoomStop_work hW hE hle hcellsW hlt_es.le hep0 hpp0 hpr.2⟩
    | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hpr' : PlaceRoomOk c es p' heap := hpr
    obtain ⟨ep, hmem, hpp, side, r, np, heap1, hrun, hext1, hwf1, hcs1, hx, hinv1, hpost⟩ :=
      step_on_top named trail.keep hdet hE hEall hDB hNum hHas henv hpr' hninv hA hprep' hcur'
    rcases model.advance raw1 ctx heap memo trail.named p trail.keep es E p' W r np heap1
      active1 (henv.step hpr'.1).core side hE
      (gvCtxAgree (henv.step hpr'.1).core) (named.paths hninv) hle (named.found hninv)
      ⟨memoEntriesRep_of_memoRep hm,hA.ans.1⟩ hprep' hpr'.1
      henv.2.2.2.2.2.2.2.1 (by
        intro q o hit
        have := operandLen_mul_le hle hW.rows q
        simpa [operandLen_eq,hit] using this)
      (by have := hW.reads ep hmem; rw [hpp] at this; omega)
      (parts_room henv.2.2.1 (hpp0 ▸ hHas ep0 (List.mem_of_getElem? hep0))) hcellsW budget hW.requestIndex hW.program hNum
      ⟨ep,hmem,hpp⟩ hrun with ⟨advanced,ran,alive,unchanged⟩ | ⟨reason,next,partialHeap,cache,ran,_,_,stop⟩
    case inr =>
      simp [ran,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact failure stop
    rw [ran]
    simp only [bind_ok,uncurry]
    rw [← unchanged] at hsi1' hrTop
    have hext01 : HeapExtends heap0 heap1 := HeapSpec.heapExtends_trans hext0 hext1
    have hmlen : memo.entries.val.length = es.length := List.Forall₂.length_eq hm.1
    have hm1 := memoRep_mono' hext1 hm
    have hstacklen : (model.view raw).top.val = ps'.length + 1 := by
      have hl := hsi.2.1.length_eq
      simp only [stackOf, List.length_reverse, List.length_take, List.length_cons] at hl
      have := hok.1
      omega
    have hbase : (model.view advanced).top.val = ps'.length := by omega
    have htk1 : TrailKept named trail0 { trail with named := np } :=
      ⟨htk.1, htk.2.1, named.ext_trans htk.2.2 hx⟩
    match r, hpost with
    | .Err s, hpost =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine limit ⟨hpost.1, ?_⟩
      rcases hpost.2 with hreads | ⟨hfull, hfound⟩
      · refine lt_of_lt_of_le hreads ?_
        have := hW.reads ep hmem
        rw [hpp] at this
        exact this
      · have h1 := named.size_le hinv1
        have h2 := Nat.mul_le_mul_left rates.entry (Nat.sub_le_sub_right hlt_es.le es0.length)
        have h3 := Nat.mul_le_mul_left rates.push hA.height
        omega
    | .Ok (.Done rs o), ⟨rs', o', hout, hreads, hsd, hgr1⟩ =>
      have hnew : ∀ (i : Nat) (e : eval.outcome.Entry), memo.entries.val[i]? = some e →
          e.place ≠ p.place := by
        intro i e he hep
        obtain ⟨x, hx, hex⟩ := Lemma.Ir.forall₂_getElem? hm.1 he
        have hxp : x.place = p' := (placeRep_eq_iff hw hn hex.1 hprep').mp hep
        have hof := Memo.ofEntries_of_mem hA.ans.1 (List.mem_of_getElem? hx)
        rw [hxp, hnone] at hof
        cases hof
      have hes64 : es.length ≤ stepRoom := hpr'.2.1
      obtain ⟨m',published,hv,hix,hsadd⟩ := spec_imp_exists (Lemma.Bytes.push_slots_spec memo
        ({ place := p.place, outcome := o } : eval.outcome.Entry) hm.2.2 hnew
        (by rw [hmlen]; omega))
      obtain ⟨_,absent,rfl⟩ := spec_imp_exists (index_of_none hn hw hm hprep' hA.ans.1 hnone)
      simp only [bind_ok]
      refine spec_bind (model.record advanced memo { place := p.place, outcome := o } E.length m'
        alive (by rw [hmlen]; omega) absent published) ?_
      rintro ⟨result2,raw2,m2⟩ saved
      cases result2
      case Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact failure (model.failed_of_stop saved)
      dsimp only at saved ⊢
      obtain ⟨active2,same,eqMemo⟩ := saved
      subst m2
      simp only [uncurry,bind_ok]
      have hsi1h : StackInv named ctx c heap1 m' np (model.view raw2) ps' E.length := by
        rw [same]
        exact stackInv_mono hsi1' hext1 (by rw [hv]; exact List.prefix_append _ _) hx
      have hentry : EntryRep ctx.program.exprs.nodes.val heap1
          ({ place := p.place, outcome := o } : eval.outcome.Entry) ⟨p', o', rs'⟩ :=
        ⟨Lemma.Link.HeapSpec.heapExtends_place hext1 hprep', hout⟩
      have hA2 := Abs.done hE hA hsd
      have hmemo := memoRep_snoc hm1 hentry hv hix hA2.ans
      have hcost := valid.done (es ++ [(⟨p', o', rs'⟩ : Entry)]) hA2.ans
        (fun e he => hA2.sub e he) ⟨p', o', rs'⟩ (List.mem_append_right _ (by simp))
      simp only at hcost
      have hsn := supSum_snoc c es ⟨p', o', rs'⟩
      simp only at hsn
      have hgrow2 : heap1.cells.val.length + named.size trail0.named ≤
          heap0.cells.val.length + named.size np +
          rates.entry * ((es ++ [(⟨p', o', rs'⟩ : Entry)]).length - es0.length) +
            (supSum c (es ++ [(⟨p', o', rs'⟩ : Entry)]) - supSum c es0) +
            rates.push * ps'.length := by
        have hesl : es0.length ≤ es.length := by
          obtain ⟨new, hnew⟩ := hA.ext
          rw [hnew]; simp
        have h1 : (es ++ [(⟨p', o', rs'⟩ : Entry)]).length - es0.length =
            (es.length - es0.length) + 1 := by simp; omega
        rw [h1, hsn]
        simp only [List.length_cons, Nat.mul_succ] at hgrow ⊢
        generalize es.length - es0.length = n at hgrow ⊢
        omega
      have hmd2 : Lemma.Bytes.MemoDoubled m' :=
        henv.doubled.push hm.2.2 hv hsadd (by rw [hmlen]; omega)
      have henv2 := stepEnv_extend henv hext1 hwf1 hmemo hA2.ans hcs1 hmd2
      have hninv2 : named.Inv ctx c heap1
          (Memo.ofEntries (es ++ [(⟨p', o', rs'⟩ : Entry)])) np :=
        named.inv_mono hinv1 (HeapSpec.heapExtends_refl _) hwf1 (ofEntries_le_append es _)
      have hmeas : (E.length - (memo.entries.val ++ [({ place := p.place, outcome := o } :
            eval.outcome.Entry)]).length) * (E.length + 1) + (E.length - (model.view advanced).top.val) <
          (E.length - memo.entries.val.length) * (E.length + 1) + (E.length - (model.view raw).top.val) := by
        simp only [List.length_append, List.length_singleton, hmlen]
        have hk : (E.length - es.length) * (E.length + 1) =
            (E.length - (es.length + 1)) * (E.length + 1) + (E.length + 1) := by
          have : E.length - es.length = (E.length - (es.length + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]
        omega
      by_cases hkeep : trail.keep = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hkeep)]
        have hk0 : trail0.keep = true := by rw [← htk.1]; exact hkeep
        have hkl : trail.reads.val.length < Usize.max := by
          have := List.Forall₂.length_eq (hkept.1 hk0)
          omega
        have lt : trail.reads.val.length < E.length := by
          have := List.Forall₂.length_eq (hkept.1 hk0)
          omega
        refine spec_bind (retain hk0 raw2 trail.reads rs active2 lt hkl) ?_
        rintro ⟨kept,raw3,kept1⟩ stored
        cases kept
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact stored
        dsimp only at stored ⊢
        obtain ⟨active3,same3,hk1⟩ := stored
        rw [← same3] at hsi1h
        simp only [uncurry, bind_ok, spec_ok]
        refine ⟨active3, ⟨es ++ [⟨p', o', rs'⟩], ps', is', hext01, hgrow2, henv2, hA2, hsi1h,
          ⟨fun _ => ?_, fun h => by rw [hk0] at h; cases h⟩, htk1, hninv2⟩, ?_⟩
        · show List.Forall₂ _ kept1.val _
          rw [hk1]
          exact List.rel_append (keptRep_mono hext1 (hkept.1 hk0))
            (List.Forall₂.cons (hreads hkeep) List.Forall₂.nil)
        · unfold RunMeasure
          simpa only [hv,same3,same] using hmeas
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkeep)]
        simp only [spec_ok]
        have hk0 : trail0.keep = false := by rw [← htk.1]; simpa using hkeep
        refine ⟨active2, ⟨es ++ [⟨p', o', rs'⟩], ps', is', hext01, hgrow2, henv2, hA2, hsi1h,
          ⟨fun h => (by rw [hk0] at h; cases h), fun _ => hkept.2 hk0⟩, htk1, hninv2⟩, ?_⟩
        unfold RunMeasure
        simpa only [hv,same] using hmeas
    | .Ok (.Need q k'), ⟨πq, j, hq, hj, hA', hqnone, hqne, hcurk, hgr1⟩ =>
      step with index_of_none hn hwf1 hm1 hq hA.ans.1 hqnone as ⟨o1, ho1⟩
      subst ho1
      simp only [Option.isSome_none, Bool.false_eq_true,
        not_false_eq_true, massert_True, bind_ok]
      have hsi1h : StackInv named ctx c heap1 memo np (model.view advanced) ps' E.length :=
        stackInv_mono hsi1' hext1 (List.prefix_refl _) hx
      have hsp := same_place_spec hn hwf1 (Lemma.Link.HeapSpec.heapExtends_place hext1 hprep') hq
      step with hsp as ⟨b3, hb3⟩
      have hb3f : b3 = false := by
        cases b3 with
        | false => rfl
        | true => exact absurd (hb3.mp rfl).symm hqne
      subst hb3f
      simp only [Bool.false_eq_true, not_false_eq_true, massert_True, bind_ok]
      have hhgt := hA'.height
      simp only [List.length_cons] at hhgt
      refine spec_bind (model.schedule advanced E.length { p with cursor := k' } alive hsi1h.1
        (by omega)) ?_
      rintro ⟨result2,raw2⟩ scheduled2
      cases result2
      case Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact failure (model.failed_of_stop scheduled2)
      dsimp only at scheduled2 ⊢
      obtain ⟨active2,hs2ok,hs2top,hs2⟩ := scheduled2
      simp [uncurry]
      refine spec_bind (model.schedule raw2 E.length { place := q, cursor := 0#usize } active2
        hs2ok (by omega)) ?_
      rintro ⟨result3,raw3⟩ scheduled3
      cases result3
      case Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact failure (model.failed_of_stop scheduled3)
      dsimp only at scheduled3 ⊢
      obtain ⟨active3,hs3ok,hs3top,hs3⟩ := scheduled3
      simp [uncurry]
      have hgrow2 : heap1.cells.val.length + named.size trail0.named ≤
          heap0.cells.val.length + named.size np +
          rates.entry * (es.length - es0.length) + (supSum c es - supSum c es0) +
            rates.push * (πq :: p' :: ps').length := by
        simp only [List.length_cons, Nat.mul_succ] at hgrow ⊢
        generalize es.length - es0.length = n at hgrow ⊢
        omega
      refine ⟨active3, ⟨es, πq :: p' :: ps', j :: i0 :: is', hext01, hgrow2,
        stepEnv_extend henv hext1 hwf1 hm1 hA.ans hcs1 henv.doubled, hA',
        stackInv_push2 (p := { p with cursor := k' }) (q := { place := q, cursor := 0#usize })
          hsi1h (Lemma.Link.HeapSpec.heapExtends_place hext1 hprep') hcurk hq (named.cursor_start _ _ _ _ _ _) hs2 hs3ok hs3,
        keptOk_mono hext1 hkept, htk1, hinv1⟩, ?_⟩
      unfold RunMeasure
      simp only []
      omega

end Lemma.Machine
