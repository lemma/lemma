module
public import Proofs.Machine.ExplainReads

/-! Replay the reached places with the same work stack that checks each
new dependency. The two retained buffers grow in visit order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine.OrderKeys

variable {S : Type} {ops : eval.stacks.WorkStack S}
    {ix : plan.typing.Slot S Usize}

def VisitOut (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry)
    (h0 : eval.heap.Heap) (π : Place) (W : Nat) (model : VisitModel ops ix es W)
    (r : core.result.Result eval.machine.Trace eval.storage.Stop × eval.heap.Heap × S) : Prop :=
  HeapExtends h0 r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
    match r.1 with
    | .Err reason => model.blocked reason
    | .Ok t => model.work.live r.2.2 ∧ CellsSmall r.2.1 ∧ TraceValid ctx c es π r.2.1 t

theorem walk_spec {named : NamedModel} {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (model : VisitModel ops ix es W)
    (heap : eval.heap.Heap) (stack : S) (trail : eval.machine.Trail) (sn : eval.outcome.Memo)
    (indices : alloc.vec.Vec Usize) (reads : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (active : model.work.live stack)
    (hq : WalkInv named ctx c memo es h0 π (heap,trail,sn,indices,reads,model.work.view stack)) :
    eval.machine.explain_place_loop ops ix ctx.program ctx.annotations ctx.tables ctx.request
      heap memo.entries memo.slots stack trail sn indices reads
      ⦃ r => VisitOut ctx c es h0 π W model r ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hroom := F.room
  unfold eval.machine.explain_place_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × S × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) =>
      es.length - q.2.2.2.2.1.val.length)
    (inv := fun q => model.work.live q.2.1 ∧ WalkInv named ctx c memo es h0 π
      (q.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,model.work.view q.2.1))
  · rintro ⟨heap,st,trail,sn,indices,reads_of⟩
      ⟨live,D, S, hW, hext, hw, hcs, hlen, hind, hro, hcl, hre, hrt, hkey, hninv⟩
    dsimp only at hW hext hw hcs hlen hind hro hcl hre hrt hkey hninv ⊢
    have hDl : indices.val.length = D.length := by rw [← hind, List.length_map]
    have hDS : (D ++ S).length ≤ es.length := Lemma.Link.HeapSpec.nodup_length_le_of_lt hW.2.2.2.1 hW.2.2.2.2.1
    have hSl : S.length = (model.work.view st).top.val := by
      rw [← List.Forall₂.length_eq hW.2.2.1, stackOf_length hW.2.1]
    unfold eval.machine.explain_place_loop.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    have hmemo : eval.outcome.Memo.mk memo.entries memo.slots = memo := rfl
    simp only [hctx, hmemo]
    step with model.work.is_idle st as ⟨b, hb⟩
    by_cases hbt : b = true
    · subst hbt
      have hb' : (model.work.view st).top.val = 0 := by simpa using hb.symm
      have hS : S = [] := List.length_eq_zero_iff.mp (by omega)
      subst hS
      simp only [ite_true]
      simp only [List.append_nil] at hW hcl hre hrt
      have hDnd : D.Nodup := by simpa using hW.2.2.2.1
      have hDlt : ∀ j ∈ D, j < es.length := by simpa using hW.2.2.2.2.1
      rw [spec_ok]
      refine ⟨hext, hw, live, hcs, ?_, ?_, ?_⟩
      · exact hDl.le.trans (by simpa using hDS)
      · dsimp only
        rw [hind]
        exact hro
      intro order hperm hsorted
      dsimp only at hperm hsorted ⊢
      have hD : (List.range indices.val.length).map
          (fun t : Nat => (indices.val[t]?.getD 0#usize).val) = D := by
        rw [← hind]
        apply List.ext_getElem (by simp)
        intro t h1 h2
        simp at h1
        simp [List.getElem?_eq_getElem h1]
      have hisP : (order.map (keyOf indices.val)).Perm D := by
        have : order.map (keyOf indices.val) = (order.map (·.val)).map
            (fun t : Nat => (indices.val[t]?.getD 0#usize).val) := by
          rw [List.map_map]; rfl
        rw [this, ← hD]
        exact hperm.map _
      have hmem : ∀ k, k ∈ order.map (keyOf indices.val) ↔ k ∈ D := fun k => hisP.mem_iff
      have hsortle : (order.map (keyOf indices.val)).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr hsorted
      have hsortlt : (order.map (keyOf indices.val)).Pairwise (· < ·) :=
        (hsortle.and (hisP.nodup_iff.mpr hDnd)).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
      refine ⟨explainLaw_of_indices hA (fun k hk => hDlt k ((hmem k).mp hk)) hsortlt ?_ ?_ ?_,
        entriesAt_sublist hsortlt⟩
      · obtain ⟨k, hk, hke⟩ := hrt
        exact ⟨k, (hmem k).mpr hk, hke⟩
      · intro k hk e he r hr
        obtain ⟨j, hj, hje⟩ := hcl k ((hmem k).mp hk) e he r hr
        exact ⟨j, (hmem j).mpr hj, hje⟩
      · intro k hk e he
        exact hre k ((hmem k).mp hk) e he
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ite_false]
      have hne : (model.work.view st).top.val ≠ 0 := by
        intro h0
        have : (false = decide ((model.work.view st).top.val = 0)) := hb
        simp [h0] at this
      obtain ⟨hseen, hok, hstk, hnd, hbd, hdbl⟩ := hW
      step with model.work.take st es.length live hok hne as ⟨p, st1, active1, hr1, hr2, hr3⟩
      rw [hr3] at hstk
      obtain ⟨S1, j, rfl, hstk1, hpj⟩ := forall₂_snoc_inv hstk
      have hDlt : D.length < es.length := by
        simp only [List.length_append, List.length_singleton] at hDS; omega
      step with MemoSpec.index_of_spec memo p.place F.env.2.2.2.2.2.1.2.2 as ⟨o, ho⟩
      cases o with
      | none =>
        exfalso
        obtain ⟨x, hx, hxp⟩ := hpj
        exact ho j x hx hxp
      | some i =>
        dsimp only
        obtain ⟨x, hx, hxp⟩ := ho
        have hm := walk_memo F hext
        have hij : i.val = j := by
          obtain ⟨y, hy, hyp⟩ := hpj
          exact memo_index_unique hn hw hm hA.1 hx hy (hxp.trans hyp.symm)
        obtain ⟨e, hj, hpe, -⟩ := walk_entry F hext hpj
        have hjD : ∀ k, k ∈ D ++ (S1 ++ [j]) ↔ k ∈ D ++ [j] ++ S1 := by
          intro k; simp only [List.mem_append, List.mem_singleton]; tauto
        have hnd' : (D ++ [j] ++ S1).Nodup := by
          refine (List.Perm.nodup_iff ?_).mp hnd
          rw [List.append_assoc]
          exact List.Perm.append_left D List.perm_append_comm
        have hc : costAt c es j = explCost c e := by simp [costAt, hj]
        have hsum : ((D ++ [j]).map (costAt c es)).sum ≤ (es.map (explCost c)).sum :=
          cost_sub_le es (explCost c) (List.nodup_append.mp hnd').1
            (fun k hk => hbd k ((hjD k).mpr (List.mem_append_left _ hk)))
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hc] at hsum
        have supplyPart : suppliedCost c e.place ≤ explCost c e := by unfold explCost; omega
        have henv : AnswerEnv ctx heap c memo es :=
          stepEnv_extend F.env hext hw hm hA hcs F.env.doubled
        have hsz := named.size_le hninv
        have hcellsW : heap.cells.val.length ≤ W := by omega
        refine spec_bind (place_room_spec henv hpe trail.key hkey
          (F.has e (List.mem_of_getElem? hj))) ?_
        intro r1 hpr
        cases r1 with
        | Err s =>
          have hst : Stopped W s :=
            ⟨hpr.1, placeRoomStop_work F.work hA (fun _ _ h => h) hcellsW le_rfl hj rfl hpr.2⟩
          have hout : VisitOut ctx c es h0 π W model (.Err s, heap, st1) := ⟨hext, hw, model.size hst⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hpr' : PlaceRoomOk c es e.place heap := hpr
        have hsmall : es.length ≤ stepRoom := hpr'.2.1
        obtain ⟨side, r, np, heap1, hrun, hext1, hw1, hcs1, hx1, hinv1, hpost⟩ :=
          explain_step named F.allE F.db F.num F.has henv hj hpr' hninv hpe
        rcases model.work.advance st1 ctx heap memo trail.named
          {place := p.place, cursor := 0#usize} true es es e.place W r np heap1 active1 (henv.step hpr'.1).core side hA
          (gvCtxAgree (henv.step hpr'.1).core) (named.paths hninv) (fun _ _ hit => hit) (named.found hninv)
          ⟨memoEntriesRep_of_memoRep hm,hA.1⟩ hpe hpr'.1 hcs
          (by
            intro q o hit
            have := operandLen_mul_le (es := es) (fun _ _ lookup => lookup) F.work.rows q
            simpa [operandLen_eq,hit] using this)
          ((Nat.le_add_left _ _).trans (F.work.reads e (List.mem_of_getElem? hj)))
          (parts_room henv.2.2.1 (F.has e (List.mem_of_getElem? hj))) hcellsW
          (by rw [← named.size_eq]; omega) F.work.requestIndex F.work.program F.num
          ⟨e,List.mem_of_getElem? hj,rfl⟩ hrun with
          ⟨advanced,ran,alive,unchanged⟩ | ⟨reason,next,partialHeap,cache,ran,ext,partialValid,stop⟩
        case inr =>
          simp [ran,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨HeapSpec.heapExtends_trans hext ext,partialValid,model.step stop⟩
        rw [ran]
        simp only [bind_ok,uncurry]
        have hext01 : HeapExtends h0 heap1 := HeapSpec.heapExtends_trans hext hext1
        match r, hpost with
        | .Err s, hpost =>
          have hst : Stopped W s := by
            refine ⟨hpost.1, ?_⟩
            rcases hpost.2 with hreads | ⟨hfull, hfound⟩
            · have := F.work.reads e (List.mem_of_getElem? hj)
              omega
            · have := named.size_le hinv1
              omega
          have hout : VisitOut ctx c es h0 π W model (.Err s, heap1, advanced) := ⟨hext01, hw1, model.size hst⟩
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | .Ok (.Need q' k'), hpost => exact hpost.elim
        | .Ok (.Done rs o), ⟨hrs, hlen1⟩ =>
        simp only [bind_ok]
        have hW1 : Walk memo.entries.val es.length sn (model.work.view st1) (D ++ [j]) S1 :=
          ⟨seenRep_congr hseen hjD, ⟨by rw [hr1]; have := hok.1; omega, by rw [hr1]; exact hok.2⟩,
            hstk1, hnd', fun k hk => hbd k ((hjD k).mpr hk), hdbl⟩
        have hreach : Reached es π e.place := hre j (by simp) e hj
        rw [← unchanged] at hW1
        refine spec_bind (walk_reads_spec F model hsmall hext01 hw1 hj hreach rs hrs
          (D ++ [j]) S1 sn advanced alive hW1) ?_
        rintro ⟨queued,sn2,st2⟩ post
        cases queued
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,post⟩
        dsimp only at post ⊢
        obtain ⟨live2,N,hW2,hcov2,hreN⟩ := post
        simp only [uncurry, bind_ok]
        refine spec_bind (model.position st2 indices i live2 (by omega) (by omega)) ?_
        rintro ⟨stored,st3,indices1⟩ saved
        cases stored
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,saved⟩
        dsimp only at saved ⊢
        obtain ⟨live3,same3,hind1⟩ := saved
        simp only [uncurry, bind_ok]
        have hrl := List.Forall₂.length_eq hro
        refine spec_bind (model.operands st3 reads_of rs live3 (by omega) (by omega)) ?_
        rintro ⟨kept,st4,reads_of1⟩ saved
        cases kept
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,saved⟩
        dsimp only at saved ⊢
        obtain ⟨live4,same4,hro1⟩ := saved
        rw [← same3, ← same4] at hW2
        simp only [uncurry, bind_ok, spec_ok]
        refine ⟨live4,⟨D ++ [j], S1 ++ N, hW2, hext01, hw1, hcs1, ?_, ?_, ?_, ?_, ?_, ?_, hkey,
          hinv1⟩, ?_⟩
        · dsimp only
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hc]
          omega
        · rw [hind1, List.map_append, hind, List.map_singleton, hij]
        · rw [hro1]
          refine List.rel_append (hro.imp fun rs' k ⟨e', he', hrs'⟩ =>
            ⟨e', he', placesMono hext1 hrs'⟩) (List.Forall₂.cons ⟨e, hj, hrs⟩ List.Forall₂.nil)
        · intro k hk e' he' r hr
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨j0, hj0, hj0e⟩ := hcl k hk e' he' r hr
            refine ⟨j0, ?_, hj0e⟩
            simp only [List.mem_append, List.mem_singleton] at hj0 ⊢
            tauto
          · simp only [List.mem_singleton] at hk
            subst hk
            rw [hj] at he'
            cases he'
            exact hcov2 r hr
        · intro k hk e' he'
          have : k ∈ D ++ (S1 ++ [j]) ∨ k ∈ N := by
            simp only [List.mem_append, List.mem_singleton] at hk ⊢
            tauto
          rcases this with hk | hk
          · exact hre k hk e' he'
          · exact hreN k hk e' he'
        · obtain ⟨k, hk, hke⟩ := hrt
          refine ⟨k, ?_, hke⟩
          simp only [List.mem_append, List.mem_singleton] at hk ⊢
          tauto
        · rw [hind1, List.length_append, List.length_singleton]
          omega
  · exact ⟨active,hq⟩

/-- `explain_place` on the memo of an answer for every place of the request and a place with an
entry gives the entries reached from the place, each with its reads, as an explanation
(`ExplainLaw`), or reports the first storage failure. -/
theorem trace_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (model : VisitModel ops ix es W)
    (stack : S) (active : model.work.live stack)
    (empty : eval.stacks.PlaceStack.new = ok (model.work.view stack)) (root : eval.outcome.Place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val h0 root π) (hπ : HasEntry es π) :
    eval.machine.explain_place ops ix ctx h0 memo root stack ⦃ r => VisitOut ctx c es h0 π W model r ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hw0 : WfHeap ctx.program.exprs.nodes.val h0 := F.env.2.1.2.2.1
  have hm0 : MemoRep c ctx.program.exprs.nodes.val h0 memo es := F.env.2.2.2.2.2.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm0.1
  have hsmall : 2 * es.length ≤ Usize.max := by
    have h1 : 2 * memo.entries.val.length ≤ memo.slots.val.length := F.env.doubled.1
    have h2 := memo.slots.property
    rw [hvl] at h1
    scalar_tac
  unfold eval.machine.explain_place
  rw [run_room_ok F.env.1 F.env.2.2.1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with trail_new_spec named F.env.1 (Memo.ofEntries es) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  have fresh := stack_new
  rw [empty,spec_ok] at fresh
  obtain ⟨hst0,htop0,hitems0⟩ := fresh
  obtain ⟨seen0,create,hs0,hs0x,hs0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  refine spec_bind (model.work.beginMemo stack 0#usize es.length seen0 active (by simp) create) ?_
  rintro ⟨opened,st0⟩ ready
  cases opened
  case Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨HeapSpec.heapExtends_refl _,hw0,model.start ready⟩
  dsimp only at ready ⊢
  rename_i opened
  obtain ⟨same,live,aligned⟩ := ready
  subst opened
  simp only [uncurry, bind_ok]
  step with MemoSpec.index_of_spec memo root hm0.2.2 as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨e, he, hep⟩ := hπ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨x, hx, hxe⟩ := Lemma.Link.forall₂_getElem?' hm0.1 hi
    have hpx : PlaceRep ctx.program.exprs.nodes.val h0 x.place π := hep ▸ hxe.1
    exact ho i x hx ((placeRep_eq_iff hw0 hn hpx hroot).mpr rfl)
  | some i0 =>
    dsimp only
    obtain ⟨x, hx, hxr⟩ := ho
    have hat : RustAt memo.entries.val root i0.val := ⟨x, hx, hxr⟩
    obtain ⟨e0, he0, hpe0, -⟩ := walk_entry F (HeapSpec.heapExtends_refl _) hat
    have he0π : e0.place = π := placeFun hpe0 hroot
    have hi0 : i0.val < es.length := by rw [← hvl]; exact (List.getElem?_eq_some_iff.mp hx).1
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx, bind_ok]
    refine spec_bind (model.publish st0 live seen0 x hs0x (fun i y hy => by simp [hs0] at hy)
      (by rw [hs0]; simp; omega) (by rw [hs0]; simp; omega)) ?_
    rintro ⟨saved,recorded,seen1⟩ post
    cases saved
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨HeapSpec.heapExtends_refl _,hw0,post⟩
    dsimp only at post ⊢
    obtain ⟨available,same,hs1,hs1x,hs1s⟩ := post
    simp only [uncurry,bind_ok]
    have hdb0 : Lemma.Bytes.MemoDoubled seen0 := by
      unfold Lemma.Bytes.MemoDoubled
      rw [hs0, hs0s]
      exact Lemma.Bytes.doubled_new
    have hdb1 : Lemma.Bytes.MemoDoubled seen1 :=
      hdb0.push hs0x hs1 hs1s (by rw [hs0]; simp; omega)
    rw [← aligned, ← same] at hst0 htop0 hitems0
    have hok0 : StackOk (model.work.view recorded) es.length :=
      ⟨by simp [htop0], by simp [hitems0]⟩
    refine spec_bind (model.work.schedule recorded es.length { place := root, cursor := 0#usize }
      available hok0 (by omega)) ?_
    rintro ⟨queued,st1⟩ post
    cases queued
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨HeapSpec.heapExtends_refl _,hw0,model.stop post⟩
    dsimp only at post ⊢
    obtain ⟨live1,hok1,htop1,hstk1⟩ := post
    simp only [uncurry,bind_ok]
    refine walk_spec F model h0 st1 trail seen1
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place)) live1 ?_
    refine ⟨[], [i0.val], ⟨⟨hs1x, [i0.val], ?_, List.nodup_singleton _, fun j => Iff.rfl⟩, hok1,
      ?_, List.nodup_singleton _, ?_, hdb1⟩, HeapSpec.heapExtends_refl _, hw0,
      F.env.2.2.2.2.2.2.2.1,
      by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp, ?_, ?_, hkey, hninv⟩
    · rw [hs1, hs0]
      exact List.Forall₂.cons hx List.Forall₂.nil
    · rw [hstk1, hst0]
      exact List.Forall₂.cons hat List.Forall₂.nil
    · intro j hj
      simp only [List.nil_append, List.mem_singleton] at hj
      subst hj
      exact hi0
    · intro k hk e he
      simp only [List.nil_append, List.mem_singleton] at hk
      subst hk
      rw [he0] at he
      cases he
      rw [he0π]
      exact Reached.here
    · exact ⟨i0.val, by simp, e0, he0, he0π⟩

end Lemma.Machine
