module
public import Proofs.Machine.ExplainWalk
public import Proofs.Unbounded.ExplainHeld
public import Proofs.Unbounded.ExplainWalkReads

/-! The loop of `explain_place` (`Lemma.Machine.walk_spec`), with the stop for the indices said of
what the call holds (`ExplainHeld`) and not of the work of the answer. The loop stops for the
indices at two checks: `place_room` before the rule of an entry, in the heap of the visit, and the
rule of the entry, in the heap that the rule leaves. Each is the heap that the loop returns. Every
other stop is one of the work stack. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine Lemma.Machine.OrderKeys

variable {S : Type} {ops : eval.stacks.WorkStack S}
    {ix : plan.typing.Slot S Usize}

/-- What the walk of `explain_place` returns: a heap that extends the first, and the trace of the
entries reached; or a stop. A stop is for the indices at a check of room, with what the memo and
the returned heap hold at the check (`ExplainHeld`), or it is a stop of the work stack
(`blocked`). -/
def HeldOut (ctx : eval.context.Ctx) (c : Ctx) (es : List Entry)
    (h0 : eval.heap.Heap) (π : Place) (work : WorkModel ops)
    (blocked : eval.storage.Stop → Prop)
    (r : core.result.Result eval.machine.Trace eval.storage.Stop × eval.heap.Heap × S) : Prop :=
  HeapExtends h0 r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
    match r.1 with
    | .Err reason => (reason = .Index ∧ ExplainHeld c es r.2.1) ∨ blocked reason
    | .Ok t => work.live r.2.2 ∧ CellsSmall r.2.1 ∧ TraceValid ctx c es π r.2.1 t

/-- The loop of `explain_place` from a state of the walk: it gives the trace of the entries
reached, or it stops as `HeldOut` says. -/
theorem walk_held {named : NamedModel} {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (work : WorkModel ops)
    {blocked : eval.storage.Stop → Prop}
    (failure : ∀ {reason}, work.failed es W reason → blocked reason)
    (position : Keeps work ix es.length blocked)
    (operands : Keeps work ops.plantypingSlotSelfVecPlaceInst es.length blocked)
    (heap : eval.heap.Heap) (stack : S) (trail : eval.machine.Trail) (sn : eval.outcome.Memo)
    (indices : alloc.vec.Vec Usize) (reads : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (active : work.live stack)
    (hq : WalkInv named ctx c memo es h0 π (heap,trail,sn,indices,reads,work.view stack)) :
    eval.machine.explain_place_loop ops ix ctx.program ctx.annotations ctx.tables ctx.request
      heap memo.entries memo.slots stack trail sn indices reads
      ⦃ r => HeldOut ctx c es h0 π work blocked r ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hroom := F.room
  unfold eval.machine.explain_place_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × S × eval.machine.Trail × eval.outcome.Memo ×
      alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) =>
      es.length - q.2.2.2.2.1.val.length)
    (inv := fun q => work.live q.2.1 ∧ WalkInv named ctx c memo es h0 π
      (q.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,work.view q.2.1))
  · rintro ⟨heap,st,trail,sn,indices,reads_of⟩
      ⟨live,D, S, hW, hext, hw, hcs, hlen, hind, hro, hcl, hre, hrt, hkey, hninv⟩
    dsimp only at hW hext hw hcs hlen hind hro hcl hre hrt hkey hninv ⊢
    have hDl : indices.val.length = D.length := by rw [← hind, List.length_map]
    have hDS : (D ++ S).length ≤ es.length := Lemma.Link.HeapSpec.nodup_length_le_of_lt hW.2.2.2.1 hW.2.2.2.2.1
    have hSl : S.length = (work.view st).top.val := by
      rw [← List.Forall₂.length_eq hW.2.2.1, stackOf_length hW.2.1]
    unfold eval.machine.explain_place_loop.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    have hmemo : eval.outcome.Memo.mk memo.entries memo.slots = memo := rfl
    simp only [hctx, hmemo]
    step with work.is_idle st as ⟨b, hb⟩
    by_cases hbt : b = true
    · subst hbt
      have hb' : (work.view st).top.val = 0 := by simpa using hb.symm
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
      have hne : (work.view st).top.val ≠ 0 := by
        intro h0
        have : (false = decide ((work.view st).top.val = 0)) := hb
        simp [h0] at this
      obtain ⟨hseen, hok, hstk, hnd, hbd, hdbl⟩ := hW
      step with work.take st es.length live hok hne as ⟨p, st1, active1, hr1, hr2, hr3⟩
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
          have held : s = .Index ∧ ExplainHeld c es heap :=
            ⟨hpr.1, ExplainHeld.room (List.mem_of_getElem? hj) hpr.2⟩
          have hout : HeldOut ctx c es h0 π work blocked (.Err s, heap, st1) :=
            ⟨hext, hw, Or.inl held⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hpr' : PlaceRoomOk c es e.place heap := hpr
        have hsmall : es.length ≤ stepRoom := hpr'.2.1
        obtain ⟨side, r, np, heap1, hrun, hext1, hw1, hcs1, hx1, hinv1, hpost⟩ :=
          explain_step named F.allE F.db F.num F.has henv hj hpr' hninv hpe
        rcases work.advance st1 ctx heap memo trail.named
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
          exact ⟨HeapSpec.heapExtends_trans hext ext,partialValid,Or.inr (failure stop)⟩
        rw [ran]
        simp only [bind_ok,uncurry]
        have hext01 : HeapExtends h0 heap1 := HeapSpec.heapExtends_trans hext hext1
        match r, hpost with
        | .Err s, hpost =>
          have held : s = .Index ∧ ExplainHeld c es heap1 := by
            refine ⟨hpost.1, ?_⟩
            rcases hpost.2 with hreads | ⟨hfull, -⟩
            · exact ExplainHeld.rule (List.mem_of_getElem? hj) hreads
            · exact ExplainHeld.cells hfull
          have hout : HeldOut ctx c es h0 π work blocked (.Err s, heap1, advanced) :=
            ⟨hext01, hw1, Or.inl held⟩
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using hout
        | .Ok (.Need q' k'), hpost => exact hpost.elim
        | .Ok (.Done rs o), ⟨hrs, hlen1⟩ =>
        simp only [bind_ok]
        have hW1 : Lemma.Machine.Walk memo.entries.val es.length sn (work.view st1) (D ++ [j]) S1 :=
          ⟨seenRep_congr hseen hjD, ⟨by rw [hr1]; have := hok.1; omega, by rw [hr1]; exact hok.2⟩,
            hstk1, hnd', fun k hk => hbd k ((hjD k).mpr hk), hdbl⟩
        have hreach : Reached es π e.place := hre j (by simp) e hj
        rw [← unchanged] at hW1
        refine spec_bind (walk_reads_held F work failure hsmall hext01 hw1 hj hreach rs hrs
          (D ++ [j]) S1 sn advanced alive hW1) ?_
        rintro ⟨queued,sn2,st2⟩ post
        cases queued
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,Or.inr post⟩
        dsimp only at post ⊢
        obtain ⟨live2,N,hW2,hcov2,hreN⟩ := post
        simp only [uncurry, bind_ok]
        refine spec_bind (position st2 indices i live2 (by omega) (by omega)) ?_
        rintro ⟨stored,st3,indices1⟩ saved
        cases stored
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,Or.inr saved⟩
        dsimp only at saved ⊢
        obtain ⟨live3,same3,hind1⟩ := saved
        simp only [uncurry, bind_ok]
        have hrl := List.Forall₂.length_eq hro
        refine spec_bind (operands st3 reads_of rs live3 (by omega) (by omega)) ?_
        rintro ⟨kept,st4,reads_of1⟩ saved
        cases kept
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact ⟨hext01,hw1,Or.inr saved⟩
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

end Lemma.Unbounded
