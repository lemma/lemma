module
public import Proofs.MultiRangeSweep

/-! All remaining coordinates must intersect in a composite sweep. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir Ir.Execution Lemma.Link.Merge

def KdIntervals (rl : List (Instance × List Value)) (ms : List Usize)
    (x y : Nat) : Prop :=
  ∀ p ∈ ms, PartsConflict (kdPart rl p.val x) (kdPart rl p.val y)

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M} {limit : Nat}

theorem kd_remaining_overlap (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (rl : List (Instance × List Value))
    (a b ranges : Slice Usize) (x y : Nat)
    (ha : List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) (kdKeyOf rl x))
    (hb : List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) (kdKeyOf rl y))
    (ne : 0 < ranges.val.length)
    (coordinates : ∀ p ∈ ranges.val, KdRowAt rows rl p.val x ∧ KdRowAt rows rl p.val y)
    (live : c.Live limit prior state) :
    eval.keyed.remaining_overlap c.limbs heap a b ranges state ⦃ r =>
      c.Post limit prior (fun ok => ok = true ↔ KdIntervals rl (ranges.val.drop 1) x y) r ⦄ := by
  let check := fun n => KdIntervals rl ((ranges.val.take n).drop 1) x y
  have next : ∀ (k : Nat) (lt : k < ranges.val.length), 1 ≤ k → (check (k+1) ↔ check k ∧
      PartsConflict (kdPart rl ranges.val[k].val x) (kdPart rl ranges.val[k].val y)) := by
    intro k lt pos
    unfold check KdIntervals
    rw [List.take_add_one, List.getElem?_eq_getElem lt, List.drop_append_of_le_length (by simp; omega)]
    simp [or_imp, forall_and]
  unfold eval.keyed.remaining_overlap eval.keyed.remaining_overlap_loop
  apply loop.spec_decr_nat
    (measure := fun (s : M × Bool × Usize) => ranges.val.length - s.2.2.val)
    (inv := fun s => c.Live limit prior s.1 ∧ 1 ≤ s.2.2.val ∧ s.2.2.val ≤ ranges.val.length ∧
      (s.2.1 = true ↔ check s.2.2.val))
  · rintro ⟨host,overlap,k⟩ ⟨current,pos,le,valid⟩
    simp only at current pos le valid ⊢
    unfold eval.keyed.remaining_overlap_loop.body
    dsimp only
    split_ifs with ok lt
    · have hk : k.val < ranges.val.length := by scalar_tac
      step as ⟨p,hp⟩
      have coords := coordinates p (by rw [hp]; exact List.getElem_mem hk)
      have stepCheck := next k.val hk pos
      rw [← hp, ← valid, ok, and_iff_right rfl] at stepCheck
      step with kd_part_rep ha p coords.1.2.1 as ⟨i,hi⟩
      step with kd_kind_and_start_spec heap i _ nodes hi coords.1.2.2 as ⟨ka,sa,v,u,hv,hu,su,ku⟩
      step with kd_part_rep hb p coords.2.2.1 as ⟨j,hj⟩
      step with kd_kind_and_start_spec heap j _ nodes hj coords.2.2.2 as ⟨kb,sb,w,t,hw,ht,st,kt⟩
      rw [kd_intersection su st, ← ku, ← kt] at stepCheck
      split_ifs with same
      · obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
          (kd_ends_before_spec heap i sb _ w t nodes hi hw ht coords.1.2.2 current)
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        cases res with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Post] using post
        | Ok stop =>
          obtain ⟨ready,hstop⟩ := post
          simp only [bind_ok]
          rw [same, and_iff_right rfl, ← hstop] at stepCheck
          split_ifs with ended
          · step as ⟨k1,hk1⟩
            exact ⟨ready,by omega,by omega,by simp [hk1, stepCheck, ended],by omega⟩
          · obtain ⟨⟨res,s1⟩,call1,post1⟩ := spec_imp_exists
              (kd_ends_before_spec heap j sa _ v u nodes hj hv hu coords.2.2.2 ready)
            simp only [call1,uncurry,bind_ok]
            cases res with
            | Err reason =>
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,SortHost.Post] using post1
            | Ok before =>
              obtain ⟨there,hbefore⟩ := post1
              step as ⟨k1,hk1⟩
              exact ⟨there,by omega,by omega,by simp [hk1,stepCheck,ended,← hbefore],by omega⟩
      · have diff : ka.val ≠ kb.val := fun eq => same (UScalar.eq_of_val_eq eq)
        step as ⟨k1,hk1⟩
        exact ⟨current,by omega,by omega,by simp [hk1,stepCheck,diff],by omega⟩
    · have eq : k.val = ranges.val.length := by scalar_tac
      rw [spec_ok]
      exact ⟨current,by simpa [check,eq] using valid⟩
    · rw [spec_ok]
      refine ⟨current,fun h => False.elim (ok h),fun all => valid.mpr ?_⟩
      intro p hp
      exact all p (by
        rw [← List.take_append_drop k.val ranges.val, List.drop_append_of_le_length (by simp; omega)]
        exact List.mem_append_left _ hp)
  · exact ⟨live,by simp,by exact ne,by unfold check; rw [List.drop_eq_nil_of_le (by simp)]; simp [KdIntervals]⟩

end Lemma.Proofs
