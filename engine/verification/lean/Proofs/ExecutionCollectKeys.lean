module
public import Proofs.ExecutionKeyScan

/-! The collection pass stores one item per list element. Distinct visits
to an instance share its heap representation and keep their own reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {bound : Nat}
    {ctx : context.Ctx} {memo : outcome.Memo} {c : Ctx} {es : List Entry}

namespace KeyScanHost

theorem collect_loop {state : M} {prior : List Event} (b : KeyScanHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnv ctx h c memo es) (small : h.cells.val.length ≤ bound)
    {v n j : Usize} {x : Value} {ts : List Ir.Thunk}
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (rows : x.asList? = some ts) (len : n.val = ts.length)
    {pl reads : alloc.vec.Vec outcome.Place} {items final : alloc.vec.Vec steps_lists.Item}
    {rs : List Place} {os : List Outcome}
    (scan : listScan c (Memo.ofEntries es) (ts.drop j.val) = .done rs os)
    (count : items.val.length = j.val)
    (size : pl.val.length + rs.length ≤ 1 + ts.length * (c.prog.maxKey + 1))
    (fits : pl.val.length + rs.length ≤ Usize.max)
    (ordinary : steps_lists.collect_keys_loop directElement directItems ctx.program ctx.annotations
      ctx.tables ctx.request h memo v n pl () items j = ok (.Ok (reads,final),h,())) :
    ∃ writes, KeyScanCost bound ts.length c.prog.maxKey writes ∧ ∃ next,
      let call := steps_lists.collect_keys_loop (steps_lists.KeyBuffer.Blanket host)
        (plan.typing.Slot.Blanket steps_lists.Item host) ctx.program ctx.annotations ctx.tables
        ctx.request h memo v n pl state items j
      (call = ok (.Ok (reads,final),h,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, call = ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.collect_keys_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [steps_lists.collect_keys_loop.body] at ordinary ⊢
  by_cases more : j < n
  case neg =>
    simp [more] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [more,ordinary],by simpa using here,by simpa using paid⟩⟩
  have lt : j.val < ts.length := by scalar_tac
  rw [List.drop_eq_getElem_cons lt] at scan
  simp only [listScan] at scan
  obtain ⟨rs1,os1,rs2,os2,hS,hR,rfl,rfl⟩ := kscan_seq_done scan
  rcases element_read_char env v j x ts value rows lt with ⟨stuck,_⟩ | result
  · rw [hS] at stuck; cases stuck
  obtain ⟨_,read,er,h1,rfl,_,post⟩ := spec_imp_exists result
  rw [hS] at post
  cases er with
  | Need => exact post.elim
  | Got ps item =>
    obtain ⟨eqH,rel,_⟩ := post
    subst h1
    obtain ⟨first,cost1,start,⟨call,here1,paid1⟩ | ⟨reason,failed,stop⟩⟩ :=
      b.element_read width here paid env small value rows lt read
    case inr =>
      refine ⟨_,.element cost1,start,.inr ⟨reason,?_,stop⟩⟩
      simp [more,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [List.length_append] at size fits
    obtain ⟨_,extend,pl',rfl,data⟩ := spec_imp_exists
      (direct_append outcome.Place.Insts.CoreMarkerCopy pl ps (by rw [rel.length_eq]; omega))
    have len' : pl'.val.length = pl.val.length + rs1.length := by
      rw [data,List.length_append,rel.length_eq]
    obtain ⟨second,cost2,s1,⟨joined,here2,paid2⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.extend_row b.reads b.placeSize width here1 paid1 outcome.Place.Insts.CoreMarkerCopy
        data (by omega : pl'.val.length ≤ 1 + ts.length * (c.prog.maxKey + 1)) bound
    case inr =>
      refine ⟨_,.append (.element cost1) (.reads cost2),s1,.inr ⟨reason,?_,?_⟩⟩
      · simp [more,call,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rwa [← List.append_assoc]
    have few : items.val.length < ts.length := by omega
    have cap : items.val.length < Usize.max := by scalar_tac
    obtain ⟨g,s2,⟨items',save,put,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.write b.itemSlots (v := items) width here2 paid2 item cap
    case inr =>
      refine ⟨_,.append (.append (.element cost1) (.reads cost2))
        (.item (g := g) b.itemSize few),s2,.inr ⟨reason,?_,?_⟩⟩
      · simp [more,call,joined,failed,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rwa [← List.append_assoc,← List.append_assoc]
    obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have hj : j'.val = j.val + 1 := by simpa using step
    obtain ⟨_,eq,vals⟩ := spec_imp_exists (alloc.vec.Vec.push_spec items item cap)
    cases ok_injective (eq.symm.trans put)
    simp only [more,ite_true,read,call,extend,joined,save,put,inc,bind_ok,uncurry,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    obtain ⟨_,last,next,run⟩ := collect_loop b width alive pass env small value rows len
      (j := j') (rs := rs2) (os := os2) (pl := pl') (items := items')
      (by rw [hj]; exact hR) (by simp [vals,count,hj]) (by omega) (by omega) ordinary
    refine ⟨_,.append (.append (.append (.element cost1) (.reads cost2))
      (.item (g := g) b.itemSize few)) last,next,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    exact run
termination_by n.val - j.val
decreasing_by omega

end KeyScanHost

end Lemma.Ir.Execution
