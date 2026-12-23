module
public import Proofs.ExecutionKeyRows

/-! Empty key ranges are visited in order. Comparisons before a failed
append and successful comparisons which find no empty range are charged. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.KeyRowsHost

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {nodes : List ir.program.Node}
    {vs : Slice Usize} {limit : Nat}

theorem part (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {p : Usize} {v : Value} (rep : ValueRep nodes h p.val v) (n : Nat) :
    ∃ value, orders.try_empty_part directLimbs h p () = ok (.Ok value,()) ∧
      Returns m live prior n (orders.try_empty_part
        (plan.premises.TableBuffer.Blanket U32 host) h p state) value := by
  obtain ⟨value,_,call,_⟩ := kd_empty_part_checked h p v nodes rep
  obtain ⟨s,⟨granted,alive,pass⟩ | ⟨reason,denied,bytes,bad⟩⟩ :=
    call.call (state := state) (prior := prior)
      (CopyTrace.checked_fresh b.magnitudes.fresh width) ⟨here,paid⟩
  · exact ⟨_,call.direct,_,.order call.writes,s,.inl ⟨granted,alive,pass⟩⟩
  · refine ⟨_,call.direct,_,.order call.writes,s,.inr ⟨reason,denied,?_⟩⟩
    rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

private theorem part_loop {state : M} {prior : List Event} (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {key : Slice Usize} {ks : List Value} {parts dst : alloc.vec.Vec Usize} {j : Usize}
    (values : ValuesRep nodes h key ks)
    (size : parts.val.length + (key.val.length - j.val) ≤ limit)
    (fits : limit ≤ Usize.max)
    (ordinary : keyed.with_empty_parts_loop directIds directLimbs h key () parts j =
      ok (.Ok dst,())) :
    Returns m live prior limit
      (keyed.with_empty_parts_loop (plan.typing.Slot.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket U32 host) h key state parts j) dst := by
  unfold keyed.with_empty_parts_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [keyed.with_empty_parts_loop.body] at ordinary ⊢
  by_cases more : j < key.len
  case neg =>
    simp [more] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [more,ordinary],by simpa using here,by simpa using paid⟩⟩
  have length := Slice.len_val key
  have lt : j.val < key.val.length := by scalar_tac
  obtain ⟨_,_,rep⟩ := s1_forall₂_getElem values (i := j.val) (by simpa using lt)
  rw [List.getElem_map] at rep
  have fetch := typ_slice_index key j _ (List.getElem?_eq_getElem lt)
  obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have hj : j'.val = j.val + 1 := by simpa using step
  obtain ⟨empty,check,events,cost,s1,⟨call,here1,paid1⟩ | ⟨reason,failed,stop⟩⟩ :=
    b.part width here paid rep limit
  case inr =>
    refine ⟨_,cost,s1,.inr ⟨reason,?_,stop⟩⟩
    simp [more,fetch,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  cases empty with
  | false =>
    simp only [more,ite_true,fetch,check,call,inc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Bool.false_eq_true,ite_false] at ordinary ⊢
    obtain ⟨_,charge,t,run⟩ := part_loop b width here1 paid1 (parts := parts) (j := j')
      values (by omega) fits ordinary
    refine ⟨_,cost.append charge,t,?_⟩
    rw [← List.append_assoc]
    exact run
  | true =>
    have few : parts.val.length < limit := by omega
    obtain ⟨g,s2,⟨moreParts,save,put,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.write b.idSlots (v := parts) width here1 paid1 key.val[j.val] (by omega)
    case inr =>
      refine ⟨_,cost.append (.part (g := g) b.collect.wordSize few),s2,.inr ⟨reason,?_,?_⟩⟩
      · simp [more,fetch,call,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rwa [← List.append_assoc]
    simp only [more,ite_true,fetch,check,call,inc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,save,put] at ordinary ⊢
    obtain ⟨_,charge,t,run⟩ := part_loop b width alive pass (parts := moreParts) (j := j') values
      (by rw [Replay.vec_push_ok_val put,List.length_append,List.length_singleton]; omega) fits ordinary
    refine ⟨_,.append (cost.append (.part (g := g) b.collect.wordSize few)) charge,t,?_⟩
    rw [← List.append_assoc,← List.append_assoc]
    exact run
termination_by key.val.length - j.val
decreasing_by all_goals omega

private theorem empty_loop {state : M} {prior : List Event} (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {rows : Slice heap.Row} {rl : List (Instance × List Value)}
    {parts dst : alloc.vec.Vec Usize} {j : Usize} {seen : List Value}
    (rel : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (record : List.Forall₂ (ValueRep nodes h) (ids parts) seen)
    (size : parts.val.length + ((rl.drop j.val).flatMap (·.2)).length ≤ limit)
    (fits : limit ≤ Usize.max)
    (ordinary : keyed.try_empty_parts_loop directIds directLimbs h rows vs () parts j =
      ok (.Ok dst,())) :
    Returns m live prior limit
      (keyed.try_empty_parts_loop (plan.typing.Slot.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket U32 host) h rows vs state parts j) dst := by
  unfold keyed.try_empty_parts_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [keyed.try_empty_parts_loop.body] at ordinary ⊢
  by_cases more : j < rows.len
  case neg =>
    simp [more] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [more,ordinary],by simpa using here,by simpa using paid⟩⟩
  have length := Slice.len_val rows
  have lt : j.val < rows.val.length := by scalar_tac
  have fetch := typ_slice_index rows j _ (List.getElem?_eq_getElem lt)
  obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have hj : j'.val = j.val + 1 := by simpa using step
  obtain ⟨I,ks,atRow,_,span,fields⟩ := kd_rowsRep_get rel j.val lt
  have len := kd_rowsRep_length rel
  have drop : rl.drop j.val = (I,ks) :: rl.drop j'.val := by
    rw [hj,List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at atRow
    rw [Option.some.inj atRow]
  obtain ⟨key,read,data⟩ := spec_imp_exists (kd_key_of_spec vs rows.val[j.val] (by simpa using span))
  have vals : ValuesRep nodes h key ks := by unfold ValuesRep; rw [data]; exact fields
  have keys : key.val.length = ks.length := by simpa using vals.length_eq
  rw [drop] at size
  simp only [List.flatMap_cons,List.length_append] at size
  obtain ⟨_,check,moreParts,rfl,extra,count⟩ := spec_imp_exists
    (kd_with_empty_parts_spec h key ks vals parts seen record (by omega))
  obtain ⟨_,cost,s1,⟨call,here1,paid1⟩ | ⟨reason,failed,stop⟩⟩ :=
    part_loop b width here paid (j := 0#usize) (parts := parts) vals
      (by simp; omega) fits check
  case inr =>
    refine ⟨_,cost,s1,.inr ⟨reason,?_,stop⟩⟩
    simp [more,fetch,read,keyed.with_empty_parts,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [more,ite_true,fetch,read,check,inc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  simp only [more,ite_true,fetch,read,keyed.with_empty_parts,call,inc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,later,t,run⟩ := empty_loop b width here1 paid1 (j := j') rel extra (by omega) fits ordinary
  refine ⟨_,cost.append later,t,?_⟩
  rw [← List.append_assoc]
  exact run
termination_by rows.val.length - j.val
decreasing_by omega

theorem empty_parts (b : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {rows : Slice heap.Row} {rl : List (Instance × List Value)} {dst : alloc.vec.Vec Usize}
    (rel : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (fit : (rl.flatMap (·.2)).length ≤ vs.val.length)
    (ordinary : keyed.try_empty_parts directIds directLimbs h rows vs () = ok (.Ok dst,())) :
    Returns m live prior vs.val.length
      (keyed.try_empty_parts (plan.typing.Slot.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket U32 host) h rows vs state) dst := by
  exact empty_loop b width here paid (j := 0#usize) (parts := alloc.vec.Vec.new Usize)
      (seen := []) rel (by simp [ids,alloc.vec.Vec.new])
      (by simpa [alloc.vec.Vec.new] using fit) (by scalar_tac) ordinary

end Lemma.Ir.Execution.KeyRowsHost
