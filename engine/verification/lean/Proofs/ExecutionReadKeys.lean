module
public import Proofs.ExecutionCollectKeys
public import Proofs.ExecutionKeyItems

/-! The two passes of a keyed list share the caller's allocation history.
A missing member returns its cursor immediately. Collection starts from
the first row only when every remaining key has been read. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {bound : Nat}
    {ctx : context.Ctx} {memo : outcome.Memo} {c : Ctx} {es : List Entry}
    {p : outcome.Place} {π : Place} {v n : Usize} {x : Value} {ts : List Ir.Thunk}
    {answer : steps_lists.KeyInputs}

namespace KeyScanHost

/-- A ready scan witnesses the same ordered operands in the extended heap.
A suspended scan has no operand vector to pass to the strict step. -/
def Ready (nodes : List ir.program.Node) (h out : heap.Heap) (rows : Nat)
    (why : List Outcome → Prop) : steps_lists.KeyInputs → Prop
  | .Return _ => True
  | .Ready _ os => Grew nodes h out rows ∧ ∃ xs, why xs ∧
      List.Forall₂ (OutcomeRep nodes out) os.val xs

abbrev Scanned (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (nodes : List ir.program.Node) (h out : heap.Heap)
    (bound rows parts : Nat) (why : List Outcome → Prop) (answer : steps_lists.KeyInputs)
    (call : Result (core.result.Result steps_lists.KeyInputs storage.Stop × heap.Heap × M)) :=
  ∃ writes, KeyScanCost bound rows parts writes ∧ ∃ next,
    (call = ok (.Ok answer,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      Ready nodes h out rows why answer) ∨
    ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
      WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason

abbrev checked (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (state : M) (p : outcome.Place) (v n j : Usize) :=
  steps_lists.read_keys_loop (steps_lists.KeyBuffer.Blanket host)
    (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket outcome.Place host)
    (plan.typing.Slot.Blanket steps_lists.Item host) ctx.program ctx.annotations ctx.tables
    ctx.request h memo state p v n j

/-- Collection replays all rows from zero. A successful return therefore
certifies even the prefix skipped by the resumable pass. -/
private theorem collected (env : StepEnv ctx h c memo es)
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (rows : x.asList? = some ts) (len : n.val = ts.length)
    {pl items j result}
    (ordinary : steps_lists.collect_keys_loop directElement directItems ctx.program ctx.annotations
      ctx.tables ctx.request h memo v n pl () items j = ok (.Ok result,out,())) :
    ∃ rs os, listScan c (Memo.ofEntries es) (ts.drop j.val) = .done rs os := by
  by_cases more : j < n
  case neg => simp [List.drop_eq_nil_of_le (show ts.length ≤ j.val by scalar_tac),listScan]
  have lt : j.val < ts.length := by scalar_tac
  unfold steps_lists.collect_keys_loop at ordinary
  rw [loop.eq_1] at ordinary
  dsimp only at ordinary
  simp only [steps_lists.collect_keys_loop.body,more,ite_true] at ordinary
  rcases element_read_char env v j x ts value rows lt with ⟨_,_,fail⟩ | result
  · simp [fail] at ordinary
  obtain ⟨_,read,er,h1,rfl,_,post⟩ := spec_imp_exists result
  simp only [read,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  cases er with
  | Need => simp at ordinary
  | Got ps item =>
    cases elem : elemScan c (Memo.ofEntries es) ts[j.val] with
    | need => rw [elem] at post; exact post.elim
    | stuck => rw [elem] at post; exact post.elim
    | done rs1 os1 =>
      rw [elem] at post
      obtain ⟨same,_⟩ := post
      subst h1
      obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have hj : j'.val = j.val + 1 := by simpa using step
      obtain ⟨cf,body,tail⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨⟨r,⟨⟩⟩,_,branch⟩ := (bind_eq_ok ..).mp body
      cases r with
      | Err => simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at branch; subst cf; simp at tail
      | Ok acc =>
        simp only [uncurry,bind_ok,
          plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store] at branch
        obtain ⟨saved,store,endStep⟩ := (bind_eq_ok ..).mp branch
        obtain ⟨itemsNew,_,stored⟩ := (bind_eq_ok ..).mp store
        cases ok_injective stored
        simp only [uncurry,inc,bind_ok] at endStep
        cases ok_injective endStep
        obtain ⟨rs,os,later⟩ := collected env value rows len (j := j') (pl := acc)
          (items := itemsNew) tail
        rw [hj] at later
        rw [List.drop_eq_getElem_cons lt]
        exact ⟨rs1 ++ rs,os1 ++ os,by simp [listScan,elem,later,KScan.seq,KScan.prepend]⟩
termination_by n.val - j.val
decreasing_by omega

private theorem terminal (b : KeyScanHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnv ctx h c memo es) (small : h.cells.val.length + ts.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) (place : PlaceRep ctx.program.exprs.nodes.val h p π)
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (rows : x.asList? = some ts) (len : n.val = ts.length)
    {j : Usize} (endScan : ¬ j < n) {rs : List Place} {os : List Outcome}
    (scan : listScan c (Memo.ofEntries es) ts = .done rs os)
    (fits : 1 + rs.length ≤ Usize.max ∧ os.length < Usize.max)
    {why : List Outcome → Prop} (proof : why os)
    (ordinary : steps_lists.read_keys_loop directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request h memo () p v n j =
        ok (.Ok answer,out,())) :
    Scanned m live prior ctx.program.exprs.nodes.val h out bound ts.length c.prog.maxKey
      why answer (checked host ctx h memo state p v n j) := by
  obtain ⟨_,wf,_⟩ := stepEnv_parts env
  obtain ⟨start,init,val⟩ := direct_one_read p
  have rep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) start.val [π] := by
    rw [val]; exact .cons place .nil
  obtain ⟨_,gather,reads,items,rfl,iss,_,data,count,flat,_⟩ := spec_imp_exists
    (keyed_read_loop env v n x ts value rows len n.val 0#usize start
      (alloc.vec.Vec.new steps_lists.Item) [π] [] rs os (by simp) (by simp) rep
      (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [val] using fits.1)
      (by simp [alloc.vec.Vec.new]) (by simpa using scan))
  simp only [List.flatten_nil,List.nil_append] at flat
  have slice : (alloc.vec.Vec.deref items).val = items.val := deref_val _
  have related : List.Forall₂ (ItemRep ctx.program.exprs.nodes.val h)
      (alloc.vec.Vec.deref items).val iss := by rw [slice]; exact data
  have length := related.length_eq
  have unique := rowIds_card_le_length (alloc.vec.Vec.deref items).val
  have limits := keys_scan_lengths (width := c.prog.maxKey) (fun defn => QueryLists.key_le_kappa defn)
    ((listScan_done_iff c _ ts rs os).mp scan)
  rw [Nat.add_comm 1] at limits
  have cap : iss.flatten.length < Usize.max := by rw [flat]; exact fits.2
  obtain ⟨_,gathered,dst,last,rfl,growth,reps⟩ := spec_imp_exists
    (item_outcomes_spec h (alloc.vec.Vec.deref items) iss wf (by omega) related cap)
  unfold checked Scanned
  unfold steps_lists.read_keys_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [steps_lists.read_keys_loop.body,endScan,ite_false,init,steps_lists.collect_keys,
    gather,gathered,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  cases ok_injective ordinary
  obtain ⟨start',eq,s1,attempt⟩ := b.one_read width here paid p
  cases ok_injective (eq.symm.trans init)
  simp only [steps_lists.read_keys_loop.body,endScan,ite_false,steps_lists.collect_keys]
  rcases attempt with ⟨first,live1,paid1⟩ | ⟨reason,failed,stop⟩
  case inr =>
    refine ⟨_,.list b.placeSize,s1,.inr ⟨reason,h,?_,heapExtends_refl _,wf,stop⟩⟩
    simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨_,cost,s2,⟨second,live2,paid2⟩ | ⟨reason,failed,stop⟩⟩ :=
    b.collect_loop width live1 paid1 env (by omega : h.cells.val.length ≤ bound) value rows len
      (rs := rs) (os := os) (by simpa using scan) (by simp [alloc.vec.Vec.new])
      (by simpa [val] using Nat.add_le_add_left limits.1 1) (by simpa [val] using fits.1) gather
  case inr =>
    refine ⟨_,.append (.list b.placeSize) cost,s2,.inr ⟨reason,h,?_,heapExtends_refl _,wf,?_⟩⟩
    · simp [first,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]
  obtain ⟨_,more,next,run⟩ := b.key_items width live2 paid2 wf related
    (rows := ts.length) (parts := c.prog.maxKey) (by rw [flat]; exact limits.2) cap.le
    (by omega : h.cells.val.length + (alloc.vec.Vec.deref items).val.length ≤ bound)
    (by omega) gathered
  refine ⟨_,.append (.append (.list b.placeSize) cost) more,next,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  rcases run with ⟨done,alive,paid'⟩ | ⟨reason,dest,failed,ext,formed,stop⟩
  · exact .inl ⟨by simp [first,second,done,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
      alive,paid',growth.mono (by omega),os,proof,by rwa [flat] at reps⟩
  · exact .inr ⟨reason,dest,by simp [first,second,failed,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],ext,formed,stop⟩

theorem scan {state : M} {prior : List Event} (b : KeyScanHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnv ctx h c memo es) (small : h.cells.val.length + ts.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) (place : PlaceRep ctx.program.exprs.nodes.val h p π)
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (rows : x.asList? = some ts) (len : n.val = ts.length)
    {why : List Outcome → Prop}
    (info : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os → why os)
    (fits : ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os →
      1 + rs.length ≤ Usize.max ∧ os.length < Usize.max)
    {j : Usize}
    (ordinary : steps_lists.read_keys_loop directElement directApps directReads directItems
      ctx.program ctx.annotations ctx.tables ctx.request h memo () p v n j =
        ok (.Ok answer,out,())) :
    Scanned m live prior ctx.program.exprs.nodes.val h out bound ts.length c.prog.maxKey
      why answer (checked host ctx h memo state p v n j) := by
  by_cases more : j < n
  case neg =>
    have done := ordinary
    obtain ⟨start,init,_⟩ := direct_one_read p
    unfold steps_lists.read_keys_loop at done
    rw [loop.eq_1] at done
    dsimp only at done
    simp only [steps_lists.read_keys_loop.body,more,↓reduceIte,init,steps_lists.collect_keys,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at done
    obtain ⟨cf,body,tail⟩ := (bind_eq_ok ..).mp done
    obtain ⟨⟨r,last,⟨⟩⟩,gather,rest⟩ := (bind_eq_ok ..).mp body
    cases r
    case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest; subst cf; simp at tail
    obtain ⟨rs,os,prefixDone⟩ := collected env value rows len (j := 0#usize) (pl := start)
      (items := alloc.vec.Vec.new steps_lists.Item) gather
    simp at prefixDone
    exact terminal b width here paid env small room place value rows len more prefixDone
      (fits rs os prefixDone) (info rs os prefixDone) ordinary
  have lt : j.val < ts.length := by scalar_tac
  have low : h.cells.val.length ≤ bound := by omega
  unfold checked Scanned
  unfold steps_lists.read_keys_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [steps_lists.read_keys_loop.body,more,ite_true] at ordinary ⊢
  rcases element_read_char env v j x ts value rows lt with ⟨_,_,fail⟩ | result
  · simp [fail] at ordinary
  obtain ⟨_,read,er,h1,rfl,_,post⟩ := spec_imp_exists result
  obtain ⟨events,cost,s1,⟨call,here1,paid1⟩ | ⟨reason,failed,stop⟩⟩ :=
    b.element_read width here paid env low value rows lt read
  case inr =>
    refine ⟨_,.element cost,s1,.inr ⟨reason,h,?_,heapExtends_refl _,(stepEnv_parts env).2.1,stop⟩⟩
    simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [read,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
  cases er with
  | Need q =>
    simp only [bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at ordinary
    exact ⟨_,.element cost,s1,.inl ⟨by simp [← ordinary.1,← ordinary.2.1],here1,paid1,by rw [← ordinary.1]; trivial⟩⟩
  | Got ps item =>
    cases elem : elemScan c (Memo.ofEntries es) ts[j.val] with
    | need => rw [elem] at post; exact post.elim
    | stuck => rw [elem] at post; exact post.elim
    | done rs1 os1 =>
      rw [elem] at post
      obtain ⟨same,_⟩ := post
      subst h1
      obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have hj : j'.val = j.val + 1 := by simpa using step
      simp only [inc,bind_ok] at ordinary ⊢
      obtain ⟨_,later,next,run⟩ := scan b width here1 paid1 env small room place value rows len
        info fits (j := j') ordinary
      refine ⟨_,.append (.element cost) later,next,?_⟩
      rw [← List.append_assoc]
      exact run
termination_by n.val - j.val
decreasing_by omega

theorem read_keys (b : KeyScanHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnv ctx h c memo es) (room : bound + 2 ≤ Usize.max)
    {work : Nat} {l cursor : Usize} {Φ : Frame} {le : Expr}
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (expr : ExprRep ctx.program.exprs.nodes.val l.val le)
    (limits : ∀ x ts, Memo.ofEntries es ⟨Φ,le⟩ = some (.val x) → x.asList? = some ts →
      ts.length ≤ stepRoom → ts.length * (c.prog.maxKey + 1) ≤ work ∧ h.cells.val.length + ts.length ≤ bound ∧
        ∀ rs os, listScan c (Memo.ofEntries es) ts = .done rs os →
          1 + rs.length ≤ Usize.max ∧ os.length < Usize.max)
    (ordinary : steps_lists.read_keys directElement directApps directReads directItems
      ctx h memo p l cursor () = ok (.Ok answer,out,())) :
    ∃ count ≤ stepRoom, count * (c.prog.maxKey + 1) ≤ work ∧
      Scanned m live prior ctx.program.exprs.nodes.val h out bound
      count c.prog.maxKey (fun os => ∃ x ts rs, Memo.ofEntries es ⟨Φ,le⟩ = some (.val x) ∧
        x.asList? = some ts ∧ ts.length = count ∧ listScan c (Memo.ofEntries es) ts = .done rs os) answer
      (steps_lists.read_keys (steps_lists.KeyBuffer.Blanket host)
        (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket steps_lists.Item host) ctx h memo p l cursor state) := by
  obtain ⟨stored,wf,program⟩ := stepEnv_parts env
  unfold steps_lists.read_keys at ordinary ⊢
  rcases list_operand_spec h memo es p.frame l Φ le stored wf program frame expr
      (listRoom_of_env env) with ⟨_,_,_,_,failed⟩ | operand
  · simp [failed] at ordinary
  obtain ⟨⟨lr,h1⟩,run,same,post⟩ := spec_imp_exists operand
  have eq : h1 = h := same
  subst h1
  simp only [run,bind_ok,uncurry] at ordinary ⊢
  cases lr with
  | Need q =>
    cases ok_injective ordinary
    exact ⟨0,Nat.zero_le _,by simp,[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid,trivial⟩⟩
  | Pass q o =>
    obtain ⟨_,read,next,attempt⟩ := b.one_read width here paid q
    simp only [read,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    cases ok_injective ordinary
    refine ⟨0,Nat.zero_le _,by simp,_,.list b.placeSize,next,?_⟩
    rcases attempt with ⟨done,alive,pass⟩ | ⟨reason,failed,stop⟩
    · exact .inl ⟨by simp [done,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass,trivial⟩
    · exact .inr ⟨reason,h,by simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],heapExtends_refl _,wf,stop⟩
  | Elements q v n =>
    cases found : Memo.ofEntries es ⟨Φ,le⟩ with
    | none => rw [found] at post; exact post.elim
    | some o =>
      cases o with
      | violation => rw [found] at post; exact post.elim
      | val x =>
        rw [found] at post
        obtain ⟨place,value,ts,rows,len,short⟩ := post
        obtain ⟨bill,small,fit⟩ := limits x ts found rows short
        exact ⟨ts.length,short,bill,b.scan width here paid env small room place value rows len
          (fun rs os scan => ⟨x,ts,rs,rfl,rows,rfl,scan⟩) fit ordinary⟩

end KeyScanHost

end Lemma.Ir.Execution
