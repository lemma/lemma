module
public import Proofs.ExecutionMap
public import Proofs.ExecutionJunction
public import Proofs.ExecutionQuantifierStorage
public import Proofs.ExecutionQuantifierScan
public import Proofs.ExecutionBodyReads

/-! Checked execution of list bodies. A miss returns before the
prefix vectors are created. A completed prefix can reuse the ordinary
read loop because the memo contains every row frame in that prefix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {limit : Nat} {es : List Entry} {memo : outcome.Memo} {place : outcome.Place}
    {a b : Usize} {Φ : Frame} {le be : Expr} {step : outcome.Stepped}

def ReadyRows (es : List Entry) (Φ : Frame) (le op be : Expr) (absorb : Option Bool)
    (nodes : List ir.program.Node) (h out : heap.Heap) (limit : Nat) :
    steps_lists.Bodies → Prop
  | .Return _ => True
  | .Ready ts _ os => out = h ∧ os.val.length ≤ limit ∧
      (∃ xs, List.Forall₂ (OutcomeRep nodes h) os.val xs ∧
        (absorb = none → ∃ x ts, Memo.ofEntries es ⟨Φ,le⟩ = some (.val x) ∧
          x.asList? = some ts ∧ Gets (Memo.ofEntries es) (elementPlaces op Φ ts be) xs)) ∧
      ∃ ys, List.Forall₂ (ThunkRep nodes h) (ids ts) ys ∧ ys.length ≤ limit

theorem completed_rows {op : Expr} {v n e : Usize} {x : Value} {ts : List Thunk}
    {rv : alloc.vec.Vec outcome.Place} {thunks reads os ret} {retain : Bool}
    (valid : WfHeap nodes h) (space : ListRoom h) (program : WfExprs nodes)
    (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h place.frame.val Φ) (oper : ExprRep nodes place.expr.val op)
    (code : ExprRep nodes e.val be)
    (rep : ValueRep nodes h v.val x) (list : x.asList? = some ts) (len : n.val ≤ ts.length)
    {absorb : Option Bool} (read : Memo.ofEntries es ⟨Φ,le⟩ = some (.val x))
    (full : absorb = none → n.val = ts.length)
    (few : ts.length ≤ limit) (start : List.Forall₂ (PlaceRep nodes h) rv.val [⟨Φ,le⟩])
    (fill : steps_lists.fill_elements_loop h memo place {v,n} e retain
      (alloc.vec.Vec.new _) rv (alloc.vec.Vec.new _) 0#usize = ok (ret,thunks,reads,os)) :
    ReadyRows es Φ le op be absorb nodes h ret limit (.Ready thunks reads os) := by
  have consult := visited_rows valid space program stored frame oper code rep list len fill
  have prefixRead := lb_fill_elements_loop_spec h memo es place v n e Φ op be x ts
    stored valid program space frame oper code rep list len (space.asList_len rep list)
    (fun j hj lt => consult j hj (by simp) lt) retain [⟨Φ,le⟩] (by simp)
    (alloc.vec.Vec.new _) rv (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [ids]) (by simpa using start) ⟨[], by simp, .nil⟩
  rw [fill,spec_ok] at prefixRead
  obtain ⟨same,th,_,xs,reps,gets⟩ := prefixRead
  dsimp only at same th reps
  refine ⟨same,?_,⟨_,reps,?_⟩,_,th,?_⟩
  · rw [reps.length_eq,Gets.length_eq gets]
    simp only [List.length_take]
    omega
  · intro nonshort
    refine ⟨x,ts,read,list,?_⟩
    rwa [List.take_of_length_le (by rw [lb_elementPlaces_length,full nonshort])] at gets
  · split <;> simp only [List.length_take,List.length_nil] <;> omega

theorem StrictHost.bodies {op : Expr} {absorb : Option Bool} {answer : steps_lists.Bodies} {cursor : Usize} (c : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h place.frame.val Φ) (src : ExprRep nodes a.val le)
    (code : ExprRep nodes b.val be) (oper : ExprRep nodes place.expr.val op)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ limit)
    (ordinary : steps_lists.read_bodies directMap
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer outcome.Outcome)
      h memo place {l := a,expr := b} absorb cursor () = ok (.Ok answer,out,())) :
    ∃ writes, BodyWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.read_bodies (steps_lists.MapBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket outcome.Outcome host)
        h memo place {l := a,expr := b} absorb cursor state =
        ok (.Ok answer,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ReadyRows es Φ le op be absorb nodes h out limit answer) ∨
      ∃ reason partialHeap, steps_lists.read_bodies (steps_lists.MapBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket outcome.Outcome host)
        h memo place {l := a,expr := b} absorb cursor state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.read_bodies at ordinary ⊢
  have space := ListRoom.of_stepRoom room small
  rcases list_operand_spec h memo es place.frame a Φ le stored valid program frame src space with
    ⟨_,_,_,_,bad⟩ | read
  · simp [bad] at ordinary
  obtain ⟨⟨lr,h1⟩,pick,eq,matchRead⟩ := spec_imp_exists read
  change h1 = h at eq
  subst h1
  simp only [pick,bind_ok,uncurry] at ordinary ⊢
  cases lr with
  | Need p =>
    cases ok_injective ordinary
    exact ⟨[],.none,state,.inl ⟨rfl,by simpa using here,by simpa using paid,trivial⟩⟩
  | Pass p o =>
    obtain ⟨rs,reads,next,⟨run,alive,pass⟩ | ⟨reason,run,stop⟩⟩ := c.one_read width here paid p
    · simp only [reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      cases ok_injective ordinary
      exact ⟨_,.buffer c.placeSize (Nat.le_add_left _ limit),next,.inl ⟨by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],alive,pass,trivial⟩⟩
    · exact ⟨_,.buffer c.placeSize (Nat.le_add_left _ limit),next,.inr ⟨reason,h,by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,stop⟩⟩
  | Elements p value n =>
    cases hit : Memo.ofEntries es ⟨Φ,le⟩ with
    | none => rw [hit] at matchRead; exact matchRead.elim
    | some res =>
    cases res with
    | violation => rw [hit] at matchRead; exact matchRead.elim
    | val x =>
    rw [hit] at matchRead
    obtain ⟨pp,rep,ts,list,len,short⟩ := matchRead
    have few := sizes _ _ hit
    rw [Lemma.Machine.listLen_val,list] at few
    change ts.length ≤ limit at few
    obtain ⟨result,dst,direct,shape,_,cost,s1,actual⟩ :=
      c.collect.body_scan (list := ⟨value,n⟩) (body := ⟨a,b⟩) width here paid
        valid space program stored frame oper code rep list len absorb cursor
    simp only [steps_lists.body_stop,direct,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    rcases actual with ⟨scan,active,pass⟩ | ⟨reason,partialHeap,scan,ext,wf,denied⟩
    case inr =>
      exact ⟨_,.scan cost,s1,.inr ⟨reason,partialHeap,by simp [steps_lists.body_stop,scan,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],ext,wf,denied⟩⟩
    simp only [steps_lists.body_stop,scan,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err missing =>
      obtain ⟨q,k⟩ := missing
      cases ok_injective ordinary
      exact ⟨_,.scan cost,s1,.inl ⟨rfl,active,pass,trivial⟩⟩
    | Ok stop =>
    obtain ⟨eq,stop_le,allRows⟩ := shape stop rfl
    subst dst
    simp only at stop_le
    obtain ⟨count,inc,hcount⟩ := usize_add_ok (x := stop) (y := 1#usize)
      (by have := space.slack; show stop.val + 1 ≤ Usize.max; omega)
    have count_le : count.val ≤ limit + 1 := by
      have : count.val = stop.val + 1 := by simpa using hcount
      omega
    have prefix_le : stop.val ≤ limit + 1 := by omega
    obtain ⟨s2,⟨readRun,alive2,pass2⟩ | ⟨reason,readRun,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh c.places width ⟨active,pass⟩ count
    all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host s1 count = _ at readRun
    all_goals simp only [inc,readRun,uncurry,bind_ok]
    case inr =>
      refine ⟨_,.append (.scan cost) (.buffer c.placeSize count_le),s2,
        .inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [← List.append_assoc]
        rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    have reserved := BodyWrites.append (limit := limit) (.scan cost) (.buffer c.placeSize count_le)
    obtain ⟨rv,hrv,hrv'⟩ := spec_imp_exists (lb_one_read p)
    unfold steps_lists.one_read copies.one_place alloc.vec.Vec.with_capacity at hrv
    obtain ⟨s3,⟨results,alive3,pass3⟩ | ⟨reason,results,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh c.results width ⟨alive2,pass2⟩ stop
    all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Outcome host s2 stop = _ at results
    all_goals simp only [hrv,results,uncurry,bind_ok]
    case inr =>
      refine ⟨_,.append reserved (.buffer c.valueSize prefix_le),s3,
        .inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [← List.append_assoc,← List.append_assoc]
        rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    have allRead := BodyWrites.append reserved (.buffer c.valueSize prefix_le)
    have start : List.Forall₂ (PlaceRep nodes h) rv.val [⟨Φ,le⟩] := by
      rw [hrv']; exact .cons pp .nil
    cases absorb with
    | some flag =>
      simp only [core.option.Option.is_none,Option.isNone_some, Bool.false_eq_true,ite_false,
        inc,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
        uncurry,bind_ok,hrv,steps_lists.fill_elements,Std.bind_assoc] at ordinary
      obtain ⟨⟨ret,thunks,reads,os⟩,fill,eq⟩ := (bind_eq_ok ..).mp ordinary
      cases ok_injective eq
      refine ⟨_,allRead,s3,.inl ⟨?_,?_,?_,?_⟩⟩
      · simp [steps_lists.fill_elements,fill,uncurry,core.option.Option.is_none]
      · simpa only [List.append_assoc] using alive3
      · simpa only [List.append_assoc] using pass3
      · exact completed_rows valid space program stored frame oper code rep list
          (by omega) hit (fun no => by rw [allRows no]; exact len) few start fill
    | none =>
      simp only [core.option.Option.is_none,Option.isNone_none,ite_true,
        inc,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
        uncurry,bind_ok,hrv,steps_lists.fill_elements,Std.bind_assoc] at ordinary
      obtain ⟨⟨ret,thunks,reads,os⟩,fill,eq⟩ := (bind_eq_ok ..).mp ordinary
      cases ok_injective eq
      obtain ⟨s4,⟨startIds,alive4,pass4⟩ | ⟨reason,startIds,bytes,denied⟩⟩ :=
        CopyTrace.checked_fresh c.collect.fresh width ⟨alive3,pass3⟩ stop
      all_goals
        change plan.premises.TableBuffer.Blanket.fresh Usize host s3 stop = _ at startIds
        refine ⟨_,.append allRead (.buffer (c.collect.itemSize.trans (by decide)) prefix_le),s4,?_⟩
        rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
      · refine .inl ⟨?_,alive4,pass4,?_⟩
        · simp [steps_lists.fill_elements,fill,uncurry,core.option.Option.is_none ,startIds]
        · exact completed_rows valid space program stored frame oper code rep list
            (by omega) hit (fun no => by rw [allRows no]; exact len) few start fill
      · refine .inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩
        · simp [core.option.Option.is_none,startIds,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Ir.Execution
