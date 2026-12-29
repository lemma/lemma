module
public import Proofs.Query.RequiredPublic
public import Proofs.Query.ConditionSolverHost
public import Proofs.Query.WorldStart
public import Proofs.Query.AcceptingEntry
public import Proofs.Query.InspectionChecked
public import Proofs.Query.Contracts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTop eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride dense : Usize}
    {bound : Nat} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : outcome.Memo} {pi : outcome.Place} {W : eval.query.world.World}

/-- Forget the private world at a public return, retaining the heap and all host events. -/
theorem WorldEnded.discard_world {α : Type}
    {direct : Result (core.result.Result α storage.Stop × eval.query.world.World × eval.heap.Heap)}
    {r : core.result.Result α storage.Stop} {world : eval.query.world.World} {h : eval.heap.Heap}
    (call : WorldEnded m live prior id direct (r,(world,h),state)) :
    WorldEnded m live prior id (do let (result,_,next) ← direct; ok (result,next))
      (r,h,state) := by
  obtain ⟨writes,fits,out⟩ := call
  refine ⟨writes,fits,?_⟩
  rcases out with ⟨here,pass,same⟩ | refused
  · exact .inl ⟨here,pass,by simp only [same,uncurry,bind_ok]⟩
  · exact .inr refused

/-- The empty request used for mandatory inputs changes the context only.
    World initialization and all accepting rounds use the same host history. -/
theorem RecordHost.required_entry (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (slots : SlotsAt query.ways.Way host m live stride) (bytes : stride.val < 2 ^ (m.bits - 1))
    (entries : FreshHost outcome.Entry host m live dense)
    {i : Usize} (found : outcome.Memo.index_of memo pi = ok (some i))
    (ordinary : query.inspection.use_scan ctx memo pi.expr = ok false)
    (init : World.new (requiredCtx ctx) .Accepting = ok W)
    (solve : ∀ {s history}, live s history → Passed m history →
      query.machine.dependencies (query.machine.RequiredBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
        (plan.premises.TableBuffer.Blanket _ host) (steps.ApplicationBuffer.Blanket host)
        ctx W heap memo i s ⦃ r =>
        WorldEnded m live history id (query.dependencies ctx W heap memo i)
          (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_required_keys host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.required_keys ctx heap memo pi) r ⦄ := by
  obtain ⟨⟨a,s⟩,start,writes,fits,out⟩ := spec_imp_exists
    (b.first_world layout slots bytes entries (requiredCtx ctx) .Accepting
      (fun _ => by simp [requiredCtx, emptyRequest, alloc.vec.Vec.new]) active paid)
  simp only [init,bind_ok,Result.ok.injEq,Prod.mk.injEq] at out
  rw [QueryContract.select_checked host state ordinary found,QueryContract.select_required ordinary found]
  unfold requiredCtx at init start
  simp only [Bool.false_eq_true,↓reduceIte,eval.accepting,request_new_eq,bind_ok,
    init,start,uncurry]
  rcases out with ⟨here,pass,same⟩ | ⟨reason,err,stop,_⟩
  · have eq : a = .Ok W := same.1.symm
    subst a
    obtain ⟨⟨result,w,h,t⟩,run,answer⟩ := spec_imp_exists (solve here pass)
    simp only [core.result.Result.Insts.CoreOpsTry.branch,run,bind_ok,uncurry,spec_ok]
    exact answer.discard_world.prepend fits paid
  · change a = .Err reason at err
    subst a
    simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid fits stop rfl

open Lemma.Size QueryContract RequiredLoop

/-- On an actual memo entry, pay for the empty accepting world first, then
    charge all solver requests after those reservations. -/
theorem RequiredHost.public_required_keys (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {way : Usize} (slots : SlotsAt query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1))
    (entries : FreshHost outcome.Entry host m live dense)
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    {slot part link : Usize}
    (buffers : AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    {header : Usize} (layout : Conditions.GuardLayout host m live flag header es bound)
    (space : 18 * (heap.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_required_keys host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.required_keys ctx heap memo pi) r ⦄ := by
  obtain ⟨scan,dispatch,_⟩ := spec_imp_exists (use_scan_spec hin)
  by_cases inspects : scan = true
  · obtain ⟨i,e,found,get,eq⟩ := located hin
    rw [select_checked host state dispatch found,select_required dispatch found,
      ite_eq_left inspects,ite_eq_left inspects]
    have allowance := inspection_budget c π
    have count := Inspection.place_bound hin.setup hin.total hin.entry (i.val+1)
    have credit : Inspection.Credit c.prog es (i.val+1) ⟨{e.place},∅⟩ heap.cells.val.length bound := by
      refine ⟨Inspection.Scope π.frame,Inspection.scope_closed _ _,?_,by omega⟩
      intro q hq
      have same : q = e.place := hq
      rw [same,eq]
      exact .inl .refl
    have small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ bound := by
      intro a ha
      have good := (CleanEntry.entry_round hin.setup hin.total (O := fun _ _ => False)
        (E := fun _ _ => False) ha).1
      refine (strictParts_le_parts _).trans ?_
      obtain ⟨d,Γ,ann,typed⟩ := QueryDepthW.Family.good_placeTyW good
      rcases Lemma.Machine.occ_hasExpr typed.1 with h | ⟨u,v,h⟩
      · have max : a.place.expr.parts.length ≤ c.prog.mostParts := Program.parts_le h
        omega
      · rw [h]; simp [Expr.parts]
    have freshFlags := layout.bits
    have fit := layout.marks b
    have len : i.val + 1 ≤ es.length := (List.getElem?_eq_some_iff.mp get).1
    have room := b.layout.room
    refine spec_mono (Inspection.checked hin.total.1 get hin.wf.2.2.1 hin.memo credit hin.wf.1.1
      hin.rep.1 hin.wf.2.2.2.2 b.records.merge runtime b.records.width (by omega)
      b.layout.cells items small freshFlags ((Nat.mul_le_mul_right _ len).trans_lt fit)
      active paid) ?_
    rintro r ⟨writes,layout,success | stopped⟩
    · obtain ⟨here,pass,direct,_⟩ := success
      exact WorldEnded.granted layout here pass (by simp only [direct,uncurry,bind_ok])
    · obtain ⟨reason,err,stop⟩ := stopped
      exact WorldEnded.stopped paid layout stop err
  obtain ⟨i,e,found,get,same⟩ := located hin
  obtain ⟨root,read,input⟩ := hin.at_memo get same
  obtain ⟨_,w,_,init,hc,hk,world,ways,glob,prev,run⟩ :=
    b.accepting_run runtime items fresh input buffers links bytes space
  have fit : 64 * (heap.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits := by
    have cells := b.layout.cells
    have width := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m.bits - 1 ≤ Usize.numBits by rw [b.records.width]; omega)
    omega
  refine b.records.required_entry b.layout slots wayBytes entries found
    (by rwa [Bool.eq_false_iff.mpr inspects] at dispatch) init ?_ active paid
  intro s history here pass
  exact Conditions.checked_dependencies b runtime items layout input read (by simp [get,same])
    hc hk world ways glob prev space fit pass (run here pass)

/-- The sort of the keys asks the host for nothing, so the checked `required` ends as its search does. -/
theorem WorldEnded.required_sorted {c : Ctx} {es : List Entry} {π : Place}
    (hin : QueryInputs ctx heap c memo es pi π)
    (done : eval.query.try_required_keys host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.required_keys ctx heap memo pi) r ⦄) :
    eval.query.try_required host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.required ctx heap memo pi) r ⦄ := by
  unfold eval.query.try_required
  refine spec_bind done ?_
  rintro ⟨r,h,s⟩ ⟨writes,fits,⟨here,pass,direct⟩ | ⟨reason,err,stop⟩⟩
  · have found := (post_spec (required_keys_call hin)).out direct
    cases r with
    | Err =>
      simp only [uncurry,KeySort.in_order_err,bind_ok,spec_ok]
      exact ⟨writes,fits,.inl ⟨here,pass,by
        simp only [eval.required,direct,uncurry,KeySort.in_order_err,bind_ok]⟩⟩
    | Ok keys =>
      obtain ⟨sorted,call,_⟩ := KeySort.in_order_ok found.2.2.1 found.1
      simp only [uncurry,call,bind_ok,spec_ok]
      exact ⟨writes,fits,.inl ⟨here,pass,by
        simp only [eval.required,direct,uncurry,call,bind_ok]⟩⟩
  · change r = .Err reason at err
    subst err
    simp only [uncurry,KeySort.in_order_err,bind_ok,spec_ok]
    exact ⟨writes,fits,.inr ⟨reason,rfl,stop⟩⟩

/-- The checked `required` on an actual memo entry. -/
theorem RequiredHost.public_required (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {way : Usize} (slots : SlotsAt query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1))
    (entries : FreshHost outcome.Entry host m live dense)
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    {slot part link : Usize}
    (buffers : AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    {header : Usize} (layout : Conditions.GuardLayout host m live flag header es bound)
    (space : 18 * (heap.cells.val.length + requiredCost c π + 1) + 1 ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_required host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.required ctx heap memo pi) r ⦄ :=
  WorldEnded.required_sorted hin
    (b.public_required_keys runtime items fresh slots wayBytes entries hin buffers links bytes layout space
      active paid)

/-- Under the existing work allowance every checked return is the specified
    mandatory result or the first allocation refusal. In particular a host
    granting every request cannot stop the solver. -/
theorem WorldEnded.required_answer {c : Ctx} {es : List Entry} {π : Place}
    (hin : QueryInputs ctx heap c memo es pi π)
    (room : 64 * (heap.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits)
    {r : core.result.Result query.machine.RequiredKeys storage.Stop × eval.heap.Heap × M}
    (done : WorldEnded m live prior id (eval.required ctx heap memo pi) r) :
    ∃ writes, Addressable m.bits writes ∧
      ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ RequiredGood c π r.2.1 keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) := by
  obtain ⟨writes,fits,out⟩ := done
  refine ⟨writes,fits,?_⟩
  rcases out with ⟨here,pass,direct⟩ | ⟨reason,err,stop,rfl,denied⟩
  · obtain ⟨keys,same⟩ := requiredWork_holds _ _ _ _ _ _ _ hin room _ _ direct
    obtain ⟨result,h,call,good⟩ := requiredCorrect_holds _ _ _ _ _ _ _ hin
    rw [direct,same] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨here,pass,keys,same,good⟩
  · exact .inr ⟨err,stop,denied⟩

end Lemma.Ir.Execution
