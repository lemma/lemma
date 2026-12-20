module
public import Proofs.Plan.DeclarationStorage
public import Proofs.Plan.SpotIdentity
public import Proofs.Plan.SpotStorage
public import Specification.Link.Checked
public import Proofs.Plan.RoomStorage
public import Proofs.Plan.CheckedRootWalk
public import Proofs.Plan.Room
public import Proofs.Plan.CheckedFacts

/-! The three users of the checked annotation buffers. Each invocation starts
at its own position in the host's allocation history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open HeapSpec

variable {M α : Type} {host : eval.storage.Storage M} {m : Machine}
  {state : M} {prior : List Event} {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : WalkGrowth} {edges : Growth}

/-- A successful ordinary call fixes the entire result of the checked call,
unless the allocator refused a buffer. This includes planner diagnostics. -/
def Preserves (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (ordinary : Result (core.result.Result α eval.storage.Stop))
    (checked : Result (core.result.Result α eval.storage.Stop × M)) : Prop :=
  ∀ r, ordinary = ok r → ∃ next,
    (checked = ok (r,next) ∧ live next history ∧ Passed m history) ∨
    (checked = ok (.Err .Refused,next) ∧ ∃ bytes, ResourceFailureAt m history (.refused bytes))

/-- A definition's root count agrees with the row counter before allocating.
A refusal preserves the entire prefix and excludes any later requests. -/
theorem reserve_roots {rp P} {d : Usize} {dl : Nat} {D : Definition} (A : Annotations)
    {stride : Usize} (physical : FreshHost plan.occurrences.Root host m live stride)
    (size : stride.val ≤ 5 * (Usize.numBits / 8)) (width : m.bits = Usize.numBits)
    (here : live state prior) (passed : Passed m prior)
    (prog : ProgramRep rp P) (fit : P.Fits) (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    let count := (D.rootsOf A dl).length
    let history := prior ++ freshEvents count stride.val
    ∃ rd n, rp.definitions.val[d.val]? = some rd ∧
      plan.room.count_rows (alloc.vec.Vec.len rd.members) (alloc.vec.Vec.deref rd.tables) =
        ok (.Ok n) ∧ n.val = count ∧ n.val = rootCount rd ∧
      (eval.storage.reserve host state (alloc.vec.Vec.new plan.occurrences.Root) n ⦃ r =>
        r.2.2 = alloc.vec.Vec.new plan.occurrences.Root ∧
        match r.1 with
        | .Ok _ => live r.2.1 history ∧ Passed m history ∧
            Backed host state r.2.1 (alloc.vec.Vec.new plan.occurrences.Root) count 0#usize
        | .Err reason => reason = .Refused ∧ ∀ rest, ResourceFailureAt m
            (history ++ rest) (.refused (count * stride.val)) ⦄) := by
  obtain ⟨rd,n,get,call,eq,countEq⟩ := counted_roots (A := A) prog fit hd hD
  dsimp only
  refine ⟨rd,n,get,call,eq,countEq,?_⟩
  rw [← eq]
  exact fresh_reserve physical n here passed width (by
    rw [width,eq]
    exact (root_layout fit hD size).2)

structure PlannerHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry header root stride app spot : Usize) (g : WalkGrowth) (edges : Growth) : Prop where
  spots : FreshHost plan.reports.Spot host m live spot
  spotSize : spot.val ≤ 32
  graph : EdgeWrites edges host m live word
  tables : FactHost host m live header
  applicationSize : app.val ≤ 6 * (Usize.numBits / 8)
  applications : FreshHost plan.occurrences.Application host m live app
  occurrenceSize : stride.val ≤ 32
  output : WritesAt g.output host m live stride
  stack : ∀ i, WritesAt (g.stack i) host m live stride
  counting : CountingHost host m live word entry
  small : header.val ≤ 24
  rootSize : root.val ≤ 5 * (Usize.numBits / 8)
  roots : FreshHost plan.occurrences.Root host m live root
  headers : FreshHost (alloc.vec.Vec plan.occurrences.Occurrence) host m live header

noncomputable def reportStorage (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (word entry header root stride app spot : Usize) (g : WalkGrowth) (edges : Growth) : List Event :=
  match okOpt (plan.room.room rp ra) with
  | some (.Ok _) => freshEvents rp.definitions.val.length header.val ++
      g.definitions A root.val stride.val 0 P.definitions ++ applicationEvents P A app.val ++
      (factEvents P A header.val word.val ++ sealEvents P A edges header.val word.val) ++
        (spotEvents P spot.val ++ indexEvents P.memberCount word.val entry.val)
  | _ => []

private theorem failure_append {history : List Event} {reason : ResourceFailure}
    (failure : ResourceFailureAt m history reason) (tail : List Event) :
    ResourceFailureAt m (history ++ tail) reason := by
  obtain ⟨before,e,after,eq,stop,passed⟩ := failure
  exact ⟨before,e,after ++ tail,by simp [eq],stop,passed⟩

private theorem inputs_of_room {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (hp : P.Representable)
    (room : plan.room.room d.program d.annotations = ok (.Ok ())) :
    WalkInputs d.program d.annotations P A := by
  obtain ⟨r,call,post⟩ := measured_room rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp
  rw [room,ok.injEq] at call
  subst r
  exact ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,post⟩

open plan.occurrences ControlFlow

theorem indexed_walk {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {a b : eval.table.KeyTable} (left : KeyTableRep a (onTwo (memberAnnAt ra)))
    (right : KeyTableRep b (onTwo (memberAnnAt ra))) (d : Usize) :
    indexed_roots rp ra d a (alloc.vec.Vec.new _) =
      indexed_roots rp ra d b (alloc.vec.Vec.new _) := by
  unfold indexed_roots
  rw [same_member_roots left right]

private theorem walk_inputs {rp ra P A} (hin : WalkInputs rp ra P A)
    {a : eval.table.KeyTable} (left : KeyTableRep a (onTwo (memberAnnAt ra)))
    {i : Usize} {D : Definition} (hd : NatRep i i.val) (hD : P.definitions[i.val]? = some D) :
    ∃ roots, indexed_roots rp ra i a (alloc.vec.Vec.new _) = ok roots ∧
      List.Forall₂ (RootEntryRep rp ra) roots.val (D.rootsOf A i.val) := by
  obtain ⟨roots,run,rep⟩ := spec_imp_exists (roots_walk_spec rp ra P A hin i i.val D hd hD)
  have size := hin.2.2.2.2.2.2
  unfold DataRoom at size
  have := nodeLimit_room.1
  have large := nodeLimit_large
  obtain ⟨idx,built,table⟩ := spec_imp_exists (TableSpec.member_ann_table_spec ra (by omega))
  unfold roots_of at run
  rw [built,bind_ok] at run
  exact ⟨roots,by rw [indexed_walk left table]; exact run,rep⟩

private theorem collect_unfold (inst : RootBuffer M) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (idx : eval.table.KeyTable)
    (out : alloc.vec.Vec (alloc.vec.Vec Occurrence)) (s : M) (i : Usize) :
    collect_loop inst rp ra idx out s i = (do
      let action ← collect_loop.body inst rp ra idx out s i
      match action with
      | .cont q => collect_loop inst rp ra idx q.1 q.2.1 q.2.2
      | .done x => ok x) := by
  unfold collect_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

/-- The allocated root buffers follow definition order. Each recursive call
starts at the host state returned by the preceding reservation. -/
theorem collect_checked {state : M} {prior : List Event} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {a b : eval.table.KeyTable} {P : Program} (A : Annotations)
    (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (inputs : WalkInputs rp ra P A)
    (left : KeyTableRep a (onTwo (memberAnnAt ra)))
    (right : KeyTableRep b (onTwo (memberAnnAt ra)))
    (here : live state prior) (passed : Passed m prior)
    (i : Usize) (out v : alloc.vec.Vec (alloc.vec.Vec Occurrence))
    (direct : collect_loop Direct.Insts.Lemma_irPlanOccurrencesRootBuffer rp ra b out () i =
      ok (.Ok v,())) :
    let history := prior ++ g.definitions A root.val stride.val i.val (P.definitions.drop i.val)
    ∃ next, (collect_loop (RootBuffer.Blanket host) rp ra a out state i =
        ok (.Ok v,next) ∧ live next history ∧ Passed m history) ∨
      (collect_loop (RootBuffer.Blanket host) rp ra a out state i =
        ok (.Err .Refused,next) ∧ ∃ bytes, ResourceFailureAt m history (.refused bytes)) := by
  dsimp only
  have prog := inputs.1
  have fit := inputs.2.2.2.2.1
  rw [collect_unfold] at direct ⊢
  by_cases hl : i < alloc.vec.Vec.len rp.definitions
  · have valid := (vec_len_lt rp.definitions i).mp hl
    have plen : rp.definitions.val.length = P.definitions.length := prog.1.length_eq
    have hd : NatRep i i.val := ⟨rfl,lt_trans (by omega) fit.2.2.1.1⟩
    obtain ⟨D,hD⟩ : ∃ D, P.definitions[i.val]? = some D :=
      ⟨P.definitions[i.val], List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨rd,n,get,count,eq,nr,spec⟩ := reserve_roots A physical.roots physical.rootSize
      physical.counting.width here passed prog fit hd hD
    obtain ⟨⟨response,after,buf⟩,reserve,rfl,result⟩ := spec_imp_exists spec
    have validP : i.val < P.definitions.length := by omega
    rw [List.drop_eq_getElem_cons validP,show P.definitions[i.val] = D from
      Option.some.inj ((List.getElem?_eq_getElem validP).symm.trans hD),
      WalkGrowth.definitions,← List.append_assoc,← List.append_assoc]
    simp only [collect_loop.body,hl,↓reduceIte,vec_index_ok get,bind_ok,uncurry,
      Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.roots,
      RootBuffer.Blanket.roots,count,reserve,core.result.Result.Insts.CoreOpsTry.branch] at direct ⊢
    cases response with
    | Err reason =>
      obtain ⟨rfl,denied⟩ := result
      rw [List.append_assoc (prior ++ _)]
      refine ⟨after,.inr ⟨?_,_,denied _⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_ok]
    | Ok value =>
      obtain ⟨roots,built,hR⟩ := walk_inputs inputs left hd hD
      have total := (rootsOcc_length_le (D.rootsOf A i.val)).trans (rootsOf_size_le_spot hD)
      have bound := inputs.2.2.2.2.2.1
      have sz := lt_of_le_of_lt (Nat.mul_le_mul_right stride.val total)
        (layout_of_room bound physical.occurrenceSize)
      obtain ⟨r,walk,trace,oc,rfl,rel⟩ := spec_imp_exists
        (def_occ_loop_spec inputs roots _ hR (rootsOf_hasExpr hD)
          (by have := rootsOf_size_le_spot (A := A) hD; omega)
          (alloc.vec.Vec.new _) 0#usize (Nat.zero_le _) (by simp))
      obtain ⟨next,decision⟩ := checked_roots (g := g) physical.output physical.stack
        physical.counting.width result.1 result.2.1 inputs roots (alloc.vec.Vec.new _) 0#usize
        (D.rootsOf A i.val) [] (by simpa using hR) (rootsOf_hasExpr hD) List.Forall₂.nil
        (by simp) (by simp only [List.length_nil,Nat.zero_add]; omega)
        (by simpa [physical.counting.width] using sz) oc walk
      simp only [directRoots] at walk
      simp only [indexed_occurrences,indexed_walk right left,built,bind_ok,walk,uncurry] at direct ⊢
      rcases decision with ⟨walked,alive,success⟩ | ⟨bytes,err,fail⟩
      · obtain ⟨action,step,tail⟩ := (bind_eq_ok ..).mp direct
        obtain ⟨out',push,rest'⟩ := (bind_eq_ok ..).mp step
        obtain ⟨j,inc,actionEq⟩ := (bind_eq_ok ..).mp rest'
        obtain ⟨k,add,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        rw [inc,ok.injEq] at add
        subst k
        have hj : j.val = i.val + 1 := by scalar_tac
        rw [← ok_injective actionEq] at tail
        simp only [walked,uncurry,bind_ok,push,inc]
        rw [← hj]
        exact collect_checked A physical inputs left right alive success j out' v tail
      · refine ⟨next,.inr ⟨?_,bytes,fail _⟩⟩
        simp [err,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · have last : rp.definitions.val.length ≤ i.val :=
      Nat.le_of_not_gt (fun h => hl ((vec_len_lt rp.definitions i).mpr h))
    simp only [collect_loop.body,hl,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    have len := prog.1.length_eq
    rw [List.drop_eq_nil_of_le (by omega : P.definitions.length ≤ i.val),WalkGrowth.definitions,List.append_nil]
    refine ⟨state,.inl ⟨?_,here,passed⟩⟩
    simp [collect_loop.body,hl,bind_ok,direct.1]
termination_by rp.definitions.val.length - i.val
decreasing_by omega

theorem checked_calls {d : PlanData} {P : Program} {A : Annotations}
    (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A) :
    let full := prior ++ roomEvents d.program d.annotations word entry
    Preserves m live (full ++ reportStorage d.program d.annotations P A word entry header root stride app spot g edges) (plan.plan d.program d.annotations)
      (plan.try_plan host d.program d.annotations state) ∧
    Preserves m live full (plan.input_lists.missing_list_fallback d.program d.annotations)
      (plan.input_lists.try_missing_list_fallback host d.program d.annotations state) ∧
    Preserves m live full (eval.context.Prepared.new d.program d.annotations)
      (eval.context.Prepared.try_new host d.program d.annotations state) := by
  obtain ⟨⟨out,next⟩,call,decision⟩ := spec_imp_exists
    (try_room_spec physical.counting here passed rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp)
  dsimp only
  unfold plan.try_plan plan.input_lists.try_missing_list_fallback eval.context.Prepared.try_new
  unfold plan.room.try_room
  simp only [call,bind_ok,uncurry]
  rcases decision with ⟨room,alive,fits,_,lookup⟩ | ⟨refusal,failure⟩
  · dsimp only at room alive
    unfold plan.plan plan.input_lists.missing_list_fallback eval.context.Prepared.new
    cases out with
    | Err s =>
      change plan.room.room d.program d.annotations = ok (.Err s) at room
      simp [reportStorage,room,show okOpt (ok (core.result.Result.Err s : core.result.Result Unit eval.storage.Stop)) = some (.Err s) from rfl,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨?_,?_,?_⟩ <;> intro r hr <;> exact ⟨next,.inl ⟨by rw [← ok_injective hr],alive,fits⟩⟩
    | Ok idx =>
      obtain ⟨left,b,built,right⟩ := lookup idx rfl
      change plan.room.room d.program d.annotations = ok (.Ok ()) at room
      simp only [room,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,uncurry]
      refine ⟨?_,?_,?_⟩
      · intro r hr
        have layout := definition_layout rep.1 (inputs_of_room rep hp room).2.2.2.2.1 physical.small
        obtain ⟨⟨response,after,occs⟩,reserve,rfl,result⟩ := spec_imp_exists
          (fresh_reserve physical.headers (alloc.vec.Vec.len d.program.definitions) alive fits
            physical.counting.width (by simpa [physical.counting.width] using layout))
        unfold reportStorage
        rw [room,show okOpt (ok (core.result.Result.Ok () : core.result.Result Unit eval.storage.Stop)) =
          some (.Ok ()) from rfl]
        simp only [reserve,bind_ok,uncurry]
        cases response with
        | Err reason =>
          obtain ⟨rfl,fail⟩ := result
          refine ⟨after,.inr ⟨?_,d.program.definitions.val.length * header.val,?_⟩⟩
          case refine_2 =>
            simpa [List.append_assoc] using fail
              (g.definitions A root.val stride.val 0 P.definitions ++ applicationEvents P A app.val ++
      (factEvents P A header.val word.val ++ sealEvents P A edges header.val word.val) ++
        (spotEvents P spot.val ++ indexEvents P.memberCount word.val entry.val))
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok value =>
          obtain ⟨v,hv,eq⟩ := (bind_eq_ok ..).mp hr
          unfold plan.verdict at hv
          obtain ⟨reports,reportsRun,finish⟩ := (bind_eq_ok ..).mp hv
          unfold plan.reports at reportsRun
          obtain ⟨shared,newRun,into⟩ := (bind_eq_ok ..).mp reportsRun
          unfold plan.Shared.new at newRun
          obtain ⟨table,allRun,fromTable⟩ := (bind_eq_ok ..).mp newRun
          unfold plan.occurrences.all_occurrences at allRun
          rw [built,bind_ok] at allRun
          obtain ⟨⟨res,u⟩,direct,ret⟩ := (bind_eq_ok ..).mp allRun
          cases u
          cases res with
          | Err reason => simp [uncurry] at ret
          | Ok table' =>
            change ok table' = ok table at ret
            rw [ok.injEq] at ret
            subst table'
            obtain ⟨last,decision⟩ := collect_checked A physical (inputs_of_room rep hp room)
              left right result.1 result.2.1 0#usize (alloc.vec.Vec.new _) table direct
            simp only [← List.append_assoc,alloc.vec.Vec.len_val] at decision ⊢
            rw [List.append_assoc _ (factEvents ..) (sealEvents ..),List.append_assoc _ (_ ++ sealEvents ..) (spotEvents ..),
              List.append_assoc _ ((_ ++ sealEvents ..) ++ spotEvents ..) (indexEvents ..)]
            rcases decision with ⟨run,alive',fits'⟩ | ⟨run,bytes,denied⟩
            · have measured := inputs_of_room rep hp room
              have inputs : PlanInputs d.program d.annotations P A :=
                ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,measured.2.2.2.2.1,
                  ⟨ha.1,lt_nodeLimit ha.2.1 measured.2.2.2.2.2.1,ha.2.2⟩,measured.2.2.2.2.2.2⟩
              obtain ⟨oc,ordinary,stored⟩ := all_occurrences_spec _ _ _ _ inputs
                Produce.definitionOccurrences_proof
              unfold plan.occurrences.all_occurrences at ordinary
              rw [built,bind_ok] at ordinary
              simp only [plan.occurrences.collect,direct,uncurry,bind_ok,ok.injEq] at ordinary
              subst oc
              obtain ⟨n,count,exactCount,emitted,write,history,used,rel⟩ := application_storage inputs
                (alloc.vec.Vec.deref table) (by rw [deref_val]; exact stored)
              have space := application_layout inputs.2.2.2.2.2.1 physical.applicationSize
              obtain ⟨⟨decision,next,apps⟩,grant,rfl,outcome⟩ := spec_imp_exists
                (fresh_reserve physical.applications n alive' fits' physical.counting.width
                  (by simpa [physical.counting.width,exactCount] using space))
              unfold applicationEvents
              rw [← exactCount]
              simp only [plan.occurrences.collect,run,bind_ok,uncurry,count,grant]
              cases decision with
              | Err why =>
                obtain ⟨rfl,fail⟩ := outcome
                refine ⟨next,.inr ⟨?_,n.val * app.val,fail _⟩⟩
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
              | Ok u =>
                simp only [plan.Shared.from_occurrences,write,bind_ok] at fromTable
                obtain ⟨facts,builtFacts,equal⟩ := (bind_eq_ok ..).mp fromTable
                simp only [ok.injEq] at equal
                subst shared
                obtain ⟨lastState,verdict⟩ := checked_facts physical.graph physical.tables physical.counting
                  physical.small outcome.1 outcome.2.1 inputs rel builtFacts
                rw [← List.append_assoc,← List.append_assoc]
                rcases verdict with ⟨built,alive,passed⟩ | ⟨stop,bytes,denied⟩
                · obtain ⟨r,cap,k,rfl,hk⟩ := spec_imp_exists
                    (spot_capacity_spec inputs.1 inputs.2.2.2.2.1 A)
                  have space := (spot_layout inputs.2.2.2.2.1 physical.spotSize).2
                  obtain ⟨⟨decision,finalState,slots⟩,reserveSpots,rfl,status⟩ := spec_imp_exists
                    (fresh_reserve physical.spots k alive passed physical.counting.width
                      (by simpa [physical.counting.width,hk] using space))
                  unfold spotEvents
                  rw [← hk]
                  simp only [bind_ok,write,built,uncurry,cap,reserveSpots]
                  cases decision with
                  | Ok granted =>
                    obtain ⟨len,start,members,countDecl,_,onIndex,buildIndex,ht,_⟩ :=
                      declaration_storage physical.counting status.1 status.2.1 inputs.1 inputs.2.2.2.2.1
                    obtain ⟨u,indexStatus⟩ := onIndex
                    refine ⟨u,?_⟩
                    rcases indexStatus with ⟨made,liveEnd,passedEnd⟩ | ⟨refused,bytes,failed⟩
                    · obtain ⟨old,oldRun,oldRel⟩ := spec_imp_exists
                        (TableSpec.member_table_spec d.program (Encode.members_room inputs.1 inputs.2.2.2.2.1))
                      obtain ⟨hb,hnm,hnd⟩ := spots_bounds P A inputs.2.2.2.2.1 inputs.2.2.2.2.2.1
                      obtain ⟨before,oldSpots,oldRep⟩ := spec_imp_exists
                        (spots_spec d.program P inputs.1 old oldRel hb hnm hnd)
                      obtain ⟨after,newSpots,newRep⟩ := spec_imp_exists
                        (spots_spec d.program P inputs.1 members ht hb hnm hnd)
                      have same := same_spots newRep oldRep
                      subst after
                      simp only [oldRun,oldSpots,bind_ok] at into
                      refine .inl ⟨?_,liveEnd,passedEnd⟩
                      simp only [countDecl,made,uncurry,bind_ok,buildIndex,newSpots,into,finish,← ok_injective eq]
                    · refine .inr ⟨?_,bytes,failed⟩
                      simp [countDecl,refused,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from]
                  | Err reason =>
                    obtain ⟨rfl,fail⟩ := status
                    refine ⟨finalState,.inr ⟨?_,k.val * spot.val,?_⟩⟩
                    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from]
                    · exact fail _
                · refine ⟨lastState,.inr ⟨?_,bytes,failure_append (failure_append denied _) _⟩⟩
                  simp [write,stop,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from]
            · refine ⟨last,.inr ⟨?_,bytes,failure_append (failure_append denied _) _⟩⟩
              simp [plan.occurrences.collect,run,bind_ok,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
      all_goals
        intro r hr
        obtain ⟨v,hv,eq⟩ := (bind_eq_ok ..).mp hr
        exact ⟨next,.inl ⟨by rw [hv,bind_ok,← ok_injective eq],alive,fits⟩⟩
  · dsimp only at refusal
    subst out
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_ok]
    refine ⟨?_,fun _ _ => ⟨next,.inr ⟨rfl,failure⟩⟩,fun _ _ => ⟨next,.inr ⟨rfl,failure⟩⟩⟩
    intro _ _
    obtain ⟨bytes,denied⟩ := failure
    exact ⟨next,.inr ⟨rfl,bytes,by
      simpa only [List.append_assoc] using
        failure_append denied (reportStorage d.program d.annotations P A word entry header root stride app spot g edges)⟩⟩

variable {ordinary : Result (core.result.Result α eval.storage.Stop)}
  {checked : Result (core.result.Result α eval.storage.Stop × M)}
  {history : List Event} {r : core.result.Result α eval.storage.Stop}

private theorem failure_meets {events : List Event} {law : α → Prop} {cause : ResourceFailure}
    (fail : ResourceFailureAt m events cause) :
    (Run.stopped cause).Meets m events law := by
  refine ⟨(fun h => nomatch h),(fun _ h => nomatch h),?_,?_⟩
  · intro other h
    cases h
    exact fail
  · intro input enough
    exact absurd fail (no_failure input enough _)

/-- The ordinary law and its index bound transfer to a machine that may
refuse any of the checked allocations. The first refusal takes priority over
a later index stop. -/
theorem Preserves.meets {work : Nat} {law : α → Prop}
    (same : Preserves m live history ordinary checked)
    (width : m.bits = Usize.numBits) (call : ordinary = ok r)
    (post : match r with
      | .Ok a => law a
      | .Err s => StopFor work s) :
    (runChecked m history work checked).Meets m (history ++ demand work) law := by
  obtain ⟨next, ⟨actual,_,fits⟩ | ⟨actual,bytes,denied⟩⟩ := same r call
  · unfold runChecked
    rw [actual,show okOpt (ok (r,next)) = some (r,next) from rfl]
    cases r with
    | Ok value =>
      exact ⟨(fun h => nomatch h),(fun _ h => by cases h; exact post),
        (fun _ h => nomatch h),fun _ _ => ⟨value,rfl⟩⟩
    | Err s =>
      obtain ⟨rfl,big⟩ := post
      apply failure_meets
      exact ⟨history,.index (64 * work),[],rfl,by simp [Event.check,width,big],fits⟩
  · unfold runChecked
    rw [actual, show okOpt (ok (core.result.Result.Err eval.storage.Stop.Refused,next) :
      Result (core.result.Result α eval.storage.Stop × M)) = some (.Err .Refused,next) from rfl]
    simp only [stopped_iff.mpr denied]
    exact failure_meets (failure_append denied _)

/-- On a granted history the checked result is the ordinary result. -/
theorem Preserves.granted (same : Preserves m live history ordinary checked)
    (call : ordinary = ok r) (passed : Passed m history) :
    ∃ next, checked = ok (r,next) ∧ live next history := by
  obtain ⟨next, ⟨result,alive,_⟩ | ⟨_,bytes,fail⟩⟩ := same r call
  · exact ⟨next,result,alive⟩
  · obtain ⟨fits,enough⟩ := passed_iff.mp passed
    exact absurd fail (no_failure fits enough _)

/-- The successful checked result can be used by every ordinary consumer. -/
theorem Preserves.success {x : α} {next : M}
    (same : Preserves m live history ordinary checked) (call : ordinary = ok r)
    (actual : checked = ok (.Ok x,next)) :
    ordinary = ok (.Ok x) ∧ live next history ∧ Passed m history := by
  obtain ⟨after, ⟨result,alive,fits⟩ | ⟨result,_⟩⟩ := same r call
  · rw [actual,ok.injEq,Prod.mk.injEq] at result
    exact ⟨by rw [result.1,call],result.2.symm ▸ alive,fits⟩
  · simp [actual,ok.injEq] at result

/-- For an ordinary return, allocation refusal is equivalent to failure
of the event history. An index stop has its own, separate cause. -/
theorem Preserves.refused {x : α} (same : Preserves m live history ordinary checked)
    (call : ordinary = ok (.Ok x)) :
    (∃ next, checked = ok (.Err .Refused,next)) ↔
      ∃ bytes, ResourceFailureAt m history (.refused bytes) := by
  obtain ⟨next, ⟨actual,_,fits⟩ | ⟨actual,denied⟩⟩ := same _ call
  · constructor
    · rintro ⟨after,refusal⟩
      simp [actual,ok.injEq] at refusal
    · rintro ⟨bytes,fail⟩
      obtain ⟨input,enough⟩ := passed_iff.mp fits
      exact absurd fail (no_failure input enough _)
  · exact ⟨fun _ => denied,fun _ => ⟨next,actual⟩⟩

private theorem prefix_passed {tail : List Event} (hp : Passed m (history ++ tail)) :
    Passed m history := by
  intro before a after eq
  apply hp before a (after ++ tail)
  simp [eq]

def PreparedCalls (host : eval.storage.Storage M) (state : M) (d : PlanData)
    (p : eval.context.Prepared) : Prop :=
  ∃ planned listed ready,
      plan.try_plan host d.program d.annotations state = ok (.Ok (.Ok ()),planned) ∧
      plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
        ok (.Ok none,listed) ∧
      eval.context.Prepared.try_new host d.program d.annotations listed = ok (.Ok p,ready)

/-- Admission and preparation use the same host decisions in sequence.
The three successful ordinary calls return exactly their results if and only
if the full sequence of counting allocations is granted. -/
theorem preparation_iff {d : PlanData} {P : Program} {A : Annotations}
    {p : eval.context.Prepared} (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    PreparedCalls host state d p ↔
    Passed m (prior ++ events ++ reportStorage d.program d.annotations P A word entry header root stride app spot g edges ++ events ++ events) := by
  have one := (checked_calls physical here passed rep hp ha).1
  constructor
  · rintro ⟨s,t,u,first,second,third⟩
    obtain ⟨_,hs,ps⟩ := one.success verdict first
    obtain ⟨_,ht,pt⟩ := (checked_calls physical hs ps rep hp ha).2.1.success lists second
    exact ((checked_calls physical ht pt rep hp ha).2.2.success prepared third).2.2
  · intro full
    have pt := prefix_passed full
    have ps := prefix_passed pt
    obtain ⟨s,first,hs⟩ := one.granted verdict ps
    obtain ⟨t,second,ht⟩ := (checked_calls physical hs ps rep hp ha).2.1.granted lists pt
    obtain ⟨u,third,_⟩ := (checked_calls physical ht pt rep hp ha).2.2.granted prepared full
    exact ⟨s,t,u,first,second,third⟩

private theorem grant_prefix {tail : List Event} (g : Granted m (history ++ tail)) :
    Granted m history := by
  intro before n after eq
  apply g before n (after ++ tail)
  simp [eq]

/-- A host that grants the required storage need not supply a separate proof
of the signed layout bounds or the index arithmetic of these buffers. -/
theorem Preserves.of_grants (same : Preserves m live history ordinary checked)
    (call : ordinary = ok r) (g : Granted m history) :
    ∃ next, checked = ok (r,next) ∧ live next history ∧ Passed m history := by
  obtain ⟨next, success | ⟨_,bytes,before,event,after,eq,denied,_⟩⟩ := same r call
  · exact ⟨next,success⟩
  · cases event with
    | allocate n =>
      have grant := g before n after eq
      simp [Event.check,grant] at denied
    | _ => simp [Event.check] at denied

theorem preparation_grants {d : PlanData} {P : Program} {A : Annotations}
    {p : eval.context.Prepared} (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    PreparedCalls host state d p ↔
    Granted m (prior ++ events ++ reportStorage d.program d.annotations P A word entry header root stride app spot g edges ++ events ++ events) := by
  have full := preparation_iff physical here passed rep hp ha verdict lists prepared
  constructor
  · exact fun returns => (passed_iff.mp (full.mp returns)).2.2
  · intro grants
    obtain ⟨s,first,hs,ps⟩ := (checked_calls physical here passed rep hp ha).1.of_grants
      verdict (grant_prefix (grant_prefix grants))
    obtain ⟨t,second,ht,pt⟩ := (checked_calls physical hs ps rep hp ha).2.1.of_grants
      lists (grant_prefix grants)
    obtain ⟨u,third,_,_⟩ := (checked_calls physical ht pt rep hp ha).2.2.of_grants prepared grants
    exact ⟨s,t,u,first,second,third⟩

end Lemma.Link.PlanRoom
