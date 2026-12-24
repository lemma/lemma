module
import Specification.Link.Answering
import Proofs.Plan.Decisions
public import Proofs.Reasons.DiagnosticDelivery
public import Proofs.Plan.UnitStorage
public import Proofs.Plan.SizeLayouts
public import Specification.Ir.LookupStorage
public import Proofs.Plan.DeclarationStorage
public import Proofs.Plan.SpotIdentity
public import Proofs.Plan.SpotStorage
public import Specification.Link.Checked
public import Proofs.Plan.SizeStorage
public import Proofs.Plan.CheckedRootWalk
public import Proofs.Plan.CheckedNames
public import Proofs.Plan.Room
public import Proofs.Plan.CheckedFacts
public import Proofs.Plan.CheckedSites

/-! The three users of the checked annotation buffers. Each invocation starts
at its own position in the host's allocation history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open HeapSpec SC

variable {M α : Type} {host : eval.storage.Storage M} {m : Machine}
  {state : M} {prior : List Event} {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : CollectionGrowth}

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
    (size : stride.val ≤ 6 * (Usize.numBits / 8)) (width : m.bits = Usize.numBits)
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

/-- A row header and a pair of a segment and a target each occupy three words. -/
def siteStride : Usize := if Usize.numBits = 32 then 12#usize else 24#usize

theorem siteStride_size :
    siteStride.val ≤ 24 ∧ siteStride.val ≤ 3 * (Usize.numBits / 8) := by
  unfold siteStride
  have platform : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rw [platform]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

def walkStride : Usize := if Usize.numBits = 32 then 32#usize else 64#usize

theorem walkStride_size : walkStride.val ≤ 8 * (Usize.numBits / 8) := by
  unfold walkStride
  have platform : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rw [platform]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

structure PlannerHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry header root stride app spot : Usize) : Prop where
  siteHeaders : FreshHost (alloc.vec.Vec SiteEdgeData) host m live siteStride
  siteEdges : FreshHost SiteEdgeData host m live siteStride
  spots : FreshHost plan.reports.Spot host m live spot
  spotSize : spot.val ≤ 32
  tables : FactHost host m live header
  applicationSize : app.val ≤ 6 * (Usize.numBits / 8)
  applications : FreshHost plan.occurrences.Application host m live app
  occurrenceSize : stride.val ≤ 32
  counting : CountingHost host m live word entry
  small : header.val ≤ 24
  rootSize : root.val ≤ 6 * (Usize.numBits / 8)
  roots : FreshHost plan.occurrences.Root host m live root
  headers : FreshHost plan.occurrences.CheckedWalk host m live walkStride

/-- Capacity is observed at the write prefix of each distinct definition
and stack. A failed room check makes no such observation. -/
def WalkReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (prior : List Event) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (word entry root stride : Usize) (g : CollectionGrowth) : Prop :=
  plan.room.room rp ra = ok (.Ok ()) →
    g.observed (WritesAt host m live stride rp ra) A root.val stride.val word.val entry.val
      (prior ++ roomEvents rp ra word entry ++ freshEvents rp.definitions.val.length walkStride.val)
      0 P.definitions

noncomputable def reportStorage (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (word entry header root stride app spot : Usize) (g : CollectionGrowth) : List Event :=
  match okOpt (plan.room.room rp ra) with
  | some (.Ok _) => freshEvents rp.definitions.val.length walkStride.val ++
      g.definitions A root.val stride.val word.val entry.val 0 P.definitions ++ applicationEvents P A app.val ++
      (factEvents P A header.val word.val ++ sealEvents P A header.val word.val) ++
        (spotEvents P spot.val ++ indexEvents P.memberCount word.val entry.val)
  | _ => []

noncomputable def siteStorage (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (word : Usize) : List Event :=
  match okOpt (eval.context.counted_tables rp ra), okOpt eval.request.Request.new with
  | some tables, some request =>
    let ctx : eval.context.Ctx := ⟨rp,ra,tables,request⟩
    match okOpt (plan.input_lists.unbound_list ctx rp.root none) with
    | some none =>
      match okOpt (eval.query.graph.site_edges ctx) with
      | some edges => siteEvents (edges.val.map fun row => row.val.length)
          word.val siteStride.val siteStride.val
      | none => []
    | _ => []
  | _, _ => []

noncomputable def lookupStorage (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (word entry : Usize) (buffers : SearchBuffers) (lists : Bool) : List Event :=
  match okOpt (plan.room.room rp ra) with
  | some (.Ok _) => lookupEvents P.memberCount word.val entry.val
      (!lists || okOpt (plan.input_lists.needs_sites rp) == some true) ++
      (if lists && okOpt (plan.input_lists.needs_sites rp) == some true then
        unitStorage rp ra word entry buffers ++ siteStorage rp ra word else [])
  | _ => []

noncomputable def postUnits (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (word entry : Usize) (buffers : SearchBuffers) : List Event :=
  match okOpt (plan.room.room rp ra) with
  | some (.Ok ()) =>
    match okOpt (eval.context.intern_sizes rp) with
    | some out => unitStorage out ra word entry buffers
    | none => []
  | _ => []

private theorem inputs_of_room {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (room : plan.room.room d.program d.annotations = ok (.Ok ())) :
    WalkInputs d.program d.annotations P A := by
  obtain ⟨r,call,post⟩ := measured_room rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp
  rw [room,ok.injEq] at call
  subst r
  exact ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,post.1,post.2.1,post.2.2,
    ⟨ha.1,lt_nodeLimit ha.2.1 post.2.1,ha.2.2⟩⟩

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
  have size := hin.2.2.2.2.2.2.1
  unfold DataRoom at size
  have := nodeLimit_room.1
  have large := nodeLimit_large
  obtain ⟨idx,built,table⟩ := spec_imp_exists (TableSpec.member_ann_table_spec ra (by omega))
  unfold roots_of at run
  rw [built,bind_ok] at run
  exact ⟨roots,by rw [indexed_walk left table]; exact run,rep⟩

private theorem collect_unfold (inst : RootBuffer M) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (idx : eval.table.KeyTable)
    (out : alloc.vec.Vec CheckedWalk) (s : M) (i : Usize) :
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
    (physical : PlannerHost host m live word entry header root stride app spot)
    (inputs : WalkInputs rp ra P A)
    (left : KeyTableRep a (onTwo (memberAnnAt ra)))
    (right : KeyTableRep b (onTwo (memberAnnAt ra)))
    (here : live state prior) (passed : Passed m prior)
    (i : Usize) (out v : alloc.vec.Vec CheckedWalk)
    (observed : g.observed (WritesAt host m live stride rp ra) A root.val stride.val word.val entry.val
      prior i.val (P.definitions.drop i.val))
    (direct : collect_loop Direct.Insts.Lemma_irPlanOccurrencesRootBuffer rp ra b out () i =
      ok (.Ok v,())) :
    let history := prior ++ g.definitions A root.val stride.val word.val entry.val i.val (P.definitions.drop i.val)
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
      CollectionGrowth.observed] at observed
    rw [List.drop_eq_getElem_cons validP,show P.definitions[i.val] = D from
      Option.some.inj ((List.getElem?_eq_getElem validP).symm.trans hD),
      CollectionGrowth.definitions,← List.append_assoc,← List.append_assoc,← List.append_assoc]
    simp only [collect_loop.body,hl,↓reduceIte,vec_index_ok get,bind_ok,uncurry,
      Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.roots,
      RootBuffer.Blanket.roots,count,reserve,core.result.Result.Insts.CoreOpsTry.branch] at direct ⊢
    cases response with
    | Err reason =>
      obtain ⟨rfl,denied⟩ := result
      rw [List.append_assoc (prior ++ _ ++ _),List.append_assoc (prior ++ _)]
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
          (alloc.vec.Vec.new _) 0#usize (Nat.zero_le _) (by simp) (by simp))
      obtain ⟨next,decision⟩ := checked_roots (g := g.row i.val)
        physical.counting.width result.1 result.2.1 inputs roots (alloc.vec.Vec.new _) 0#usize
        (D.rootsOf A i.val) [] observed.1 (by simpa using hR) (rootsOf_hasExpr hD) List.Forall₂.nil
        (by simp) (by simp only [List.length_nil,Nat.zero_add]; omega)
        (by simpa [physical.counting.width] using sz) oc walk
      simp only [directRoots] at walk
      simp only [indexed_occurrences,indexed_walk right left,built,bind_ok,walk,uncurry] at direct ⊢
      rcases decision with ⟨walked,alive,success⟩ | ⟨bytes,err,fail⟩
      · obtain ⟨action,step,tail⟩ := (bind_eq_ok ..).mp direct
        have rows : List.Forall₂ (OccurrenceRep rp ra) (alloc.vec.Vec.deref oc.entries).val
            (D.occs A i.val) := by
          rw [deref_val,Definition.occs,Definition.roots,List.flatMap_map]
          exact rel.1
        obtain ⟨count,unique,checked,supplied⟩ := checked_names inputs hD physical.counting
          alive success _ rows
        simp only [directRoots] at checked
        simp only [checked,uncurry,bind_ok] at step
        obtain ⟨named,accepted | denied⟩ := supplied
        · obtain ⟨out',push,rest'⟩ := (bind_eq_ok ..).mp step
          obtain ⟨j,inc,actionEq⟩ := (bind_eq_ok ..).mp rest'
          obtain ⟨k,add,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
          rw [inc,ok.injEq] at add
          subst k
          have hj : j.val = i.val + 1 := by scalar_tac
          rw [← ok_injective actionEq] at tail
          simp only [walked,accepted.1,uncurry,bind_ok,push,inc]
          rw [← hj]
          exact collect_checked A physical inputs left right accepted.2.1 accepted.2.2 j out' v (by rw [hj]; exact observed.2) tail
        · obtain ⟨err,bytes,fail⟩ := denied
          refine ⟨named,.inr ⟨?_,bytes,failure_append fail _⟩⟩
          simp [walked,err,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · rw [List.append_assoc (prior ++ _ ++ _)]
        refine ⟨next,.inr ⟨?_,bytes,fail _⟩⟩
        simp [err,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · have last : rp.definitions.val.length ≤ i.val :=
      Nat.le_of_not_gt (fun h => hl ((vec_len_lt rp.definitions i).mpr h))
    simp only [collect_loop.body,hl,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    have len := prog.1.length_eq
    rw [List.drop_eq_nil_of_le (by omega : P.definitions.length ≤ i.val),CollectionGrowth.definitions,List.append_nil]
    refine ⟨state,.inl ⟨?_,here,passed⟩⟩
    simp [collect_loop.body,hl,bind_ok,direct.1]
termination_by rp.definitions.val.length - i.val
decreasing_by omega

/-- A replacement index or an expression vector can exceed the signed
allocation limit even when its element count fits a machine word. -/
def WithLayout (initialHistory sizeEvents : List Event) (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (ordinary : Result (core.result.Result α eval.storage.Stop))
    (checked : Result (core.result.Result α eval.storage.Stop × M)) : Prop :=
  Preserves m live history ordinary checked ∨
    ∃ next bytes, checked = ok (.Err .Layout,next) ∧ Passed m initialHistory ∧
      ResourceFailureAt m (initialHistory ++ sizeEvents) (.layout bytes) ∧ ResourceFailureAt m history (.layout bytes)

variable {node : Usize} {growth : Growth}

private theorem fits_of_checked_room {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (room : plan.room.room d.program d.annotations = ok (.Ok ())) :
    Annotations.Fits P A := by
  obtain ⟨r,call,post⟩ := roomRefines _ _ _ _ rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp ha
  rw [room,ok.injEq] at call
  subst r
  exact post.2.1

/-- Lists with no site check never start a search. -/
def ListReady (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (word entry : Usize) (buffers : SearchBuffers) : Prop :=
  plan.room.room rp ra = ok (.Ok ()) → plan.input_lists.needs_sites rp = ok true →
    UnitReady host m live word entry buffers rp ra
      (prior ++ roomEvents rp ra word entry ++ indexEvents P.memberCount word.val entry.val)

/-- Preparation observes expression writes only after the declaration index.
Discovery then reads the program with its interned unit sizes. -/
def PrepareReady (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (word entry node : Usize) (growth : Growth) (buffers : SearchBuffers) : Prop :=
  let base := prior ++ roomEvents rp ra word entry ++ indexEvents P.memberCount word.val entry.val
  SizeHost host m live word node growth rp base ∧
  ∀ out, eval.context.intern_sizes rp = ok out →
    UnitReady host m live word entry buffers out ra (base ++ sizeStorage growth node word rp ra)

theorem checked_prepare {buffers : SearchBuffers} {d : PlanData} {P : Program} {A : Annotations}
    (physical : CountingHost host m live word entry)
    (storage : PrepareReady host m live prior d.program d.annotations P word entry node growth buffers)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (accepted : Accepted P A) :
    let full := prior ++ roomEvents d.program d.annotations word entry
    let indexed := full ++ lookupStorage d.program d.annotations P word entry buffers false
    WithLayout indexed (sizeStorage growth node word d.program d.annotations) m live (indexed ++ (sizeStorage growth node word d.program d.annotations ++ postUnits d.program d.annotations word entry buffers))
      (eval.context.Prepared.new d.program d.annotations)
      (eval.context.Prepared.try_new host d.program d.annotations state) := by
  obtain ⟨⟨out,next⟩,call,decision⟩ := spec_imp_exists
    (try_room_spec physical here passed rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp)
  dsimp only
  unfold eval.context.Prepared.try_new
  simp only [call,bind_ok,uncurry]
  rcases decision with ⟨room,alive,fits,_,lookup⟩ | ⟨refusal,bytes,failure⟩
  · dsimp only at room alive
    unfold eval.context.Prepared.new
    cases out with
    | Err s =>
      change plan.room.room d.program d.annotations = ok (.Err s) at room
      simp [lookupStorage,sizeStorage,postUnits,room,show okOpt (ok (core.result.Result.Err s :
        core.result.Result Unit eval.storage.Stop)) = some (.Err s) from rfl,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl fun r hr => ⟨next,.inl ⟨by rw [← ok_injective hr],alive,fits⟩⟩
    | Ok idx =>
      change plan.room.room d.program d.annotations = ok (.Ok ()) at room
      simp only [room,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨_,⟨rootStart,rootSlots,rootTable⟩,_⟩ := lookup idx rfl
      obtain ⟨len,start,members,countDecl,_,⟨after,status⟩,buildIndex,sized,_⟩ :=
        declaration_storage physical alive fits rep.1 (inputs_of_room rep hp ha room).2.2.2.2.1
      have lookupHistory : lookupStorage d.program d.annotations P word entry buffers false =
          indexEvents P.memberCount word.val entry.val := by
        unfold lookupStorage
        rw [room]
        exact List.append_nil _
      rw [lookupHistory]
      rcases status with ⟨madeIndex,aliveIndex,passIndex⟩ | ⟨refused,bytes,failed⟩
      · simp only [eval.context.try_declarations,countDecl,madeIndex,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,buildIndex]
        by_cases existsResult : ∃ v, eval.context.Prepared.make d.program d.annotations = ok v
        · obtain ⟨v,made⟩ := existsResult
          have direct := made
          unfold eval.context.Prepared.make at direct
          obtain ⟨rp,intern,finish⟩ := (bind_eq_ok ..).mp direct
          have units : postUnits d.program d.annotations word entry buffers = unitStorage rp d.annotations word entry buffers := by
            unfold postUnits
            rw [room,intern]
            rfl
          rw [units,← List.append_assoc]
          obtain ⟨defs,afterSizes,lenBound,s,⟨success,alive',passed'⟩ | ⟨reason,partialP,stop,fail⟩⟩ :=
            checked_sizes storage.1 aliveIndex passIndex room intern
          · obtain ⟨t,tables,eq⟩ := (bind_eq_ok ..).mp finish
            have countAfter : eval.context.declaration_count rp = ok len := by
              unfold eval.context.declaration_count eval.context.declaration_count_loop
              simp only [eval.context.declaration_count_loop.body,defs]
              exact countDecl
            have membersAfter : eval.context.index_declarations rp start = ok members := by
              unfold eval.context.index_declarations eval.context.index_declarations_loop0
              simp only [eval.context.index_declarations_loop0.body,defs]
              exact buildIndex
            simp only [eval.context.counted_tables,countAfter,sized,membersAfter,rootSlots,rootTable,
              bind_ok] at tables
            obtain ⟨prog,below⟩ := afterSizes P rep.1 rep.2.1
            obtain ⟨ready,extent⟩ := Encode.discoveryReady_of prog below accepted.hshaped
              (fits_of_checked_room rep hp ha room)
            obtain ⟨_,endState,status⟩ := checked_units physical (storage.2 rp intern) ready extent alive' passed'
              (unit_room rep.1 room defs lenBound) tables
            rcases status with ⟨built,liveEnd,passedEnd⟩ | ⟨refusal,bytes,failed⟩
            · refine .inl fun r hr => ⟨endState,.inl ⟨?_,liveEnd,passedEnd⟩⟩
              rw [made,bind_ok] at hr
              simp [success,uncurry,built,← ok_injective hr,← ok_injective eq]
            · refine .inl fun _ _ => ⟨endState,.inr ⟨?_,bytes,failed⟩⟩
              simp [success,uncurry,refusal,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
          · simp only [stop,uncurry,bind_ok]
            cases reason with
            | Index => exact fail.elim
            | Layout =>
              obtain ⟨bytes,denied⟩ := fail
              exact .inr ⟨s,bytes,by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],passIndex,denied,failure_append denied _⟩
            | Refused =>
              obtain ⟨bytes,denied⟩ := fail
              exact .inl fun _ _ => ⟨s,.inr ⟨by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from],bytes,failure_append denied _⟩⟩
        · refine .inl fun r hr => ?_
          obtain ⟨v,hv,_⟩ := (bind_eq_ok ..).mp hr
          exact (existsResult ⟨v,hv⟩).elim
      · refine .inl fun _ _ => ⟨after,.inr ⟨?_,bytes,failure_append failed _⟩⟩
        simp [eval.context.try_declarations,countDecl,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · dsimp only at refusal
    subst out
    refine .inl fun _ _ => ⟨next,.inr ⟨?_,bytes,failure_append (failure_append failure _) _⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

private theorem with_diagnostics {ordinary : Result Admission} {checked : Result (Admission × M)}
    {base tail : List Event}
    (proof : ∀ r, ordinary = ok r → ∃ next,
      (checked = ok (r,next) ∧ live next (base ++ tail) ∧ Passed m (base ++ tail)) ∨
      (checked = ok (.Err .Refused,next) ∧ ∃ bytes, ResourceFailureAt m (base ++ tail) (.refused bytes)) ∨
      (checked = ok (.Err .Layout,next) ∧ Passed m base ∧
        ∃ bytes, ResourceFailureAt m (base ++ tail) (.layout bytes))) :
    WithLayout base tail m live (base ++ tail) ordinary checked := by
  apply or_iff_not_imp_right.mpr
  intro no r call
  obtain ⟨next,success | refusal | ⟨stop,pass,bytes,failed⟩⟩ := proof r call
  · exact ⟨next,.inl success⟩
  · exact ⟨next,.inr refusal⟩
  · exact absurd ⟨next,bytes,stop,pass,failed,failed⟩ no

theorem checked_calls {d : PlanData} {P : Program} {A : Annotations}
    (physical : PlannerHost host m live word entry header root stride app spot)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A) :
    let full := prior ++ roomEvents d.program d.annotations word entry
    (∀ g, WalkReady host m live prior d.program d.annotations P A word entry root stride g →
      ∀ buffers : DiagnosticBuffers,
      let base := full ++ reportStorage d.program d.annotations P A word entry header root stride app spot g
      let ordinary := plan.plan d.program d.annotations
      let w := diagnosticWriter host m live base word buffers P A
      let tail := w.diagnosticStorage d.program d.annotations (diagnosticOutput ordinary)
      w.Observed d.program d.annotations (diagnosticOutput ordinary) →
      WithLayout base tail m live (base ++ tail) ordinary
        (plan.try_plan host d.program d.annotations state)) ∧
    ∀ (buffers : SearchBuffers), ListReady host m live prior d.program d.annotations P word entry buffers →
      Accepted P A → Preserves m live (full ++ lookupStorage d.program d.annotations P word entry buffers true)
      (plan.input_lists.missing_list_fallback d.program d.annotations)
      (plan.input_lists.try_missing_list_fallback host d.program d.annotations state) := by
  obtain ⟨⟨out,next⟩,call,decision⟩ := spec_imp_exists
    (try_room_spec physical.counting here passed rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp)
  dsimp only
  unfold plan.try_plan plan.input_lists.try_missing_list_fallback
  simp only [call,bind_ok,uncurry]
  rcases decision with ⟨room,alive,fits,_,lookup⟩ | ⟨refusal,failure⟩
  · dsimp only at room alive
    unfold plan.plan plan.input_lists.missing_list_fallback
    cases out with
    | Err s =>
      change plan.room.room d.program d.annotations = ok (.Err s) at room
      simp [lookupStorage,reportStorage,room,show okOpt (ok (core.result.Result.Err s : core.result.Result Unit eval.storage.Stop)) = some (.Err s) from rfl,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨fun _ _ buffers _ => .inl ?_,fun _ _ _ => ?_⟩
      · intro r hr
        rw [Writer.storage_stop _ _ _ room,List.append_nil]
        exact ⟨next,.inl ⟨by rw [← ok_injective hr],alive,fits⟩⟩
      · intro r hr
        exact ⟨next,.inl ⟨by rw [← ok_injective hr],alive,fits⟩⟩
    | Ok idx =>
      obtain ⟨left,⟨rootStart,rootSlots,rootTable⟩,b,built,right⟩ := lookup idx rfl
      change plan.room.room d.program d.annotations = ok (.Ok ()) at room
      simp only [room,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine ⟨?_,?_⟩
      · intro g readyWalk buffers observed
        apply with_diagnostics
        intro r hr
        rw [hr] at observed ⊢
        have layout := directory_layout rep.1 (inputs_of_room rep hp ha room).2.2.2.2.1 walkStride_size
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
          refine ⟨after,.inr (.inl ⟨?_,d.program.definitions.val.length * walkStride.val,?_⟩)⟩
          case refine_2 =>
            apply failure_append
            simpa [List.append_assoc] using fail
              (g.definitions A root.val stride.val word.val entry.val 0 P.definitions ++ applicationEvents P A app.val ++
      (factEvents P A header.val word.val ++ sealEvents P A header.val word.val) ++
        (spotEvents P spot.val ++ indexEvents P.memberCount word.val entry.val))
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok value =>
          obtain ⟨v,hv,eq⟩ := (bind_eq_ok ..).mp hr
          unfold plan.verdict at hv
          obtain ⟨reports,reportsRun,finish⟩ := (bind_eq_ok ..).mp hv
          have directReportsRun := reportsRun
          unfold plan.reports at reportsRun
          obtain ⟨shared,newRun,into⟩ := (bind_eq_ok ..).mp reportsRun
          have created := newRun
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
            obtain ⟨last,decision⟩ := collect_checked (g := g) A physical (inputs_of_room rep hp ha room)
              left right result.1 result.2.1 0#usize (alloc.vec.Vec.new _) table (readyWalk room) direct
            simp only [← List.append_assoc,alloc.vec.Vec.len_val] at decision ⊢
            rw [List.append_assoc _ (factEvents ..) (sealEvents ..),List.append_assoc _ (_ ++ sealEvents ..) (spotEvents ..),
              List.append_assoc _ ((_ ++ sealEvents ..) ++ spotEvents ..) (indexEvents ..)]
            rcases decision with ⟨run,alive',fits'⟩ | ⟨run,bytes,denied⟩
            · have measured := inputs_of_room rep hp ha room
              have inputs : PlanInputs d.program d.annotations P A :=
                ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,measured.2.2.2.2.1,
                  measured.2.2.2.2.2.2.2,measured.2.2.2.2.2.2.1⟩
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
                refine ⟨next,.inr (.inl ⟨?_,n.val * app.val,failure_append (fail _) _⟩)⟩
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
              | Ok u =>
                obtain ⟨len0,count0,fromTable⟩ := (bind_eq_ok ..).mp fromTable
                obtain ⟨start0,sized0,fromTable⟩ := (bind_eq_ok ..).mp fromTable
                obtain ⟨decls0,declared0,fromTable⟩ := (bind_eq_ok ..).mp fromTable
                simp only [rootSlots,rootTable,plan.Shared.from_occurrences,write,bind_ok] at fromTable
                obtain ⟨facts,builtFacts,equal⟩ := (bind_eq_ok ..).mp fromTable
                simp only [ok.injEq] at equal
                subst shared
                obtain ⟨lastState,verdict⟩ := checked_facts physical.tables physical.counting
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
                    obtain ⟨len,start,members,countDecl,_,onIndex,buildIndex,sized,ht,_⟩ :=
                      declaration_storage physical.counting status.1 status.2.1 inputs.1 inputs.2.2.2.2.1
                    obtain ⟨u,indexStatus⟩ := onIndex
                    rcases indexStatus with ⟨made,liveEnd,passedEnd⟩ | ⟨refused,bytes,failed⟩
                    · have sameCount := ok_injective (count0.symm.trans countDecl)
                      subst len0
                      have sameStart := ok_injective (sized0.symm.trans sized)
                      subst start0
                      have sameMembers := ok_injective (declared0.symm.trans buildIndex)
                      subst decls0
                      obtain ⟨spots,atSpots,reported⟩ := (bind_eq_ok ..).mp into
                      dsimp only at atSpots
                      have code := ok_injective eq
                      subst r
                      have same := diagnostic_finish finish
                      rw [same] at observed ⊢
                      let w := diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
                        reportStorage d.program d.annotations P A word entry header root stride app spot g)
                        word buffers P A
                      have atEnd : w.Observed d.program d.annotations reports := observed
                      have trace := diagnostic_delivery w.prior buffers physical.counting.words
                        physical.counting.width rep inputs room directReportsRun
                      have baseEq : w.prior = prior ++ roomEvents d.program d.annotations word entry ++
                          freshEvents d.program.definitions.val.length walkStride.val ++
                          g.definitions A root.val stride.val word.val entry.val 0 P.definitions ++ freshEvents n.val app.val ++
                          (factEvents P A header.val word.val ++ sealEvents P A header.val word.val) ++
                          freshEvents k.val spot.val ++ indexEvents P.memberCount word.val entry.val := by
                        simp [w,diagnosticWriter,reportStorage,okOpt,room,applicationEvents,spotEvents,exactCount,hk]
                      rw [← baseEq]
                      have ready : live u w.prior := by rw [baseEq]; exact liveEnd
                      have pass : Passed m w.prior := by rw [baseEq]; exact passedEnd
                      obtain ⟨last,done | ⟨why,stop,bytes,failed⟩⟩ :=
                        trace.2.2.2 _ spots created atSpots u atEnd ready pass
                      · obtain ⟨written,after,success⟩ := done
                        dsimp only [w,diagnosticWriter] at written
                        refine ⟨last,.inl ⟨?_,after,success⟩⟩
                        simp only [eval.context.try_declarations,countDecl,made,uncurry,bind_ok,buildIndex,
                          atSpots,written,finish,core.result.Result.Insts.CoreOpsTry.branch]
                      · dsimp only [w,diagnosticWriter] at stop
                        rcases failed with ⟨rfl,deny⟩ | ⟨rfl,layout⟩
                        · refine ⟨last,.inr (.inl ⟨?_,bytes,deny⟩)⟩
                          simp [eval.context.try_declarations,countDecl,made,uncurry,bind_ok,buildIndex,
                            atSpots,stop,core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame.from]
                        · refine ⟨last,.inr (.inr ⟨?_,by rw [baseEq]; exact passedEnd,bytes,layout⟩)⟩
                          simp [eval.context.try_declarations,countDecl,made,uncurry,bind_ok,buildIndex,
                            atSpots,stop,core.result.Result.Insts.CoreOpsTry.branch,
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame.from]
                    · refine ⟨u,.inr (.inl ⟨?_,bytes,failure_append failed _⟩)⟩
                      simp [eval.context.try_declarations,countDecl,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from]
                  | Err reason =>
                    obtain ⟨rfl,fail⟩ := status
                    refine ⟨finalState,.inr (.inl ⟨?_,k.val * spot.val,?_⟩)⟩
                    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from]
                    · exact failure_append (fail _) _
                · refine ⟨lastState,.inr (.inl ⟨?_,bytes,failure_append (failure_append (failure_append denied _) _) _⟩)⟩
                  simp [write,stop,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from]
            · refine ⟨last,.inr (.inl ⟨?_,bytes,failure_append (failure_append (failure_append denied _) _) _⟩)⟩
              simp [plan.occurrences.collect,run,bind_ok,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
      · intro buffers search accepted r hr
        obtain ⟨v,hv,eq⟩ := (bind_eq_ok ..).mp hr
        unfold plan.input_lists.find_missing at hv
        obtain ⟨flag,scan,rest⟩ := (bind_eq_ok ..).mp hv
        cases flag with
        | false =>
          have noIndex : lookupStorage d.program d.annotations P word entry buffers true = [] := by
            unfold lookupStorage
            rw [room,scan]
            rfl
          rw [noIndex,List.append_nil,scan,bind_ok]
          exact ⟨next,.inl ⟨by simp [← ok_injective eq,← ok_injective rest],alive,fits⟩⟩
        | true =>
          obtain ⟨len,start,members,countDecl,_,⟨after,status⟩,buildIndex,sized,_⟩ :=
            declaration_storage physical.counting alive fits rep.1 (inputs_of_room rep hp ha room).2.2.2.2.1
          have index : lookupStorage d.program d.annotations P word entry buffers true =
              indexEvents P.memberCount word.val entry.val ++ (unitStorage d.program d.annotations word entry buffers ++
                siteStorage d.program d.annotations word) := by
            unfold lookupStorage
            rw [room,scan]
            rfl
          rw [index,← List.append_assoc,scan,bind_ok]
          rcases status with ⟨madeIndex,aliveIndex,passIndex⟩ | ⟨refused,bytes,failed⟩
          · simp only [↓reduceIte,eval.context.counted_tables,countDecl,sized,buildIndex,rootSlots,
              rootTable,bind_ok] at rest
            obtain ⟨tables,builtTables,check⟩ := (bind_eq_ok ..).mp rest
            obtain ⟨ready,extent⟩ := Encode.discoveryReady_of rep.1
              (Encode.partsBelow_of_wf rep.2.1.1) accepted.hshaped (fits_of_checked_room rep hp ha room)
            obtain ⟨_,endState,status⟩ := checked_units physical.counting (search room scan) ready extent aliveIndex passIndex
              (unit_room rep.1 room rfl (by omega)) builtTables
            rw [← List.append_assoc]
            rcases status with ⟨built,liveEnd,passedEnd⟩ | ⟨refusal,bytes,failed⟩
            · have walk := inputs_of_room rep hp ha room
              have input : PlanInputs d.program d.annotations P A :=
                ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,walk.2.2.2.2.1,
                  walk.2.2.2.2.2.2.2,walk.2.2.2.2.2.2.1⟩
              obtain ⟨t,ct,tablesRep,_⟩ := RoomUnit.counted_tables_plan input accepted.hshaped
              have same : eval.context.counted_tables d.program d.annotations = ok tables := by
                simp only [eval.context.counted_tables,countDecl,sized,buildIndex,rootSlots,
                  rootTable,bind_ok,builtTables]
              have equal := ok_injective (ct.symm.trans same)
              subst t
              unfold plan.input_lists.check_tables at check
              obtain ⟨request,newReq,run⟩ := (bind_eq_ok ..).mp check
              let ctx : eval.context.Ctx := ⟨d.program,d.annotations,tables,request⟩
              change plan.input_lists.check_sites ctx = ok v at run
              unfold plan.input_lists.check_sites at run
              obtain ⟨label,rootCheck,rest⟩ := (bind_eq_ok ..).mp run
              rw [siteStorage,okOpt_eq_some.mpr same,okOpt_eq_some.mpr newReq]
              simp only [eval.context.try_declarations,countDecl,madeIndex,uncurry,buildIndex,
                core.result.Result.Insts.CoreOpsTry.branch,built,← ok_injective eq,bind_ok,newReq,
                ↓reduceIte,← show ctx = ⟨d.program,d.annotations,tables,request⟩ from rfl]
              change plan.input_lists.unbound_list ctx d.program.root none = ok label at rootCheck
              simp only [rootCheck,bind_ok,show okOpt (ok label) = some label from rfl]
              cases label with
              | some l =>
                exact ⟨endState,.inl ⟨by simp [← ok_injective rest,ctx],by simpa using liveEnd,by simpa using passedEnd⟩⟩
              | none =>
                obtain ⟨edges,graph,tail⟩ := (bind_eq_ok ..).mp rest
                obtain ⟨sites,marks,parents⟩ := (bind_eq_ok ..).mp tail
                obtain ⟨final,decision⟩ := checked_sites (ctx := ctx) physical.counting
                  physical.siteHeaders physical.siteEdges physical.tables.flags siteStride_size.1
                  siteStride_size.2 liveEnd passedEnd input accepted.hshaped tablesRep graph marks
                simp only [okOpt_eq_some.mpr graph]
                refine ⟨final,?_⟩
                rcases decision with ⟨done,aliveFinal,passedFinal⟩ | ⟨stop,denied⟩
                · exact .inl ⟨by simp [done,parents],aliveFinal,passedFinal⟩
                · refine .inr ⟨?_,denied⟩
                  simp [stop,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from]
            · refine ⟨endState,.inr ⟨?_,bytes,failure_append failed _⟩⟩
              simp [eval.context.try_declarations,countDecl,madeIndex,uncurry,buildIndex,
                core.result.Result.Insts.CoreOpsTry.branch,refusal,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
          · refine ⟨after,.inr ⟨?_,bytes,failure_append failed _⟩⟩
            simp [eval.context.try_declarations,countDecl,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
  · dsimp only at refusal
    subst out
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_ok]
    refine ⟨?_,fun _ _ _ _ _ => ⟨next,.inr ⟨rfl,failure.choose,by rw [← List.append_assoc]; exact failure_append failure.choose_spec _⟩⟩⟩
    intro g _ buffers obs
    left
    intro r hr
    obtain ⟨bytes,denied⟩ := failure
    exact ⟨next,.inr ⟨rfl,bytes,by
      rw [← List.append_assoc]
      exact failure_append denied _⟩⟩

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

variable {prefixEvents sizeEvents : List Event}

theorem WithLayout.meets {work : Nat} {law : α → Prop}
    (same : WithLayout prefixEvents sizeEvents m live history ordinary checked)
    (width : m.bits = Usize.numBits) (call : ordinary = ok r)
    (post : match r with
      | .Ok a => law a
      | .Err s => StopFor work s) :
    (runChecked m history work checked).Meets m (history ++ demand work) law := by
  rcases same with same | ⟨next,bytes,actual,_,_,failed⟩
  · exact same.meets width call post
  unfold runChecked
  rw [actual,show okOpt (ok (core.result.Result.Err eval.storage.Stop.Layout,next) :
    Result (core.result.Result α eval.storage.Stop × M)) = some (.Err .Layout,next) from rfl]
  simp only [stopped_iff.mpr failed]
  exact failure_meets (failure_append failed _)

theorem WithLayout.success {x : α} {next : M}
    (same : WithLayout prefixEvents sizeEvents m live history ordinary checked) (call : ordinary = ok r)
    (actual : checked = ok (.Ok x,next)) :
    ordinary = ok (.Ok x) ∧ live next history ∧ Passed m history := by
  rcases same with same | ⟨s,bytes,denied,_⟩
  · exact same.success call actual
  simp [actual,ok.injEq] at denied

theorem WithLayout.granted (same : WithLayout prefixEvents sizeEvents m live history ordinary checked)
    (call : ordinary = ok r) (passed : Passed m history) :
    ∃ next, checked = ok (r,next) ∧ live next history := by
  rcases same with same | ⟨s,bytes,_,_,_,denied⟩
  · exact same.granted call passed
  obtain ⟨input,enough⟩ := passed_iff.mp passed
  exact absurd denied (no_failure input enough _)

private theorem prefix_passed {tail : List Event} (hp : Passed m (history ++ tail)) :
    Passed m history := by
  intro before a after eq
  apply hp before a (after ++ tail)
  simp [eq]

variable {N : Type} {prepare : eval.storage.Storage N} {readyAt : N → List Event → Prop}
  {transfer : M → N}

/-- The runtime can switch allocator policy when it consumes an admitted program.
The new host state inherits the complete sequence of grant decisions. -/
def Transfers (live : M → List Event → Prop) (readyAt : N → List Event → Prop)
    (transfer : M → N) : Prop :=
  ∀ {s events}, live s events → readyAt (transfer s) events

theorem Transfers.identity : Transfers live live id := fun h => h

def PreparedCalls (host : eval.storage.Storage M) (prepare : eval.storage.Storage N)
    (transfer : M → N) (state : M) (d : PlanData) (p : eval.context.Prepared) : Prop :=
  ∃ planned listed ready,
      plan.try_plan host d.program d.annotations state = ok (.Ok (.Ok ()),planned) ∧
      plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
        ok (.Ok none,listed) ∧
      eval.context.Prepared.try_new prepare d.program d.annotations (transfer listed) = ok (.Ok p,ready)

private theorem accepted_of_verdict {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ()))) : Accepted P A := by
  obtain ⟨r,run,result⟩ := planRefines_of roomRefines d P A rep hp ha
  rw [verdict,ok.injEq] at run
  subst r
  exact result.1

/-- The history after the last member check includes the type inference
buffers even when there are no reports to emit. -/
theorem checked_accepted {d : PlanData} {P : Program} {A : Annotations}
    (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {policy : DiagnosticBuffers}
    (writes : (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).Observed d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report))
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ()))) :
    let base := prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g
    let tail := (diagnosticWriter host m live base word policy P A).diagnosticStorage
      d.program d.annotations (alloc.vec.Vec.new plan.reports.Report)
    WithLayout base tail m live (base ++ tail)
      (plan.plan d.program d.annotations) (plan.try_plan host d.program d.annotations state) := by
  have check := (checked_calls physical here passed rep hp ha).1 g observations policy
  rw [verdict] at check ⊢
  exact check writes

/-- Both invocations of discovery inherit their own grant prefix. Admission
finishes inference first, including its writes even when there are no reports. -/
def LoadReady (host : eval.storage.Storage M) (prepare : eval.storage.Storage N)
    (m : Machine) (live : M → List Event → Prop) (readyAt : N → List Event → Prop)
    (prior : List Event) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (word entry header root stride app spot node : Usize)
    (g : CollectionGrowth) (policy : DiagnosticBuffers) (growth : Growth)
    (buffers preparedBuffers : SearchBuffers) : Prop :=
  let base := prior ++ roomEvents rp ra word entry ++ reportStorage rp ra P A word entry header root stride app spot g
  let planned := base ++ (diagnosticWriter host m live base word policy P A).diagnosticStorage
    rp ra (alloc.vec.Vec.new plan.reports.Report)
  let listed := planned ++ roomEvents rp ra word entry ++ lookupStorage rp ra P word entry buffers true
  ListReady host m live planned rp ra P word entry buffers ∧
  PrepareReady prepare m readyAt listed rp ra P word entry node growth preparedBuffers

/-- Admission and preparation share a history even with distinct allocation policies.
The three successful ordinary calls return exactly their results if and only
if the full sequence of required allocations fits and is granted. -/
theorem preparation_iff {buffers preparedBuffers : SearchBuffers} {d : PlanData} {P : Program} {A : Annotations}
    {p : eval.context.Prepared} (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {policy : DiagnosticBuffers}
    (writes : (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).Observed d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report))
    (handover : Transfers live readyAt transfer)
    (counting : CountingHost prepare m readyAt word entry)
    (capacity : LoadReady host prepare m live readyAt prior d.program d.annotations
      P A word entry header root stride app spot node g policy growth buffers preparedBuffers)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    let checks := (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).diagnosticStorage d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report)
    PreparedCalls host prepare transfer state d p ↔
    Passed m (prior ++ events ++ reportStorage d.program d.annotations P A word entry header root stride app spot g ++
      checks ++ events ++
      lookupStorage d.program d.annotations P word entry buffers true ++ events ++
      lookupStorage d.program d.annotations P word entry preparedBuffers false ++
      (sizeStorage growth node word d.program d.annotations ++ postUnits d.program d.annotations word entry preparedBuffers)) := by
  have accepted := accepted_of_verdict rep hp ha verdict
  have one := checked_accepted physical observations writes here passed rep hp ha verdict
  constructor
  · rintro ⟨s,t,u,first,second,third⟩
    obtain ⟨_,hs,ps⟩ := one.success verdict first
    obtain ⟨_,ht,pt⟩ := ((checked_calls physical hs ps rep hp ha).2 buffers capacity.1 accepted).success lists second
    exact ((checked_prepare counting capacity.2 (handover ht) pt rep hp ha accepted).success prepared third).2.2
  · intro full
    have pt := prefix_passed (prefix_passed (prefix_passed full))
    have ps := prefix_passed (prefix_passed pt)
    obtain ⟨s,first,hs⟩ := one.granted verdict ps
    obtain ⟨t,second,ht⟩ := ((checked_calls physical hs ps rep hp ha).2 buffers capacity.1 accepted).granted lists pt
    obtain ⟨u,third,_⟩ := (checked_prepare counting capacity.2 (handover ht) pt rep hp ha accepted).granted prepared full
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

theorem WithLayout.of_grants (same : WithLayout prefixEvents sizeEvents m live history ordinary checked)
    (call : ordinary = ok r) (g : Granted m history)
    (layouts : ∀ n, Event.allocate n ∈ sizeEvents → n < 2 ^ (m.bits - 1)) :
    ∃ next, checked = ok (r,next) ∧ live next history ∧ Passed m history := by
  rcases same with same | ⟨_,_,_,prefixOk,failure,_⟩
  · exact same.of_grants call g
  obtain ⟨before,e,after,eq,stop,pass⟩ := failure
  cases e with
  | allocate bytes =>
    have mem : Event.allocate bytes ∈ _ := List.mem_append_right before (List.mem_cons_self (a := Event.allocate bytes) (l := after))
    rw [← eq,List.mem_append] at mem
    rcases mem with fromRoom | fromSizes
    · simp [Event.check,(passed_iff.mp prefixOk).2.1.2 bytes fromRoom] at stop
    · simp [Event.check,layouts bytes fromSizes] at stop
  | _ => simp [Event.check] at stop

theorem preparation_grants {buffers preparedBuffers : SearchBuffers} {d : PlanData} {P : Program} {A : Annotations}
    {p : eval.context.Prepared} (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {policy : DiagnosticBuffers}
    (writes : (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).Observed d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report))
    (handover : Transfers live readyAt transfer)
    (counting : CountingHost prepare m readyAt word entry)
    (capacity : LoadReady host prepare m live readyAt prior d.program d.annotations
      P A word entry header root stride app spot node g policy growth buffers preparedBuffers)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    let checks := (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).diagnosticStorage d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report)
    PreparedCalls host prepare transfer state d p ↔
    (Granted m (prior ++ events ++ reportStorage d.program d.annotations P A word entry header root stride app spot g ++
      checks ++ events ++
      lookupStorage d.program d.annotations P word entry buffers true ++ events ++
      lookupStorage d.program d.annotations P word entry preparedBuffers false ++
      (sizeStorage growth node word d.program d.annotations ++ postUnits d.program d.annotations word entry preparedBuffers)) ∧
      (∀ n, Event.allocate n ∈ checks → n < 2 ^ (m.bits - 1)) ∧
      ∀ n, Event.allocate n ∈ sizeStorage growth node word d.program d.annotations →
        n < 2 ^ (m.bits - 1)) := by
  have accepted := accepted_of_verdict rep hp ha verdict
  have full := preparation_iff physical observations writes handover counting capacity here passed rep hp ha verdict lists prepared
  constructor
  · intro returns
    have sufficient := (passed_iff.mp (full.mp returns)).2
    refine ⟨sufficient.2,?_,fun n h => sufficient.1.2 n (List.mem_append_right _ (List.mem_append_left _ h))⟩
    intro n h
    apply sufficient.1.2 n
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
  · rintro ⟨grants,inference,layouts⟩
    obtain ⟨s,first,hs,ps⟩ := (checked_accepted physical observations writes here passed rep hp ha verdict).of_grants
      verdict (grant_prefix (grant_prefix (grant_prefix (grant_prefix (grant_prefix grants))))) inference
    obtain ⟨t,second,ht,pt⟩ := ((checked_calls physical hs ps rep hp ha).2 buffers capacity.1 accepted).of_grants
      lists (grant_prefix (grant_prefix (grant_prefix grants)))
    obtain ⟨u,third,_,_⟩ := (checked_prepare counting capacity.2 (handover ht) pt rep hp ha accepted).of_grants
      prepared grants layouts
    exact ⟨s,t,u,first,second,third⟩

/-- For a runtime program on a 64-bit target the expression allocations
always fit the layout. Only actual grant decisions remain. -/
theorem preparation_grants64 {buffers preparedBuffers : SearchBuffers} {d : CtxData} {c : Ctx} {p : eval.context.Prepared}
    (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations c.prog c.ann word entry root stride g)
    {policy : DiagnosticBuffers}
    (writes : (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g)
      word policy c.prog c.ann).Observed d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report))
    (handover : Transfers live readyAt transfer)
    (counting : CountingHost prepare m readyAt word entry)
    (capacity : LoadReady host prepare m live readyAt prior d.program d.annotations
      c.prog c.ann word entry header root stride app spot node g policy growth buffers preparedBuffers)
    (here : live state prior) (passed : Passed m prior)
    (rep : CtxDataRep d c) (hc : c.Representable)
    (wide : Usize.numBits = 64) (size : node.val ≤ 96)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    let checks := (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g)
      word policy c.prog c.ann).diagnosticStorage d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report)
    PreparedCalls host prepare transfer state ⟨d.program,d.annotations⟩ p ↔
      Granted m (prior ++ events ++
        reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g ++
        checks ++ events ++ lookupStorage d.program d.annotations c.prog word entry buffers true ++ events ++
        lookupStorage d.program d.annotations c.prog word entry preparedBuffers false ++ (sizeStorage growth node word d.program d.annotations ++ postUnits d.program d.annotations word entry preparedBuffers)) := by
  have input : PlanRep ⟨d.program,d.annotations⟩ c.prog c.ann :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,rep.2.2.2.2.1⟩
  have fit := size_layout64 (g := growth) rep hc.1 wide size counting.small
  have equivalence := preparation_grants (d := ⟨d.program,d.annotations⟩) physical observations writes handover counting capacity here passed input hc.1 hc.2.1
    verdict lists prepared
  have accepted := accepted_of_verdict input hc.1 hc.2.1 verdict
  apply equivalence.trans
  apply and_iff_left
  rw [counting.width,wide]
  refine ⟨?_,fit⟩
  exact (Writer.accepted_layout (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g)
      word policy c.prog c.ann) d.program d.annotations
    (fun rejected => rejected accepted) (fun _ allowed => allowed.1 accepted)).2

/-- The compiler's constant check uses the Core indexes of the original
program. No synthetic unit sizes or list-site graph are needed here. -/
def validationCalls (host : eval.storage.Storage M) (state : M) (d : PlanData) :
    Result (core.result.Result eval.context.Tables eval.storage.Stop × M) := do
  let first ← plan.room.try_index host d.program d.annotations state
  match first with
  | (.Err reason,t) => ok (.Err reason,t)
  | (.Ok roots,t) =>
    let second ← eval.context.try_declarations host d.program t
    match second with
    | (.Err reason,u) => ok (.Err reason,u)
    | (.Ok members,u) =>
      eval.context.try_indexed_tables host d.program d.annotations members roots u

/-- At the compiler's table-only call, a refusal in application discovery
includes the annotation, declaration and unit grants made earlier. -/
theorem checkedValidationTables {buffers : SearchBuffers} {d : PlanData} {P : Program} {A : Annotations}
    (physical : CountingHost host m live word entry)
    (search : UnitReady host m live word entry buffers d.program d.annotations
      (prior ++ roomEvents d.program d.annotations word entry ++ indexEvents P.memberCount word.val entry.val))
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ()))) :
    ∃ t, eval.context.counted_tables d.program d.annotations = ok t ∧
      TablesRep d.program d.annotations t ∧
      Supplied m live (prior ++ roomEvents d.program d.annotations word entry ++
        indexEvents P.memberCount word.val entry.val ++ unitStorage d.program d.annotations word entry buffers)
        (validationCalls host state d) t := by
  have accepted := accepted_of_verdict rep hp ha verdict
  have room : plan.room.room d.program d.annotations = ok (.Ok ()) := by
    unfold plan.plan at verdict
    obtain ⟨r,call,post⟩ := (bind_eq_ok ..).mp verdict
    cases r with
    | Ok => exact call
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at post
  have walk := inputs_of_room rep hp ha room
  have input : PlanInputs d.program d.annotations P A :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,walk.2.2.2.2.1,
      walk.2.2.2.2.2.2.2,walk.2.2.2.2.2.2.1⟩
  obtain ⟨t,tables,correct,_⟩ := RoomUnit.counted_tables_plan input accepted.hshaped
  refine ⟨t,tables,correct,?_⟩
  obtain ⟨⟨out,next⟩,call,decision⟩ := spec_imp_exists
    (try_room_spec physical here passed rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp)
  unfold validationCalls
  rw [call,bind_ok]
  rcases decision with ⟨result,alive,fits,_,lookup⟩ | ⟨refusal,bytes,failure⟩
  · dsimp only at result alive
    cases out with
    | Err => simp [room] at result
    | Ok idx =>
      obtain ⟨_,⟨_,rootSlots,rootTable⟩,_⟩ := lookup idx rfl
      obtain ⟨len,start,members,countDecl,_,⟨after,status⟩,buildIndex,sized,_⟩ :=
        declaration_storage physical alive fits rep.1 input.2.2.2.2.1
      simp only [eval.context.counted_tables,countDecl,sized,buildIndex,rootSlots,
        rootTable,bind_ok] at tables
      rcases status with ⟨madeIndex,aliveIndex,passIndex⟩ | ⟨refused,bytes,failed⟩
      · simp only [eval.context.try_declarations,countDecl,madeIndex,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,buildIndex]
        obtain ⟨ready,extent⟩ := Encode.discoveryReady_of rep.1
          (Encode.partsBelow_of_wf rep.2.1.1) accepted.hshaped input.2.2.2.2.2.1
        exact (checked_units physical search ready extent aliveIndex passIndex
          (unit_room rep.1 room rfl (by omega)) tables).2
      · refine ⟨after,.inr ⟨?_,bytes,failure_append failed _⟩⟩
        simp [eval.context.try_declarations,countDecl,refused,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  · dsimp only at refusal
    subst out
    exact ⟨next,.inr ⟨rfl,bytes,failure_append (failure_append failure _) _⟩⟩

end Lemma.Link.PlanRoom
