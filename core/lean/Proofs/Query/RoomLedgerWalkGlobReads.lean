module
public import Proofs.Query.GlobalAttempts
public import Proofs.Query.RustMustGetL

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **`World::global_reads_of` in the
ledger** (`global_reads_of_L`, the port of `globalReadsOfSpec_holds`), a step of the world of the
run (`MStepL`).

The walk (`global_walk_L`) keeps the ledger with the table grown within `G`; every edge it records
starts at the empty key or at a root of the table (`EdgeRoot`). A hit of the memo gives a `Globals`
the memo recorded; that its edges start at the empty key or at a root of the table is a clause of
every entry of the memo (`GlobalsMemo`), given at each write (`globalsMemo_write`) and kept as the
table grows (`globalsMemo_mono`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.RoomLedger Lemma.Ir.Room
  Lemma.Link.RoomCount Lemma.Link.QueryMust

/-! ## The step of the world of the run -/

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {wid : Bool} {G : List Key → Prop}

/-- **A step of the world in the ledger whose table grows** (the global walk, the write of the
memo): a step of the run, the runs and the ghost kept. -/
theorem mstepL_grow {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {T T' : List Key} {rs : Runs} {ob' : List SObj}
    {eg : Place → List Place}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T .physical)
    (hgh : GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False))
    (he : HeapExtends heap heap') (hw' : WfHeap nodes heap') (hcs' : CellsSmall heap')
    (hctx : W'.ctx = W.ctx) (hK : KeepsA W W') (hR : RecKeep W W') (hp : ps <+: ps')
    (hT : T <+: T') (hG : G T')
    (hl : WorldLedger nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB heap' W' w wid ps' T' rs ob' ps'.toFinset)
    (bound : ps'.length ≤ Pid Λ.P Λ.A Λ.N) :
    MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' .physical := by
  have hk : Keeps W W' := hK.1
  refine ⟨⟨he, hp, hT, keepsW_of_keeps hk, hR, ⟨hctx.trans hM.hctx,
    Lemma.Machine.requestRep_mono he hM.wf.2.1 hM.req hM.wfReq,
    Lemma.Machine.wfRequest_mono he hM.wfReq, hw', hcs', hl.rep, hG,
    idle_of_keeps hM.idle hk.2.2.1, by rw [hk.2.2.2]; exact hM.wanted⟩⟩,
    ⟨⟨rs, ob', eg, ⟨hl.rep,{hl.ledger with},?_,hl.fams⟩, ?_⟩,bound⟩, hM.ok⟩
  · intro i c decided diff
    obtain ⟨v,ks,p,sw,rep,slot,paid⟩ := hl.mat i c decided diff
    refine ⟨v,ks,p,sw,rep,slot,fun a exactRecord reach => ?_⟩
    obtain ⟨obj,images⟩ := paid a exactRecord reach
    exact ⟨obj,fun x mem => Λ.U.slotsMono T T' hT (images x mem)⟩
  exact ghost_keep hgh hM.rep hl.rep he hp hk.1 hk.2.2.1
    (askedKeep_sub hK.2 fun _ _ => trivial) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The world ledger of a world whose memo of the global reads is written. -/
theorem worldLedger_memo {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T base : List Key} {rs : Runs} {ob : List SObj}
    (hl : WorldLedger nodes Λ.P Λ.A Λ.N (Λ.U.current base) Λ.heapB heap W w wid ps T rs ob ps.toFinset)
    {kt : eval.table.KeyTable} {v : alloc.vec.Vec eval.query.world.Globals}
    (hm : GlobalsMemo heap { W with globals := kt, global_sets := v } w ps T) :
    WorldLedger nodes Λ.P Λ.A Λ.N (Λ.U.current base) Λ.heapB heap { W with globals := kt, global_sets := v } w
      wid ps T rs ob ps.toFinset :=
  ⟨worldRep_memo hl.rep hm, ledger_world hl.ledger rfl rfl hl.ledger.places hl.ledger.psNodup,
    hl.mat, famInv_same hl.fams rfl rfl rfl⟩

/-! ## The start of the walk -/

/-- **The invariant of the walk in the ledger at its start** (`TourInvL` after no instance). -/
theorem tourInvL_start {d l} {w : World} {wid : Bool} {G : List Key → Prop} {P : Program}
    {A : Annotations} {N : Nat} {U : Univ} {heapB : eval.heap.Heap} {rs : Runs} {A' : Annotations}
    {Nr : Nat} {leads : List Bool} {units : List (Usize × Usize × Usize)}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {ob : List SObj} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob ps.toFinset)
    (hG : G T) {root : Usize} (hroot : InstanceRep nodes heap root.val (.mk w.ctx.prog.root [] []))
    {v : alloc.vec.Vec Usize} (hv : v.val = [root]) {kt kt1 : eval.table.KeyTable}
    (hkt : kt.entries.val = []) (hktw : WfKeyTable kt) {added : Bool}
    (hins : Inserted kt (root, 0#usize, 0#usize) 0#usize (added, kt1)) (hwf : WfKeyTable kt1)
    (is : eval.query.table.IdSet) :
    TourInvL d l nodes P A N U heapB w wid rs G A' Nr leads units W heap ps T
      { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
        steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
      { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } W heap ps T
      { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
        steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
      { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } 0 := by
  obtain ⟨hwi, hrf⟩ := walkInst_root w T
  refine ⟨Nat.zero_le _, ⟨heapExtends_refl _, hw, hcs, rfl, keepsF_refl W, .refl, List.prefix_refl _,
    List.prefix_refl _, (fun _ mem => .inl mem), hG, ob, h⟩, by rw [hv]; exact instIndex_root hkt hins hwf,
    ⟨hktw, by simp [hkt]⟩, List.prefix_refl _, List.prefix_refl _, rfl,
    fun e he => .inl he, fun i hi => ?_, fun i hi => ?_, fun j h1 h2 => by omega, by simp,
    by simp, [], rfl, by simp, fun j news h1 => by simp at h1, fun j mine news h1 h2 => by
      simp at h2⟩
  · rw [hv, List.mem_singleton] at hi
    subst hi
    exact ⟨_, hroot, hwi, hrf⟩
  · rw [hv, List.mem_singleton] at hi
    subst hi
    exact ⟨_, [], [], hroot, Or.inl ⟨rfl, fun n hn => no_root_nil hn⟩, List.nil_prefix, .nil⟩

/-! ## `World::global_reads_of` -/

/-- The allocated index comes from a traversal for this member's units. -/
def MemberWalkSlot (w : World) (d l : Nat) (T : List Key) (π : Place) : Prop :=
  ∃ units, units.map vals3 = (if NUGate w.ctx.prog w.ctx.ann d l then
    nameableUnits w.ctx.prog w.ctx.ann d l else []) ∧ GlobalSlot w units T π

/-- The actual suspended traversal and ensuing ensure that first grew the physical
table past this index. The before and after slot tables represent those same worlds. -/
def RetryAllocation (nodes : List ir.program.Node) (w : World) (d l : Nat)
    (t : List Key) (after : List Place) (i : Nat) (π : Place) : Prop :=
  ∃ (dd ll : Usize), ∃ W₀ heap₀ W₁ heap₁ W₂ heap₂ q id σ before wid,
    dd.val = d ∧ ll.val = l ∧
    eval.query.world.World.global_reads_of W₀ heap₀ dd ll = ok (.Err q,W₁,heap₁) ∧
    eval.query.world.World.ensure W₁ heap₁ q = ok (id,W₂,heap₂) ∧
    PlaceRep nodes heap₁ q σ ∧ GlobalWalkNeed w d l t σ ∧ Unfin W₁ before σ ∧
    WorldRep nodes heap₁ W₁ w wid before t ∧ WorldRep nodes heap₂ W₂ w wid after t ∧
    before.length ≤ i ∧ after[i]? = some π ∧ FixedTurnSlot w t i π

/-- This retry allocation remains visible under both later table prefixes. -/
def GlobalRetrySlot (nodes : List ir.program.Node) (w : World) (d l : Nat)
    (T : List Key) (out : List Place) (i : Nat) (π : Place) : Prop :=
  ∃ t after, t <+: T ∧ after <+: out ∧ RetryAllocation nodes w d l t after i π

theorem GlobalRetrySlot.extend {nodes w d l T T' ps out i π}
    (slot : GlobalRetrySlot nodes w d l T ps i π) (table : T <+: T') (places : ps <+: out) :
    GlobalRetrySlot nodes w d l T' out i π := by
  obtain ⟨t,after,roots,indices,allocation⟩ := slot
  exact ⟨t,after,roots.trans table,indices.trans places,allocation⟩

/-- The last invocation retains its input invariant and appends
only direct member operands. A memo hit has an empty appended suffix. -/
def AttemptSlots (prior : List Key → List Place → Prop) (w : World) (d l : Nat) (T : List Key) (out : List Place) : Prop :=
  ∃ before : List Place, before <+: out ∧ (∃ t, t <+: T ∧ prior t before) ∧
    ∀ (i : Nat) p, out[i]? = some p → before[i]? = some p ∨
      before.length ≤ i ∧ MemberWalkSlot w d l T p ∧ (GlobalDem w d l p ∨ GlobalRead w d l p)

/-- Resume an actual suspension. The walk supplies its physical return and the
unfinished index, including on an attempt that did not emit any globals. -/
def ResumeGlobal (prior : List Key → List Place → Prop) (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (Ask : List Key → Place → Prop) (d l : Nat) : Prop :=
  ∀ {V heap ps t q σ}, MWorldL nodes Λ ctx w wid G V heap ps t .physical →
    AttemptSlots prior w d l t ps → PlaceRep nodes heap q σ → GlobalWalkNeed w d l t σ →
    Unfin V ps σ → Ask t σ →
    eval.query.world.World.ensure V heap q ⦃ r => ∃ out final,
      EnsuredStepL nodes Λ ctx w wid G V heap ps t r.2.1 r.2.2 out final r.1 σ .physical ∧ Recorded V heap q r.1 r.2.1 r.2.2 ∧ prior final out ∧
      out[r.1.val]? = some σ ∧ r.2.1.finished.val[r.1.val]? = some true ⦄

/-- On either return every physical index is inherited or was allocated at a
canonical instance of this member's traversal. Success gives the compressed
reads and edges. Suspension identifies the unfinished operand and its caller. -/
def GReadsOfPostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (d l : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (r : core.result.Result eval.query.world.Globals eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ ps' T', MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' .physical ∧
    (∀ (i : Nat) π, ps'[i]? = some π → ps[i]? = some π ∨
      (ps.length ≤ i ∧ MemberWalkSlot w d l T' π ∧ (GlobalDem w d l π ∨ GlobalRead w d l π))) ∧
    (∀ g, r.1 = .Ok g → ∃ P Es, GlobalsRep r.2.2 g P Es ∧ EdgesWf w Es ∧ PlacesWf w ps' T' P Es ∧
      EdgesFirstMet w T' Es ∧ (∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps' P Es ρ) ∧
      (∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T') ∧ Es.Nodup ∧
      ∀ e ∈ Es, ∃ d' l', GlobalRootAt w d' l' T' (e.1 ++ e.2.1)) ∧
    (∀ q, r.1 = .Err q → ∃ σ, PlaceRep nodes r.2.2 q σ ∧ GlobalWalkNeed w d l T' σ ∧ Unfin r.2.1 ps' σ)

/-- **`World::global_reads_of` in the ledger** from a world of the run over the tables `G` (closed
under the roots the global reads meet). Premises: the planner facts of
`globalReadsOfSpec_holds` (`Representable`, `HnfRoom`), the root instance charged at the current table,
every canonical instance the walk may meet covered (`WalkGCover`, for the units of the member), and
the room of the walk (`Ins + Gst + 2 S + 4`). -/
theorem global_reads_of_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap)
    {r : Key → Option ReqVal} (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hrr : ReqRowsIn r L.rows)
    (hc : WCtx nodes ctx w) (hpr : WfProgram ctx.program) (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwann : WfAnnotations ctx.annotations) (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hGM : ∀ T', G T' → GoodMet w T') (hReach : wid = true → WorldCheck w A' (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann)
    (hroot : ∀ T, SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.obj ∨
      SObj.inst (.mk w.ctx.prog.root [] []) ∈ Λ.U.robj T)
    {d l : Usize} {Dd : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d.val]? = some Dd) (hm : Dd.member l.val = some m)
    (hGc : ∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R))
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hcov : ∀ units : List (Usize × Usize × Usize), units.map vals3 =
      (if NUGate w.ctx.prog w.ctx.ann d.val l.val then
        nameableUnits w.ctx.prog w.ctx.ann d.val l.val else []) →
      WalkGCover Λ.P Λ.A Λ.N Λ.U w d.val l.val G units ps)
    (hroomG : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S Λ.P Λ.A Λ.N + 4 ≤
      Usize.max)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T .physical) :
    eval.query.world.World.global_reads_of W heap d l ⦃
      fun r => AttemptRun (Ins w.ctx.prog A' L.rows) (Gst w.ctx.prog A' L.rows)
        (Pid Λ.P Λ.A Λ.N) W heap d l r ∧ GReadsOfPostL nodes Λ ctx w wid G d.val l.val W heap ps T r ⦄ := by
  have hctxW := hM.hctx
  subst hctxW
  subst hnodes
  have hh : WHeap W.ctx.program.exprs.nodes.val W.ctx heap w :=
    ⟨hann, hpr, hwann, hM.wfReq, rfl⟩
  obtain ⟨⟨rs, ob, eg, hl, hgh⟩,bound⟩ := hM.led
  have h := hM.rep
  have hw := hM.wf
  have hcs := hM.small
  have hG := hM.run
  have hreq := hM.req
  have hok := hM.ok
  have h64 := hok.h64
  have hf := hok.fits.current hok.bound T
  have hroom := hok.room
  have hn : WfExprs W.ctx.program.exprs.nodes.val := hh.wfExprs
  have hsh : Shaped w.ctx.prog w.ctx.ann := E.ann ▸ E.shaped
  have hsc : Scoped w.ctx.prog w.ctx.ann := E.ann ▸ E.scope
  have htyped : WellTyped w.ctx.prog w.ctx.ann := E.ann ▸ E.typed
  have hL := ledger_load_of_place_count hl.ledger hw (Dr := Λ.Dr) {hf.toStaticFits with} bound
  unfold wlR at hL
  unfold eval.query.world.World.global_reads_of
  obtain ⟨o, hO, ho⟩ := spec_imp_exists (get_spec W.globals (d, l, 0#usize) h.globals.1)
  rw [hO, bind_ok]
  cases o with
  | some k =>
    -- a hit of the memo
    have hk : keyGet W.globals d.val l.val 0 = some k.val := by simpa using ho.symm
    obtain ⟨-, G0, P, E0, h1, h2, h3, h5, h6, h7, h8, h9, h10, h4⟩ :=
      h.globals.2.2.2 d.val l.val 0 k.val hk
    dsimp only
    rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr h1, bind_ok]
    have hlP : P.length ≤ ps.length := length_le_of_rep h2.1 h3
    refine spec_bind (with_call (globals_copy_spec h2 (by omega))) ?_
    rintro g ⟨copyCall,hg⟩
    rw [spec_ok]
    refine ⟨.inl ⟨k,G0,g,hO,h1,⟨copyCall,P,E0,h2,hg⟩,rfl⟩,ps, T, MStepL.refl hM, (fun _ _ h => .inl h), fun g' hg' => ?_, fun e he => by simp at he⟩
    simp only [core.result.Result.Ok.injEq] at hg'
    subst hg'
    exact ⟨P, E0, hg, h5, h6, h7, h4, h8, h9, h10⟩
  | none =>
    have hmiss : keyGet W.globals d.val l.val 0 = none := by simpa using ho.symm
    dsimp only
    have V := vEnv_of_w hc hh hAR
    have hNE : W.ctx.tables.application_of.entries.val.length < 2 ^ 60 :=
      app_entries_lt_w hc hh hAR
    obtain ⟨units, hU1, hu⟩ := spec_imp_exists (nameable_units_spec V hH d l ⟨Dd, m, hD, hm⟩)
    rw [hU1, bind_ok]
    obtain ⟨edges, hE1, hel, hokE, hall, -, -⟩ := spec_imp_exists (site_edges_spec W.ctx
      w.ctx.prog w.ctx.ann V.tables V.prog V.app (by have := V.room; omega))
    rw [hE1, bind_ok]
    have hE : ∀ (d' : Nat) v, (alloc.vec.Vec.deref edges).val[d']? = some v →
        ∀ x ∈ v.val, x.2.val < (alloc.vec.Vec.deref edges).val.length := by
      intro d' v hv x hx
      rw [Lemma.Proofs.deref_val] at hv ⊢
      rw [hel]
      exact siteEdge_lt hsh hsc htyped (edgeOk_siteEdge (hokE d' v hv x hx))
    have hUl : ∀ x ∈ (alloc.vec.Vec.deref units).val,
        x.1.val < (alloc.vec.Vec.deref edges).val.length := by
      intro x hx
      rw [Lemma.Proofs.deref_val] at hx ⊢
      rw [hel]
      exact units_def_lt hu x hx
    obtain ⟨leads, hL1, hll, hleads⟩ := spec_imp_exists (leads_to_units_spec _ _ hE hUl)
    rw [hL1, bind_ok]
    obtain ⟨is, hI1, his⟩ := spec_imp_exists idSet_new_spec
    rw [hI1, bind_ok]
    rw [show alloc.vec.Vec.is_empty units = ok (decide (units.val.length = 0)) from rfl, bind_ok]
    have leadsLen : leads.val.length = edges.val.length := by simpa using hll
    have hroomG0 := globals_room h.globals hc.repr h64
    by_cases hue : units.val = []
    · -- no unit: no global read
      have hdec : decide (units.val.length = 0) = true := by simp [hue]
      simp only [hdec, ↓reduceIte]
      step with (with_call (insert_spec W.globals (d, l, 0#usize) (alloc.vec.Vec.len W.global_sets)
        h.globals.1 (fun _ => by omega))) as ⟨added, kt, write, hins, hwf⟩
      have hGr : GlobalsRep heap
          { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } [] [] :=
        ⟨his, by simp⟩
      obtain ⟨g0, hC1, hg0⟩ := spec_imp_exists (globals_copy_spec hGr (by simp; omega))
      rw [hC1, bind_ok]
      obtain ⟨v, hv1, hvv⟩ := vpush_ok W.global_sets g0 (by rw [h.globals.2.1]; omega)
      rw [hv1, bind_ok, spec_ok]
      have hiff : ∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps [] [] ρ := fun ρ =>
        ⟨fun hr => (globalRead_of_empty hu hue hr).elim, fun ⟨x, hx, _⟩ => by cases hx⟩
      have hEw0 : EdgesWf w [] := by
        refine ⟨?_, ?_⟩
        · intro F rel F' hx
          cases hx
        · intro e hx
          cases hx
      have hPw0 : PlacesWf w ps T [] [] := fun x hx => by cases hx
      have hEF0 : EdgesFirstMet w T [] := fun F rel F' hx => by cases hx
      have hM0 := globalsMemo_write h.globals hD hm hmiss (key := (d, l, 0#usize)) rfl rfl rfl
        (i := alloc.vec.Vec.len W.global_sets) (by simp) hins hwf
        (W' := { W with globals := kt, global_sets := v }) hvv hg0 (by simp) hEw0 hPw0 hEF0
        (fun e he => by cases he) List.nodup_nil (fun e he => by cases he) hiff
      have hl0 := worldLedger_memo hl hM0
      refine ⟨.inr ⟨hO,units,edges,leads,is,hU1,hE1,hL1,leadsLen,hI1,
        .inl ⟨hue,added,kt,g0,v,write,⟨hC1,[],[],hGr,hg0⟩,hv1,rfl⟩⟩,
        ps, T, mstepL_grow hM hgh (heapExtends_refl _) hw hcs rfl (keepsA_refl W)
        (recKeep_same rfl) (List.prefix_refl _) (List.prefix_refl _) hG hl0 bound, (fun _ _ h => .inl h),
        fun g hg => ?_, fun e he => by simp at he⟩
      simp only [core.result.Result.Ok.injEq] at hg
      subst hg
      exact ⟨[], [], hGr, hEw0, hPw0, hEF0, hiff, fun e he => absurd he List.not_mem_nil,
        List.nodup_nil, fun e he => absurd he List.not_mem_nil⟩
    · -- the walk
      have hdec : decide (units.val.length = 0) = false := by simp [hue]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hrt : NatRep W.ctx.program.root w.ctx.prog.root := hc.agree.prog.2.2.1
      have hp0 : PathRep heap (0#usize).val [] := PathRep.nil hw.1
      let B : WalkBudget := ⟨{Λ.U with places := ps.toFinset},some (Λ.U.slots T),some (fun _ => False)⟩
      have rootState : WalkState W.ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N B Λ.heapB w wid T rs W heap ps :=
        ⟨⟨ob,hl.rep,{hl.ledger with},hl.mat,hl.fams⟩,fun _ slot => slot.2.elim⟩
      obtain ⟨root, heap1, hmk, hroot1, hS1⟩ := ws_make_instance (U := B) (p := 0#usize)
        (fits_slots hf ((List.toFinset_card_le ps).trans bound)) hn hw hcs rootState (by omega) hrt hp0 (hroot T)
      have hmkS : eval.cells.make_instance heap W.ctx.program.root 0#usize
          (alloc.vec.Vec.new eval.heap.Arg) ⦃ r => r = (root, heap1) ⦄ := by
        rw [hmk, spec_ok]
      step with hmkS as ⟨root', heap1', hrr', hrh'⟩
      subst root' heap1'
      obtain ⟨kt, hkt, hkte, hktw⟩ := keyTable_new_ok
      rw [hkt, bind_ok]
      obtain ⟨v, hv1, hvv⟩ := vpush_ok (alloc.vec.Vec.new Usize) root (by simp [h64])
      rw [hv1, bind_ok]
      step with (with_call (insert_spec kt (root, 0#usize, 0#usize) 0#usize hktw
        (fun _ => by rw [hkte, h64]; simp))) as ⟨added, kt1, rootInsert, hins1, hwf1⟩
      have hext1 : HeapExtends heap heap1 := hS1.stp.ext
      have hw1 : WfHeap W.ctx.program.exprs.nodes.val heap1 := hS1.stp.wf
      have hcs1 : CellsSmall heap1 := hS1.small
      obtain ⟨ob1, localLedger⟩ := hS1.wl.1
      have hl1 : WorldLedger W.ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB heap1 W w wid ps T rs ob1 ps.toFinset :=
        ⟨localLedger.rep,{localLedger.ledger with},localLedger.mat,localLedger.fams⟩
      have placed := Machine.GlobalBytes.emptyInstance hmk
        (ledgerBytes (fits_slots hf ((List.toFinset_card_le ps).trans bound)) hS1.wl.1 hw1 hcs1 plan)
      have hreq1 := gv_requestRep_ext hext1 hreq
      have hsite : SiteSpec W.ctx.program.exprs.nodes.val W.ctx w :=
        siteSpec_holds hc.agree (fun k dd hk => by
          obtain ⟨D', hD'⟩ := site_def_w E htyped hk
          have := (List.getElem?_eq_some_iff.mp hD').1
          have := hc.repr.2.2.1.1
          omega)
      have hu' : (alloc.vec.Vec.deref units).val.map vals3 =
          if NUGate w.ctx.prog w.ctx.ann d.val l.val then
            nameableUnits w.ctx.prog w.ctx.ann d.val l.val else [] := by
        rw [Lemma.Proofs.deref_val]; exact hu
      have hne' : (alloc.vec.Vec.deref units).val ≠ [] := by
        rw [Lemma.Proofs.deref_val]; exact hue
      have hok' : ∀ d v, edges.val[d]? = some v → ∀ x ∈ v.val,
          EdgeOk w.ctx.prog w.ctx.ann d x := hokE
      have hleads' : ∀ x b, (alloc.vec.Vec.deref leads).val[x]? = some b →
          (b = true ↔ LeadsE edges.val (UnitDef (alloc.vec.Vec.deref units).val) x) := by
        intro x b hx
        rw [Lemma.Proofs.deref_val] at hx
        have := hleads x b hx
        rwa [Lemma.Proofs.deref_val] at this
      have hlen' : (alloc.vec.Vec.deref leads).val.length = w.ctx.prog.definitions.length := by
        rw [Lemma.Proofs.deref_val, hll, Lemma.Proofs.deref_val, hel]
      obtain ⟨R, hR, trace, hpost⟩ := spec_imp_exists (global_walk_L hn E plan hrq hrr h64 hf (rs := rs)
        hc hreq1 hsite hGM hGc hReach hok' hall (alloc.vec.Vec.deref units) hu' hne'
        (fun sd => by rw [Lemma.Proofs.deref_val]; exact unitsOk_of hc hu sd)
        (alloc.vec.Vec.deref leads) hleads' hlen' (hcov _ hu') _ _ hroom hNE
        (by simpa using hroomG)
        (tourInvL_start hw1 hcs1 hl1 hG hroot1 hvv hkte hktw hins1 hwf1 is))
      obtain ⟨res, self1, heap2, gw, out⟩ := R
      have hRS : eval.query.world.World.global_walk W heap1 (alloc.vec.Vec.deref units)
          (alloc.vec.Vec.deref leads)
          { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
            steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
          { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) }
          ⦃ r => r = (res, self1, heap2, gw, out) ⦄ := by
        rw [hR, spec_ok]
      step with hRS as ⟨res', self1', heap2', gw', out', e1, e2, e3, e4, e5⟩
      subst res' self1' heap2' gw' out'
      have indices {ps2 T2} (growth : WalkAlloc w d.val l.val (alloc.vec.Vec.deref units).val T2 ps ps2)
          (pre : ps <+: ps2) (nd : ps2.Nodup) {i : Nat} {π} (slot : ps2[i]? = some π) :
          ps[i]? = some π ∨ ps.length ≤ i ∧ MemberWalkSlot w d.val l.val T2 π ∧ (GlobalDem w d.val l.val π ∨ GlobalRead w d.val l.val π) :=
        (growth.index pre nd slot).imp_right fun ⟨fresh, origin,raw⟩ => ⟨fresh, ⟨_, hu', origin⟩,raw⟩
      cases res with
      | Err e =>
        dsimp only [TourPostL] at hpost
        rw [branch_err', bind_ok]
        dsimp only
        rw [from_residual_err', bind_ok, spec_ok]
        obtain ⟨ps2, T2, ⟨he2, hw2, hcs2, hctx2, hKF2, changes, hps2, hT2, newSlots, hG2, ob2, hl2⟩, σ, hσ, hdem,
          hun⟩ := hpost
        refine ⟨.inr ⟨hO,units,edges,leads,is,hU1,hE1,hL1,leadsLen,hI1,.inr ⟨hue,
          root,heap1,kt,v,added,kt1,_,_,_,placed,hkt,hv1,rootInsert,rfl,rfl,hR,trace,changes,
          hKF2.1.2.2,?_⟩⟩,ps2, T2, mstepL_grow hM hgh (heapExtends_trans hext1 he2) hw2 hcs2 hctx2
          hKF2.1.1 hKF2.1.2.1 hps2 hT2 hG2 hl2
            (((hcov _ hu').1 T2 hG2).advance newSlots |>.length hl2.rep.table.2.1),
          (fun _ _ h => indices newSlots hps2 hl2.ledger.psNodup h),
          fun g hg => by simp at hg, fun e' he' => ?_⟩
        · rfl
        simp only [core.result.Result.Err.injEq] at he'
        subst he'
        exact ⟨σ, hσ, hdem, hun⟩
      | Ok u =>
        dsimp only [TourPostL] at hpost
        rw [branch_ok', bind_ok]
        dsimp only
        obtain ⟨ps2, T2, ⟨hk2, ⟨he2, hw2, hcs2, hctx2, hKF2, changes, hps2, hT2, newSlots, hG2, ob2, hl2⟩, hix,
          htab, hpi, hpe, hpl, hek, hins, hspl, hnew, hol, -, Ls, hLsl, hst, -, hwk⟩⟩ := hpost
        have hrep2 := hl2.rep
        have bound2 := ((hcov _ hu').1 T2 hG2).advance newSlots |>.length hl2.rep.table.2.1
        have hL2 := ledger_load_of_place_count hl2.ledger hw2 (Dr := Λ.Dr) {hf.toStaticFits with} bound2
        unfold wlR at hL2
        have hLs' : Ls.length = gw.own.val.length := by rw [hLsl, hol]
        have hst' : gw.steps.val = Ls.flatten := by rw [hst]; simp
        have hM2 : 2 * ps2.length + 2 ≤ Usize.max := by omega
        have hP0 : IdSetRep out.places [] := by rw [hpl]; exact his
        step with (with_call (wanted_own_spec self1 gw.own hM2 (fun s hs => tour_own hLs' hwk hs) out
          (alloc.vec.Vec.new Bool) 0#usize (by simp) hP0 (by simp) (by simp)
          (fun j s ys hj => by simp at hj))) as ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
            c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, ownCall, out1, wanted', hr0, hed1,
            hwl1, hwv1, P1, hP1, hP1M, hP1i⟩
        simp only [wdone, Prod.mk.injEq] at hr0
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr0
        have hTS := fun st (hs : st ∈ gw.steps.val) => tour_step hLs' hwk (hst' ▸ hs)
        step with (with_call (wanted_closure_spec c24.val gw.steps
          (fun st hs => by
            obtain ⟨h1, h2, -⟩ := hTS st hs
            rw [hwl1, hol]; exact ⟨by rw [← hol]; exact h1, h2⟩)
          c24 true rfl (fun _ h => h) (fun _ h => Wanted.own h) (fun h => by cases h)))
          as ⟨wanted1, closureCall, hwl2, hwv2⟩
        step with (with_call (wanted_steps_spec c23 gw.steps wanted1 hM2
          (fun st hs => by
            obtain ⟨-, h2, ys, hys, hysM⟩ := hTS st hs
            exact ⟨by rw [hwl2, hwl1, hol]; exact h2, ys, hys, hysM⟩)
          0#usize (by simp) hP1 hP1M)) as ⟨out2, stepsCall, hed2, P2, hP2, hP2M, hP2i⟩
        have hmiss1 : keyGet self1.globals d.val l.val 0 = none := by
          rw [hKF2.1.2.2.1]; exact hmiss
        have hroomG2 := globals_room hrep2.globals hc.repr h64
        step with (with_call (insert_spec self1.globals (d, l, 0#usize) (alloc.vec.Vec.len self1.global_sets)
          hrep2.globals.1 (fun _ => by omega))) as ⟨added2, kt5, write, hins5, hwf5⟩
        have hek' : ∀ e ∈ out.edges.val, EdgeKeyOk w T2 heap2 e ∧ EdgeRoot T2 heap2 e :=
          fun e he => (hek e he).resolve_left (by simp)
        have h0 : ∃ ci, gw.insts.val[0]? = some ci ∧
            InstanceRep W.ctx.program.exprs.nodes.val heap2 ci.val (.mk w.ctx.prog.root [] []) :=
          ⟨root, getElem?_of_prefix hpi (by rw [hvv]; rfl), gv_instanceRep_ext he2 hroot1⟩
        have hw0 : ∀ (j : Nat) b, c24.val[j]? = some b →
            ∃ s ys, gw.own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty := by
          intro j b hj
          have hjl : j < gw.own.val.length := hwl1 ▸ (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨ys, hys, -⟩ := tour_own hLs' hwk (List.getElem_mem hjl)
          have := hwv1 j _ ys (List.getElem?_eq_getElem hjl) hys
          rw [hj, Option.some.injEq] at this
          exact ⟨_, ys, List.getElem?_eq_getElem hjl, hys, this⟩
        have hPx : ∀ x, x ∈ P2 ↔ (∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat),
            gw.own.val[i]? = some s ∧ IdSetRep s ys ∧ x ∈ ys) ∨
            ∃ st ∈ Ls.flatten, Wanted c24.val Ls.flatten st.2.1.val ∧
              ∃ ys, IdSetRep st.2.2 ys ∧ x ∈ ys := by
          intro x
          rw [hP2i, hP1i]
          constructor
          · rintro ((h | ⟨i, s, ys, -, h1, h2, h3⟩) | ⟨i, st, ys, -, h1, h2, h3, h4⟩)
            · simp at h
            · exact .inl ⟨i, s, ys, h1, h2, h3⟩
            · have hm := List.mem_of_getElem? h1
              have := (hwv2 _ _ h2).mp rfl
              rw [hst'] at hm this
              exact .inr ⟨st, hm, this, ys, h3, h4⟩
          · rintro (⟨i, s, ys, h1, h2, h3⟩ | ⟨st, hm, hW, ys, h3, h4⟩)
            · exact .inl (.inr ⟨i, s, ys, Nat.zero_le _, h1, h2, h3⟩)
            · have hm' : st ∈ gw.steps.val := hst' ▸ hm
              obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm'
              have hsl : st.2.1.val < wanted1.val.length := by
                rw [hwl2, hwl1, hol]; exact (hTS st hm').2.1
              obtain ⟨b, hb⟩ : ∃ b, wanted1.val[st.2.1.val]? = some b :=
                ⟨_, List.getElem?_eq_getElem hsl⟩
              have hbt : b = true := (hwv2 _ _ hb).mpr (hst' ▸ hW)
              subst hbt
              exact .inr ⟨i, st, ys, Nat.zero_le _, hi, hb, h3, h4⟩
        obtain ⟨Es, hEs, hEw, hiff⟩ := globals_exact E hok' hall hu' hne' hleads' hlen'
          (hGM T2 hG2) hw2 hix (fun e he => (hek' e he).1) hins hLs' hol hwk h0 c24.val hw0 hwl1
          hPx
        have hGR : GlobalsRep heap2 out2 P2 Es := ⟨hP2, by rw [hed2, hed1]; exact hEs⟩
        have hPw : PlacesWf w ps2 T2 P2 Es :=
          placesWf_walk E hEs hins hspl hLs' hwk fun x hx => by
            rcases (hPx x).mp hx with ⟨i, s, ys, h1, h2, h3⟩ | ⟨st, hm, -, ys, h3, h4⟩
            · exact .inl ⟨i, s, ys, h1, h2, h3⟩
            · exact .inr ⟨st, hm, ys, h3, h4⟩
        have hEF : EdgesFirstMet w T2 Es := edgesFirstMet_of_rep hEs fun e he => (hek' e he).1
        have hEr : ∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T2 :=
          keys_of_edgeRoots (G := out) ⟨hP0, hEs⟩ fun e he => (hek' e he).2
        have hP2l : P2.length ≤ ps2.length := length_le_of_rep hP2 hP2M
        step with (with_call (globals_copy_spec hGR (by omega))) as ⟨g8, copyCall, hg8⟩
        obtain ⟨v8, hv8, hvv8⟩ := vpush_ok self1.global_sets g8
          (by rw [hrep2.globals.2.1]; omega)
        rw [hv8, bind_ok, spec_ok]
        have hM8 := globalsMemo_write hrep2.globals hD hm hmiss1 (key := (d, l, 0#usize)) rfl rfl
          rfl (i := alloc.vec.Vec.len self1.global_sets) (by simp) hins5 hwf5
          (W' := { self1 with globals := kt5, global_sets := v8 }) hvv8 hg8 hP2M hEw hPw hEF hEr
          (keys_nodup_of_rep hw2 hEs (edges_nodup_of_table htab))
          (keys_globalRoot_of_rep hEs fun e he => (hek' e he).1) hiff
        have hl8 := worldLedger_memo hl2 hM8
        refine ⟨.inr ⟨hO,units,edges,leads,is,hU1,hE1,hL1,leadsLen,hI1,.inr ⟨hue,
          root,heap1,kt,v,added,kt1,_,_,_,placed,hkt,hv1,rootInsert,rfl,rfl,hR,trace,changes,
          hKF2.1.2.2,?_⟩⟩,ps2, T2, mstepL_grow hM hgh (heapExtends_trans hext1 he2) hw2 hcs2 hctx2
          hKF2.1.1 hKF2.1.2.1 hps2 hT2 hG2 hl8 bound2,
          (fun _ _ h => indices newSlots hps2 hl2.ledger.psNodup h), fun g hg => ?_, fun e he => by simp at he⟩
        · exact ⟨out2,⟨c23,c24,wanted1,ps2,ownCall,closureCall,stepsCall,hwl1,hwl2,hed1,hed2,
            ⟨P1,hP1,hP1M⟩,bound2⟩,added2,kt5,g8,v8,write,⟨copyCall,P2,Es,hGR,hg8⟩,hv8,rfl⟩
        simp only [core.result.Result.Ok.injEq] at hg
        subst hg
        exact ⟨P2, Es, hGR, hEw, hPw, hEF, hiff, hEr,
          keys_nodup_of_rep hw2 hEs (edges_nodup_of_table htab),
          keys_globalRoot_of_rep hEs fun e he => (hek' e he).1⟩

end Lemma.Link.QueryWorld
