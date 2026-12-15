module
public import Proofs.Query.KeyChildren
public import Proofs.Query.RoomLedgerWalkChildren

/-! The room of the walks, route B, layer 5 (rd-run-18): the applications a walk goes through
(`app_children`, `app_step`) in the ledger. The frame and the place of an application and the key
of its instances are of the universe (`AppCover`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **`World::app_children` in the walk** (`app_children_spec` in the ledger). -/
theorem app_children_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {s : eval.query.world.Reached} {I : Instance}
    (hs : InstanceRep nodes heap s.«instance».val I) (hsr : ReadsOk ps s.reads) {n : Usize}
    (hn : n.val < nameLimit) (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : AppCover U w T I n.val) :
    eval.query.world.World.app_children W heap s n ⦃ q =>
      (P.queryRoom A N ≤ roomCap → AppRun W heap s n q) ∧
      WalkPostL nodes P A N U heapB w wid T rs W heap ps
        (fun heap' ps' (out : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (AppOf w I n.val) out.val ∧
            out.val.length ≤ heap'.cells.val.length ∧ out.val.length ≤ 1 ∧
            ∀ x ∈ out.val, ∀ ρ, Holds ps' x.reads ρ ↔ Holds ps' s.reads ρ ∨
              ∃ l e, w.ctx.evidence.application I.definition n.val = some (l, e) ∧
                ρ = ⟨I.frameOf l, e⟩)
        (fun σ => ∃ l e, w.ctx.evidence.application I.definition n.val = some (l, e) ∧
          σ = ⟨I.frameOf l, e⟩) q ∧
      (∀ r, q.1 = .Ok r → ∀ y ∈ r.val, ReadsFrom q.2.1 s.reads y.reads) ⦄ := by
  unfold eval.query.world.World.app_children
  step with with_call (gv_instance_definition hs) as ⟨d,defCall, hd⟩
  refine spec_bind (with_call (app_lookup hc d n)) ?_
  rintro o ⟨lookup,ho⟩
  cases o with
  | none =>
    dsimp only at ho ⊢
    rw [spec_ok]
    refine ⟨fun _ => ⟨d,defCall,.inl ⟨lookup,rfl⟩⟩, ?_, fun r hr y hy => by
      injection hr with hr; subst hr; simp [alloc.vec.Vec.new] at hy⟩
    refine ⟨ps, WS.refl hw h hcs, fun r hr => ?_, fun e he => (by cases he)⟩
    injection hr with hr
    subst hr
    refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
      by simp, fun x hx => by simp at hx⟩
    obtain ⟨l, e, he, -⟩ := hJ
    rw [hd.1] at ho
    exact absurd he (ho l e)
  | some p =>
    obtain ⟨owner, e⟩ := p
    obtain ⟨l, x, hol, hx, hev⟩ := ho
    rw [hd.1] at hev
    obtain ⟨hUf, hUp, hUk⟩ := hU l x hev
    obtain ⟨frame, heap1, hfr, hfrr, hS1⟩ := ws_make_frameR hf hwe hw hcs h hroom hs hol hUf
    refine spec_bind_ok hfr ?_
    have hp : PlaceRep nodes heap1 { frame := frame, expr := e } ⟨I.frameOf l, x⟩ :=
      ⟨hfrr, hx⟩
    unfold eval.query.world.World.rep
    obtain ⟨⟨r,W2,heap2⟩,recallCall,ps2,hS2,hmem2,hok,herr⟩ := spec_imp_exists (recall_W E h64 hf hwe hS1.stp.wf hS1.small hS1.wl hp hUp hroom)
    simp only [uncurry_apply_pair, recallCall, bind_ok]
    cases r with
    | Err q =>
      simp only [uncurry_apply_pair, branch_err', from_residual_err', bind_ok]
      rw [spec_ok]
      refine ⟨fun plan => ⟨d,defCall,.inr ⟨owner,e,frame,heap1,lookup,
          ⟨hfr,Machine.GlobalBytes.rootWrite hfr (walkCounts plan hf hS1.wl hS1.stp.wf).1⟩,recallCall⟩⟩, ?_, fun r hr => by cases hr⟩
      obtain ⟨rfl, hu⟩ := herr _ rfl
      refine ⟨ps2, hS1.trans hS2, fun r hr => (by cases hr), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨_, gv_placeRep_ext hS2.stp.ext hp, ⟨l, x, hev, rfl⟩, hu⟩
    | Ok val =>
      simp only [uncurry_apply_pair, branch_ok', bind_ok]
      obtain ⟨a, hra, har, hfin, source⟩ := hok val rfl
      have hs2 := gv_instanceRep_ext (heapExtends_trans hS1.stp.ext hS2.stp.ext) hs
      step with with_call (gv_instance_path hs2) as ⟨base,baseCall, hbase⟩
      obtain ⟨path, heap3, hpush, hpath, hS3⟩ := ws_path_pushR (s := .Application n)
        (g := .application n.val) hf hwe hS2.stp.wf hS2.small hS2.wl hroom hbase ⟨rfl, hn⟩ hUk
      rw [hpush, bind_ok]
      have hra3 := repRep_mono hS3.stp.ext hra.1
      step with with_call (insts_of_spec hra3) as ⟨js,instances, hjs, hjsl⟩
      have hp3 := gv_placeRep_ext (heapExtends_trans hS2.stp.ext hS3.stp.ext) hp
      step with with_call (id_W hf hwe hS3.stp.wf hS3.small hS3.wl hp3 hUp hroom) as ⟨pid, W4,idCall, ps4, hpid, hS4⟩
      have hsr4 : ReadsOk ps4 s.reads := readsOk_mono (hS2.stp.pre.trans hS4.stp.pre) hsr
      have hL4 := wl_cells_places hf hS4.wl hS4.stp.wf
      refine spec_bind (with_call (app_loop_spec hS3.stp.wf W4 hsr4 hpath hjs hpid (by omega))) ?_
      rintro _ ⟨loopCall,out, rfl, hrs, hrd, hin, hcov, hlen⟩
      show (ok (core.result.Result.Ok out, W4, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have one := apply_insts_le_one hev (repRep_insts_nodup hS3.stp.wf hra3)
        (fun J hJ => (har.insts J).mpr hJ)
      have jsOne := hjs.length_eq.le.trans one
      have hone := hlen.trans jsOne
      refine ⟨fun plan => ?_, ?_, fun r hr y hy => ?_⟩
      · have c2 := walkCounts plan hf hS2.wl hS2.stp.wf
        have c4 := walkCounts plan hf hS4.wl hS4.stp.wf
        exact ⟨d,defCall,.inr ⟨owner,e,frame,heap1,lookup,
          ⟨hfr,Machine.GlobalBytes.rootWrite hfr (walkCounts plan hf hS1.wl hS1.stp.wf).1⟩,val,W2,heap2,base,path,js,pid,
          recallCall,⟨c2.1,nodes,ps2,a,c2.2,hra,_,source⟩,baseCall,
          Machine.GlobalBytes.pathStore hpush (walkCounts plan hf hS3.wl hS3.stp.wf).1,instances,idCall,loopCall,jsOne,
          hone,fun x hx => ⟨ps4,c4.2,hrs x hx⟩⟩⟩
      rotate_left
      · injection hr with hr
        subst hr
        refine readsFrom_of_holds hS4.wl.1.rep.table.2.1 (hrs y hy) fun ρ hρ => ?_
        rcases (hrd y hy ρ).mp hρ with h | rfl
        · exact Or.inl h
        · exact Or.inr (pFin_mono (fun i h => hS4.stp.keeps.1.1.1 i (hS3.stp.keeps.1.1.1 i h))
            (hS3.stp.pre.trans hS4.stp.pre) (pFin_of_finRec hfin))
      refine ⟨ps4, (hS1.trans hS2).trans (hS3.trans hS4), ?_, ?_⟩
      rotate_left
      · intro e he; cases he
      intro r hr
      injection hr with hr
      subst hr
      refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => ?_⟩, hlen.trans hjsl, hone, fun y hy ρ => ?_⟩
      · obtain ⟨J, hJ, hJm, hJp⟩ := hin y hy
        refine ⟨J, hJ, l, x, hev, (har.insts J).mpr hJm, ?_⟩
        rw [hJp]
      · obtain ⟨l', e', he', hm', hp'⟩ := hJ
        rw [he'] at hev
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        exact hcov J ((har.insts J).mp hm') hp'
      · rw [hrd y hy ρ]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨l, x, hev, rfl⟩
        · rintro (h | ⟨l', e', he', rfl⟩)
          · exact Or.inl h
          · rw [hev] at he'
            simp only [Option.some.injEq, Prod.mk.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            exact Or.inr rfl

/-- The invariant of the loop of `app_step` in the ledger. -/
abbrev AppStepInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (n : Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable ×
      Option eval.outcome.Place × Usize)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (next : alloc.vec.Vec eval.query.world.Reached) (index : eval.table.KeyTable)
    (need : Option eval.outcome.Place) (k : Usize) (ps' : List Place),
    q = tup W' (heap', next, index, need, k) ∧ k.val ≤ states.length ∧
    WS nodes P A N U heapB w wid T rs W0 heap0 ps0 W' heap' ps' ∧
    IndexOk next.val index ∧ ReadsAll ps' next.val ∧
    (∀ x ∈ next.val, ∃ J, InstanceRep nodes heap' x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ AppOf w I n J) ∧
    (need = none → ∀ k' x I J, k' < k.val → states[k']? = some x →
      InstanceRep nodes heap0 x.«instance».val I → AppOf w I n J →
      ∃ z ∈ next.val, InstanceRep nodes heap' z.«instance».val J) ∧
    (∀ p, need = some p → ∃ σ, PlaceRep nodes heap' p σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ ∃ l e,
        w.ctx.evidence.application I.definition n = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) ∧
      Unfin W' ps' σ) ∧
    next.val.length ≤ heap'.cells.val.length ∧
    RdSound nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) k.val) ∧
    (need = none → RdComplete nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) k.val))

/-- What the loop of `app_step` gives in the ledger. -/
abbrev AppStepDoneL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (n : Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (next : alloc.vec.Vec eval.query.world.Reached) (need : Option eval.outcome.Place)
    (ps' : List Place),
    q = tup W' (heap', next, need) ∧ WS nodes P A N U heapB w wid T rs W0 heap0 ps0 W' heap' ps' ∧
    ReadsAll ps' next.val ∧
    (∀ x ∈ next.val, ∃ J, InstanceRep nodes heap' x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ AppOf w I n J) ∧
    (need = none → ∀ I J, StateOf nodes heap0 states I → AppOf w I n J →
      ∃ z ∈ next.val, InstanceRep nodes heap' z.«instance».val J) ∧
    (∀ p, need = some p → ∃ σ, PlaceRep nodes heap' p σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ ∃ l e,
        w.ctx.evidence.application I.definition n = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) ∧
      Unfin W' ps' σ) ∧
    next.val.length ≤ heap'.cells.val.length ∧
    RdSound nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) states.length) ∧
    (need = none →
      RdComplete nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) states.length))

/-- **The loop of `app_step` in the walk** (`app_step_loop_spec` in the ledger). -/
theorem app_step_loop_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WalkState nodes P A N U heapB w wid T rs W0 heap0 ps0)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap0 x.«instance».val I)
    (hsr : ReadsAll ps0 states.val)
    {n : Usize} (hn : n.val < nameLimit) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap0 x.«instance».val I → AppCover U w T I n.val)
    {index : eval.table.KeyTable} (hix : index.entries.val = []) (hwix : WfKeyTable index) :
    eval.query.world.World.app_step_loop W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 states n (alloc.vec.Vec.new _) index none 0#usize
      ⦃ q => (P.queryRoom A N ≤ roomCap → KeyAppPath AppRun MergeRun W0 heap0 states n index q) ∧
        AppStepDoneL nodes P A N U heapB w wid T rs W0 heap0 ps0 states.val n.val q ⦄ := by
  have hmax : states.val.length ≤ Usize.max := states.property
  unfold eval.query.world.World.app_step_loop
  apply plannedHistory
    (measure := fun q => if (wx q).2.2.2.1.isSome then 0
      else states.val.length + 1 - (wx q).2.2.2.2.val)
    (inv := AppStepInvL nodes P A N U heapB w wid T rs W0 heap0 ps0 states.val n.val)
  · rintro x ⟨W1, heap1, next, idx, need, k, ps1, rfl, hk, hS1, hI1, hrs, hsnd, hcmp, hneed,
      hnl, hsd, hcp⟩
    dsimp only [tup]
    unfold eval.query.world.World.app_step_loop.body
    cases need with
    | some p =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨fun _ => ⟨W1,heap1,next,idx,some p,k,rfl,.inl ⟨.inl rfl,rfl⟩⟩,?_⟩
      exact ⟨W1, heap1, next, some p, ps1, rfl, hS1, hrs, hsnd, fun h => (nomatch h), hneed,
        hnl, rdSound_imp (fun J ρ h => sq_mono hk h) hsd, fun h => (nomatch h)⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : k < Slice.len states
      · simp only [hlt, ↓reduceIte]
        have hlt' : k.val < states.val.length := by simpa using hlt
        obtain ⟨y, hy⟩ : ∃ y, states.val[k.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
        rw [slice_index_ok hy, bind_ok]
        have hym := List.mem_of_getElem? hy
        obtain ⟨I, hI⟩ := hst y hym
        have hI1' := gv_instanceRep_ext hS1.stp.ext hI
        have hc1 : WCtx nodes W1.ctx w := hS1.stp.ctx ▸ hc
        step with (with_call (app_children_W E h64 hf hwe hc1 hS1.stp.wf hS1.small hS1.wl hI1'
          (readsOk_mono hS1.stp.pre (hsr y hym)) hn hroom (hU y hym I hI))) as
        ⟨r3, W2, heap2, child, trace, hpost⟩
        obtain ⟨ps2, hS2, hok, herr⟩ := hpost
        dsimp only at hS2 hok herr
        have hext : HeapExtends heap1 heap2 := hS2.stp.ext
        have hcl : heap1.cells.val.length ≤ heap2.cells.val.length := hext.1.length_le
        have hL2 := wl_cells_places hf hS2.wl hS2.stp.wf
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize)
          (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        have hyS : StateOf nodes heap0 states.val I := ⟨y, hym, hI⟩
        cases r3 with
        | Ok c =>
          obtain ⟨⟨hcr, hcs, hcc⟩, hcl2, -, hcrd⟩ := hok c rfl
          dsimp only
          step with (with_call (merge_spec next idx c hI1 (readsAll_mono hS2.stp.pre hrs) hcr (by omega))) as
            ⟨r4, mergeCall, hI2, hrs2, hset2, hlen2, hrdi2⟩
          obtain ⟨next2, idx2⟩ := r4
          dsimp only at hI2 hrs2 hset2 hlen2
          show (do
            let (next1, index1, need1) ← (ok (next2, idx2, none) : Result _)
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next1, index1, need1, k2)))) ⦃ _ ⦄
          rw [bind_ok]
          show (do
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next2, idx2, (none : Option eval.outcome.Place), k2)))) ⦃ _ ⦄
          rw [hk2, bind_ok, spec_ok]
          obtain ⟨hm1, hm2⟩ := merged hset2
          have hsnd2 : ∀ x ∈ next2.val, ∃ J, InstanceRep nodes heap2 x.«instance».val J ∧
              ∃ I, StateOf nodes heap0 states.val I ∧ AppOf w I n.val J := by
            intro x hx
            obtain ⟨z, hz, e⟩ := hm1 x hx
            rcases hz with hz | hz
            · obtain ⟨J, hJ, hJI⟩ := hsnd z hz
              exact ⟨J, e ▸ gv_instanceRep_ext hext hJ, hJI⟩
            · obtain ⟨J, hJ, hJa⟩ := hcs z hz
              exact ⟨J, e ▸ hJ, I, hyS, hJa⟩
          have hpre02 : ps0 <+: ps2 := hS1.stp.pre.trans hS2.stp.pre
          obtain ⟨hcS, hcC⟩ := app_rd (s := y) hpre02 (hsr y hym) ⟨hcr, hcs, hcc⟩ hcrd
          have hsd1 := rdSound_mono hext hS2.stp.pre hrs hsd
          have hcp1 := rdComplete_mono hext hS2.stp.pre (hcp rfl)
          have hsucc : ∀ J ρ, SQ nodes heap0 ps0 states.val (AppP w n.val) k2.val J ρ ↔
              SQ nodes heap0 ps0 states.val (AppP w n.val) k.val J ρ ∨
                AppRd w I n.val (Holds ps0 y.reads) J ρ := fun J ρ => by
            rw [hk2']; exact sq_succ hy hI
          have nextLength : next2.val.length ≤ heap2.cells.val.length := states_length hI2 fun x hx => by
              obtain ⟨J, hJ, -⟩ := hsnd2 x hx
              exact ⟨J, hJ⟩
          refine ⟨fun plan => ?_,?_⟩
          · obtain ⟨cells,places⟩ := walkCounts plan hf hS2.wl hS2.stp.wf
            exact ⟨W1,heap1,next,idx,none,k,rfl,.inr ⟨y,.Ok c,W2,heap2,k2,hy,child,trace plan,
              next2,idx2,⟨mergeCall,nextLength.trans cells,ps2,places,hI1,
                readsAll_mono hS2.stp.pre hrs,hcr⟩,rfl⟩⟩
          refine ⟨⟨W2, heap2, next2, idx2, none, k2, ps2, rfl, by omega, hS1.trans hS2,
            hI2, hrs2, hsnd2, fun _ k' x I' J hk' hx hxI hJ => ?_,
            fun p hp => (nomatch hp), nextLength,
            rdSound_imp (fun J ρ h => (hsucc J ρ).mpr h) (rdSound_merge hrdi2 hset2 hsd1 hcS),
            fun _ => rdComplete_imp (fun J ρ h => (hsucc J ρ).mp h)
              (rdComplete_merge hrdi2 hcp1 hcC)⟩, ?_⟩
          · by_cases hkk : k' < k.val
            · obtain ⟨z, hz, hzJ⟩ := hcmp rfl k' x I' J hkk hx hxI hJ
              obtain ⟨y', hy', e⟩ := hm2 z (Or.inl hz)
              exact ⟨y', hy', e ▸ gv_instanceRep_ext hext hzJ⟩
            · have : k' = k.val := by omega
              subst this
              rw [hy] at hx
              cases hx
              have hII := Lists.instanceFun hI _ hxI
              subst hII
              obtain ⟨z, hz, hzJ⟩ := hcc J hJ
              obtain ⟨y', hy', e⟩ := hm2 z (Or.inr hz)
              exact ⟨y', hy', e ▸ hzJ⟩
          · show (if (none : Option eval.outcome.Place).isSome = true then 0
              else states.val.length + 1 - k2.val) < (if (none : Option eval.outcome.Place).isSome = true
              then 0 else states.val.length + 1 - k.val)
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
        | Err q =>
          obtain ⟨σ, hpσ, ⟨l, e, he, rfl⟩, hu⟩ := herr q rfl
          dsimp only
          rw [bind_ok]
          show (do
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next, idx, some q, k2)))) ⦃ _ ⦄
          rw [hk2, bind_ok, spec_ok]
          refine ⟨fun plan => ⟨W1,heap1,next,idx,none,k,rfl,
            .inr ⟨y,.Err q,W2,heap2,k2,hy,child,trace plan,rfl⟩⟩,?_⟩
          refine ⟨⟨W2, heap2, next, idx, some q, k2, ps2, rfl, by omega, hS1.trans hS2,
            hI1, readsAll_mono hS2.stp.pre hrs, fun x hx => ?_,
            fun h => (nomatch h), fun p hp => ?_, by omega,
            rdSound_imp (fun J ρ h => sq_mono (by omega) h) (rdSound_mono hext hS2.stp.pre hrs hsd),
            fun h => (nomatch h)⟩, ?_⟩
          · obtain ⟨J, hJ, hJI⟩ := hsnd x hx
            exact ⟨J, gv_instanceRep_ext hext hJ, hJI⟩
          · cases hp
            exact ⟨_, hpσ, ⟨I, hyS, l, e, he, rfl⟩, hu⟩
          · show (if (some q).isSome = true then 0 else states.val.length + 1 - k2.val) <
              (if (none : Option eval.outcome.Place).isSome = true then 0
              else states.val.length + 1 - k.val)
            simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hke : k.val = states.val.length := by
          have : ¬ k.val < states.val.length := by simpa using hlt
          omega
        refine ⟨fun _ => ⟨W1,heap1,next,idx,none,k,rfl,.inl ⟨.inr hlt,rfl⟩⟩,?_⟩
        refine ⟨W1, heap1, next, none, ps1, rfl, hS1, hrs, hsnd, fun _ I J hsI hJ => ?_,
          fun p hp => (nomatch hp), hnl, by rw [← hke]; exact hsd,
          fun h => (by rw [← hke]; exact hcp h)⟩
        obtain ⟨x, hx, hxI⟩ := hsI
        obtain ⟨k', hk'⟩ := List.getElem?_of_mem hx
        exact hcmp rfl k' x I J (by rw [hke]; exact (List.getElem?_eq_some_iff.mp hk').1) hk' hxI hJ
  · exact ⟨W0, heap0, alloc.vec.Vec.new _, index, none, 0#usize, ps0, rfl, by simp,
      WS.refl hw0 h0 hcs0, indexOk_new hix hwix, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun _ k' x I J hk => by simp at hk, fun p hp => (nomatch hp),
      by simp, rdSound_nil, fun _ J ρ h => absurd h sq_zero⟩

/-- **`World::app_step` in the walk** (`app_step_spec` in the ledger). -/
theorem app_step_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap x.«instance».val I)
    (hsr : ReadsAll ps states.val)
    {n : Usize} (hn : n.val < nameLimit) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I → AppCover U w T I n.val) :
    eval.query.world.World.app_step W heap states n ⦃ q =>
      (P.queryRoom A N ≤ roomCap → KeyAppRun AppRun MergeRun W heap states n q) ∧
      WalkPostL nodes P A N U heapB w wid T rs W heap ps
        (fun heap' ps' (next : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (fun J => ∃ I, StateOf nodes heap states.val I ∧ AppOf w I n.val J)
            next.val ∧ next.val.length ≤ heap'.cells.val.length ∧
            RdSound nodes heap' ps' next.val (SQ nodes heap ps states.val (AppP w n.val) states.val.length) ∧
            RdComplete nodes heap' ps' next.val
              (SQ nodes heap ps states.val (AppP w n.val) states.val.length))
        (fun σ => ∃ I, StateOf nodes heap states.val I ∧ ∃ l e,
          w.ctx.evidence.application I.definition n.val = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) q ⦄ := by
  unfold eval.query.world.World.app_step
  step with (with_call new_spec) as ⟨index, fresh, hix, hwix⟩
  refine spec_bind (app_step_loop_W E h64 hf hwe hc hw hcs h hst hsr hn hroom hU hix hwix) ?_
  rintro _ ⟨path, W', heap', next, need, ps', rfl, hS, hrs, hsnd, hcmp, hneed, hnl, hsd, hcp⟩
  cases need with
  | none =>
    show (ok (core.result.Result.Ok next, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨fun plan => ⟨index,next,none,fresh,path plan,rfl⟩,?_⟩
    refine ⟨ps', hS, fun r hr => ?_, fun e he => (by cases he)⟩
    injection hr with hr
    subst hr
    refine ⟨⟨hrs, hsnd, fun J ⟨I, hI, hJ⟩ => hcmp rfl I J hI hJ⟩, hnl, hsd, hcp rfl⟩
  | some q =>
    show (ok (core.result.Result.Err q, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨fun plan => ⟨index,next,some q,fresh,path plan,rfl⟩,?_⟩
    refine ⟨ps', hS, fun r hr => (by cases hr), fun e he => ?_⟩
    injection he with he
    subst he
    exact hneed _ rfl

end Ledger

end Lemma.Link.QueryWorld
