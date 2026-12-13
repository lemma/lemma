module
public import Proofs.Query.RoomLedgerWalkApp

/-! The room of the walks, route B, layer 5 (rd-run-18): the rows a walk goes through (`row_step`)
in the ledger. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- The invariant of the loop of `row_step` in the ledger. -/
abbrev RowStepInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (l : Nat) (j : Usize) (wild : Bool)
    (lists : eval.query.table.IdSet)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.2.val ≤ states.length ∧
    WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.1 q.2.1 ps' ∧
    ReadsOk ps' q.2.2.1 ∧ IndexOk q.2.2.2.1.val q.2.2.2.2.1 ∧ ReadsAll ps' q.2.2.2.1.val ∧
    (∀ x ∈ q.2.2.2.1.val, ∃ J, InstanceRep nodes q.2.1 x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ RowStepOf w I l j wild J) ∧
    (∀ k' x I J, k' < q.2.2.2.2.2.val → states[k']? = some x →
      InstanceRep nodes heap0 x.«instance».val I → RowStepOf w I l j wild J →
      ∃ z ∈ q.2.2.2.1.val, InstanceRep nodes q.2.1 z.«instance».val J) ∧
    q.2.2.2.1.val.length ≤ q.2.1.cells.val.length ∧
    (∀ ρ, Holds ps' q.2.2.1 ρ ↔ Holds ps0 lists ρ ∨
      SQ nodes heap0 ps0 states (ListP w l) q.2.2.2.2.2.val J0 ρ) ∧
    RdSound nodes q.2.1 ps' q.2.2.2.1.val (SQ nodes heap0 ps0 states (RowP w l j wild) q.2.2.2.2.2.val) ∧
    RdComplete nodes q.2.1 ps' q.2.2.2.1.val
      (SQ nodes heap0 ps0 states (RowP w l j wild) q.2.2.2.2.2.val)

/-- What `row_step` gives in the ledger. -/
def RowStepPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (l : Nat) (j : Usize) (wild : Bool)
    (lists : eval.query.table.IdSet)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    ReadsOk ps' q.2.2.2 ∧
    (∀ r, q.1 = .Ok r →
      Covers nodes q.2.2.1 ps' (fun J => ∃ I, StateOf nodes heap0 states I ∧
        RowStepOf w I l j wild J) r.val ∧ r.val.length ≤ q.2.2.1.cells.val.length ∧
      (∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps0 lists ρ ∨
        SQ nodes heap0 ps0 states (ListP w l) states.length J0 ρ) ∧
      RdSound nodes q.2.2.1 ps' r.val (SQ nodes heap0 ps0 states (RowP w l j wild) states.length) ∧
      RdComplete nodes q.2.2.1 ps' r.val
        (SQ nodes heap0 ps0 states (RowP w l j wild) states.length)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ RowDem w I l σ) ∧ Unfin q.2.1 ps' σ)

/-- **`World::row_step` in the walk** (`row_step_spec` in the ledger): the rows `[label l, position j]` of every state (when `wild` and `j ≥ 1`
also at the position `0`), merged; or the list or an element of it of a state, when its record is not
known. -/
theorem row_step_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap x.«instance».val I)
    (hsr : ReadsAll ps states.val)
    {l : Usize} (hl : l.val < nameLimit) (j : Usize) (wild : Bool)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I → RowsCover U w T I l.val)
    (hAI : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I →
      ∃ κ rs, AInstanceAt w κ I rs) :
    eval.query.world.World.row_step W heap states l j wild lists ⦃ q =>
      (P.queryRoom A N ≤ roomCap → KeyRowRun RowRun MergeRun ListRun W heap states l j wild lists q) ∧
      RowStepPostL nodes P A N U heapB w wid T rs W heap ps states.val l.val j wild lists q ⦄ := by
  have hmax : states.val.length ≤ Usize.max := states.property
  unfold eval.query.world.World.row_step
  step with (with_call new_spec) as ⟨index, fresh, hix, hwix⟩
  unfold eval.query.world.World.row_step_loop
  refine spec_mono (plannedHistory (P.queryRoom A N ≤ roomCap)
    (work := KeyRowWork RowRun MergeRun ListRun states l j wild)
    (post := RowStepPostL nodes P A N U heapB w wid T rs W heap ps states.val l.val j wild lists)
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize =>
      states.val.length + 1 - q.2.2.2.2.2.val)
    (inv := RowStepInvL nodes P A N U heapB w wid T rs W heap ps states.val l.val j wild lists) (body := _) (start := _) (step := ?_) (init := ?_))
    (fun _ run => ⟨fun plan => ⟨index,fresh,run.1 plan⟩,run.2⟩)
  · rintro ⟨W1, heap1, lists1, next, idx, k⟩ ⟨ps1, hk, hS1, hls1, hI1, hrs, hsnd, hcmp, hnl,
      hLs, hsd, hcp⟩
    dsimp only at hk hS1 hls1 hI1 hrs hsnd hcmp hnl hLs hsd hcp ⊢
    unfold eval.query.world.World.row_step_loop.body
    by_cases hlt : k < Slice.len states
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < states.val.length := by simpa using hlt
      obtain ⟨y, hy⟩ : ∃ y, states.val[k.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_ok hy, bind_ok]
      have hym := List.mem_of_getElem? hy
      obtain ⟨I, hI⟩ := hst y hym
      have hyS : StateOf nodes heap states.val I := ⟨y, hym, hI⟩
      have hc1 : WCtx nodes W1.ctx w := hS1.stp.ctx ▸ hc
      have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
        rw [hS1.stp.ctx]; exact gv_requestRep_ext hS1.stp.ext hreq
      have hI1' := gv_instanceRep_ext hS1.stp.ext hI
      have hUI := hU y hym I hI
      step with (with_call (list_read_W hf hwe hc1 hreq1 hS1.stp.wf hS1.small hS1.wl hI1'
        (readsOk_mono hS1.stp.pre (hsr y hym)) hl hls1 hroom hUI)) as ⟨W2, heap2, lists2, listCall, ps2, hS2,
          hls2, o2, hRP2, xs2, xs2', hxs2, hxs2', hn2, hsm2⟩
      have hL2 : ∀ ρ, Holds ps2 lists2 ρ ↔ Holds ps lists ρ ∨
          SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ := fun ρ => by
        have a1 := list_rd (w := w) (hS1.stp.pre.trans hS2.stp.pre) (hsr y hym) hRP2 hxs2 hxs2' hn2
          hsm2 ρ
        have a2 : Holds ps2 lists1 ρ ↔ Holds ps1 lists1 ρ := holds_iff hS2.stp.pre hls1
        have a3 := hLs ρ
        have a4 : SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ ↔
            SQ nodes heap ps states.val (ListP w l.val) k.val J0 ρ ∨
              ListRd w I l.val (Holds ps y.reads) ρ := sq_succ hy hI
        rw [a1, a2, a3, a4, or_assoc]
      have hc2 : WCtx nodes W2.ctx w := hS2.stp.ctx ▸ hc1
      have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req := by
        rw [hS2.stp.ctx]; exact gv_requestRep_ext hS2.stp.ext hreq1
      have hI2' := gv_instanceRep_ext hS2.stp.ext hI1'
      step with (with_call (row_children_W E h64 hf hwe hc2 hreq2 hS2.stp.wf hS2.small hS2.wl hI2'
        (readsOk_mono (hS1.stp.pre.trans hS2.stp.pre) (hsr y hym)) hl (some j) hroom hUI (hAI y hym I hI))) as
        ⟨r1, W3, heap3, child3, run3, hpost3⟩
      obtain ⟨ps3, hS3, hok3, herr3⟩ := hpost3
      dsimp only at hS3 hok3 herr3
      have hS13 := (hS1.trans hS2).trans hS3
      have hext13 : HeapExtends heap1 heap3 := heapExtends_trans hS2.stp.ext hS3.stp.ext
      have hC3 := wl_cells_places hf hS3.wl hS3.stp.wf
      have hnl3 : next.val.length ≤ heap3.cells.val.length := hnl.trans hext13.1.length_le
      have paidList (plan : P.queryRoom A N ≤ roomCap) :
          ListRun W1 heap1 y l lists1 W2 heap2 lists2 :=
        ⟨listCall,(walkCounts plan hf hS2.wl hS2.stp.wf).1,ps2,(walkCounts plan hf hS2.wl hS2.stp.wf).2,hls2⟩
      cases r1 with
      | Err q =>
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        obtain ⟨σ, hpσ, hD, hu⟩ := herr3 q rfl
        refine ⟨fun plan => .inr ⟨y,W2,heap2,lists2,.Err q,W3,heap3,hy,paidList plan,child3,
          run3 plan,rfl⟩,?_⟩
        refine ⟨ps3, hS13, readsOk_mono hS3.stp.pre hls2, fun r hr => (by cases hr),
          fun e he => ?_⟩
        injection he with he
        subst he
        exact ⟨σ, hpσ, ⟨I, hyS, hD⟩, hu⟩
      | Ok val =>
        rw [branch_ok', bind_ok]
        obtain ⟨hcov, hcl, hq1, hq2, -⟩ := hok3 val rfl
        obtain ⟨hcS, hcC⟩ := row_rd (s := y) (hS1.stp.pre.trans hS2.stp.pre) (hsr y hym) hcov hq1 hq2
        have hsd3 := rdSound_mono hext13 (hS2.stp.pre.trans hS3.stp.pre) hrs hsd
        have hcp3 := rdComplete_mono hext13 (hS2.stp.pre.trans hS3.stp.pre) hcp
        have hsnd3 : ∀ x ∈ next.val, ∃ J, InstanceRep nodes heap3 x.«instance».val J ∧
            ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j wild J := by
          intro x hx
          obtain ⟨J, hJ, hJI⟩ := hsnd x hx
          exact ⟨J, gv_instanceRep_ext hext13 hJ, hJI⟩
        step with (with_call (merge_cover_spec next idx val hI1 (readsAll_mono (hS2.stp.pre.trans hS3.stp.pre) hrs)
          hsnd3 hcov (by omega))) as ⟨next1, idx1, merge1, hI4, hrs4, hsn4, hkeep4, hcmp4, hlen4, hrdi4,
            hins4⟩
        have paidMerge (plan : P.queryRoom A N ≤ roomCap) : MergeRun next idx val next1 idx1 := by
          obtain ⟨cells,places⟩ := walkCounts plan hf hS3.wl hS3.stp.wf
          exact ⟨merge1,hlen4.trans cells,ps3,places,hI1,
            readsAll_mono (hS2.stp.pre.trans hS3.stp.pre) hrs,hcov.1⟩
        have hS4m := rdSound_merge hrdi4 hins4 hsd3 hcS
        have hC4m := rdComplete_merge hrdi4 hcp3 hcC
        have hL3 : ∀ ρ, Holds ps3 lists2 ρ ↔ Holds ps lists ρ ∨
            SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ := fun ρ => by
          rw [holds_iff hS3.stp.pre hls2]; exact hL2 ρ
        have hsn4' : ∀ x ∈ next1.val, ∃ J, InstanceRep nodes heap3 x.«instance».val J ∧
            ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j wild J := by
          intro x hx
          obtain ⟨J, hJ, hJ'⟩ := hsn4 x hx
          rcases hJ' with hJ' | hJ'
          · exact ⟨J, hJ, hJ'⟩
          · exact ⟨J, hJ, I, hyS, Or.inl hJ'⟩
        have hcmpOld : ∀ k' x I' J, k' < k.val → states.val[k']? = some x →
            InstanceRep nodes heap x.«instance».val I' → RowStepOf w I' l.val j wild J →
            ∃ z ∈ next1.val, InstanceRep nodes heap3 z.«instance».val J := by
          intro k' x I' J hk' hx hxI hJ
          obtain ⟨z, hz, hzJ⟩ := hcmp k' x I' J hk' hx hxI hJ
          obtain ⟨y', hy', e⟩ := hkeep4 z hz
          exact ⟨y', hy', e ▸ gv_instanceRep_ext hext13 hzJ⟩
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        by_cases hwj : wild = true ∧ 1 ≤ j.val
        · obtain ⟨rfl, hj1⟩ := hwj
          have hj : (j >= 1#usize) = True := by simp; scalar_tac
          simp only [hj, ↓reduceIte]
          have hc3 : WCtx nodes W3.ctx w := hS3.stp.ctx ▸ hc2
          have hreq3 : RequestRep heap3 W3.ctx.request w.ctx.req := by
            rw [hS3.stp.ctx]; exact gv_requestRep_ext hS3.stp.ext hreq2
          have hI3' := gv_instanceRep_ext hS3.stp.ext hI2'
          step with (with_call (row_children_W E h64 hf hwe hc3 hreq3 hS3.stp.wf hS3.small hS3.wl hI3'
            (readsOk_mono ((hS1.stp.pre.trans hS2.stp.pre).trans hS3.stp.pre) (hsr y hym)) hl
            (some 0#usize) hroom hUI (hAI y hym I hI))) as ⟨r5, W4, heap4, child4, run4, hpost4⟩
          obtain ⟨ps4, hS4, hok4, herr4⟩ := hpost4
          dsimp only at hS4 hok4 herr4
          have hS14 := hS13.trans hS4
          have hC4 := wl_cells_places hf hS4.wl hS4.stp.wf
          have hext34 : HeapExtends heap3 heap4 := hS4.stp.ext
          cases r5 with
          | Err q =>
            rw [branch_err', bind_ok]
            simp only [from_residual_err', bind_ok, spec_ok]
            obtain ⟨σ, hpσ, hD, hu⟩ := herr4 q rfl
            refine ⟨fun plan => .inr ⟨y,W2,heap2,lists2,.Ok val,W3,heap3,hy,paidList plan,child3,
              run3 plan,next1,idx1,paidMerge plan,.inr ⟨⟨rfl,hj1⟩,.Err q,W4,heap4,child4,
                run4 plan,rfl⟩⟩,?_⟩
            refine ⟨ps4, hS14, readsOk_mono (hS3.stp.pre.trans hS4.stp.pre) hls2,
              fun r hr => (by cases hr), fun e he => ?_⟩
            injection he with he
            subst he
            exact ⟨σ, hpσ, ⟨I, hyS, hD⟩, hu⟩
          | Ok val1 =>
            rw [branch_ok', bind_ok]
            obtain ⟨hcov1, hcl1, hq1', hq2', -⟩ := hok4 val1 rfl
            obtain ⟨hcS', hcC'⟩ := row_rd (s := y)
              ((hS1.stp.pre.trans hS2.stp.pre).trans hS3.stp.pre) (hsr y hym) hcov1 hq1' hq2'
            have hsn4e : ∀ x ∈ next1.val, ∃ J, InstanceRep nodes heap4 x.«instance».val J ∧
                ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j true J := by
              intro x hx
              obtain ⟨J, hJ, hJI⟩ := hsn4' x hx
              exact ⟨J, gv_instanceRep_ext hext34 hJ, hJI⟩
            have hlen4' : next1.val.length ≤ heap4.cells.val.length :=
              hlen4.trans hext34.1.length_le
            step with (with_call (merge_cover_spec next1 idx1 val1 hI4 (readsAll_mono hS4.stp.pre hrs4)
              hsn4e hcov1 (by omega))) as ⟨next2, idx2, merge2, hI6, hrs6, hsn6, hkeep6, hcmp6, hlen6,
                hrdi6, hins6⟩
            have hS6m := rdSound_merge hrdi6 hins6
              (rdSound_mono hext34 hS4.stp.pre hrs4 hS4m) hcS'
            have hC6m := rdComplete_merge hrdi6 (rdComplete_mono hext34 hS4.stp.pre hC4m) hcC'
            rw [hk1, bind_ok, spec_ok]
            refine ⟨fun plan => .inr ⟨y,W2,heap2,lists2,.Ok val,W3,heap3,hy,paidList plan,child3,
              run3 plan,next1,idx1,paidMerge plan,.inr ⟨⟨rfl,hj1⟩,.Ok val1,W4,heap4,child4,
                run4 plan,next2,idx2,k1,⟨merge2,hlen6.trans (walkCounts plan hf hS4.wl hS4.stp.wf).1,
                  ps4,(walkCounts plan hf hS4.wl hS4.stp.wf).2,hI4,readsAll_mono hS4.stp.pre hrs4,
                  hcov1.1⟩,rfl⟩⟩,?_⟩
            refine ⟨⟨ps4, show k1.val ≤ states.val.length by omega, hS14,
              readsOk_mono (hS3.stp.pre.trans hS4.stp.pre) hls2, hI6, hrs6, fun x hx => ?_,
              fun k' x I' J hk' hx hxI hJ => ?_, hlen6, fun ρ => ?_,
              rdSound_imp (fun J ρ h => ?_) hS6m, rdComplete_imp (fun J ρ h => ?_) hC6m⟩,
              show states.val.length + 1 - k1.val < states.val.length + 1 - k.val by omega⟩
            · obtain ⟨J, hJ, hJ'⟩ := hsn6 x hx
              rcases hJ' with hJ' | hJ'
              · exact ⟨J, hJ, hJ'⟩
              · exact ⟨J, hJ, I, hyS, Or.inr ⟨rfl, hj1, hJ'⟩⟩
            · change k' < k1.val at hk'
              by_cases hkk : k' < k.val
              · obtain ⟨z, hz, hzJ⟩ := hcmpOld k' x I' J hkk hx hxI hJ
                obtain ⟨y', hy', e⟩ := hkeep6 z hz
                exact ⟨y', hy', e ▸ gv_instanceRep_ext hext34 hzJ⟩
              · have : k' = k.val := by omega
                subst this
                rw [hy] at hx
                cases hx
                have hII := Lists.instanceFun hI _ hxI
                subst hII
                rcases hJ with hJ | ⟨-, -, hJ⟩
                · obtain ⟨z, hz, hzJ⟩ := hcmp4 J hJ
                  obtain ⟨y', hy', e⟩ := hkeep6 z hz
                  exact ⟨y', hy', e ▸ gv_instanceRep_ext hext34 hzJ⟩
                · exact hcmp6 J hJ
            · rw [hk1', holds_iff hS4.stp.pre (readsOk_mono hS3.stp.pre hls2)]
              exact hL3 ρ
            · rw [hk1', sq_succ hy hI]
              rcases h with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨rfl, hj1, h⟩)
            · rw [hk1', sq_succ hy hI] at h
              rcases h with h | h | ⟨-, -, h⟩
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
        · have hrest : ∀ J, ¬ (wild = true ∧ 1 ≤ j.val ∧ RowOf w I l.val (some 0#usize) J) :=
            fun J hJ => hwj ⟨hJ.1, hJ.2.1⟩
          have hj' : wild = true → ¬ (j >= 1#usize) := fun hw' h' => hwj ⟨hw', by scalar_tac⟩
          by_cases hw' : wild = true
          all_goals (first
            | rw [ite_eq_left hw', ite_eq_right (hj' hw')]
            | rw [ite_eq_right hw'])
          all_goals
            rw [hk1, bind_ok, spec_ok]
            refine ⟨fun plan => .inr ⟨y,W2,heap2,lists2,.Ok val,W3,heap3,hy,paidList plan,child3,
              run3 plan,next1,idx1,paidMerge plan,.inl ⟨hwj,k1,rfl⟩⟩,?_⟩
            refine ⟨⟨ps3, show k1.val ≤ states.val.length by omega, hS13,
              readsOk_mono hS3.stp.pre hls2, hI4, hrs4, hsn4', fun k' x I' J hk' hx hxI hJ => ?_,
              hlen4, fun ρ => by rw [hk1']; exact hL3 ρ,
              rdSound_imp (fun J ρ h => ?_) hS4m, rdComplete_imp (fun J ρ h => ?_) hC4m⟩,
              show states.val.length + 1 - k1.val < states.val.length + 1 - k.val by omega⟩
            rotate_left
            · rw [hk1', sq_succ hy hI]
              rcases h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rw [hk1', sq_succ hy hI] at h
              rcases h with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd ⟨h.1, h.2.1⟩ hwj
            change k' < k1.val at hk'
            by_cases hkk : k' < k.val
            · exact hcmpOld k' x I' J hkk hx hxI hJ
            · have : k' = k.val := by omega
              subst this
              rw [hy] at hx
              cases hx
              have hII := Lists.instanceFun hI _ hxI
              subst hII
              rcases hJ with hJ | hJ
              · exact hcmp4 J hJ
              · exact absurd hJ (hrest J)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = states.val.length := by
        have : ¬ k.val < states.val.length := by simpa using hlt
        omega
      refine ⟨fun _ => .inl ⟨hlt,rfl⟩,?_⟩
      refine ⟨ps1, hS1, hls1, fun r hr => ?_, fun e he => (by cases he)⟩
      injection hr with hr
      subst hr
      refine ⟨⟨hrs, hsnd, fun J ⟨I', ⟨x, hx, hxI⟩, hJ⟩ => ?_⟩, hnl, by rw [← hke]; exact hLs,
        by rw [← hke]; exact hsd, by rw [← hke]; exact hcp⟩
      obtain ⟨k', hk'⟩ := List.getElem?_of_mem hx
      exact hcmp k' x I' J (by rw [hke]; exact (List.getElem?_eq_some_iff.mp hk').1) hk' hxI hJ
  · exact ⟨ps, by simp, WS.refl hw h hcs, hls, indexOk_new hix hwix, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun k' x I J hk => by simp at hk, by simp,
      fun ρ => by simp [sq_zero], rdSound_nil, fun J ρ h => absurd h sq_zero⟩

end Ledger

end Lemma.Link.QueryWorld
