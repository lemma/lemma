module
public import Proofs.Query.RoomLedgerElem
public import Proofs.Query.KeyBuffers
public import Proofs.Query.RustWorldRulesKey

/-! The loops of unique and index visit every key position. Across all
forcing thunks one list of key frames pays only new physical cells.
The remaining capacity includes every frame still absent from the heap.
Recall, id insertion and suspension preserve the same account. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Machine.GlobalBytes (KeyFrames keyPlaceWrite)

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

/-! ## The count -/

/-- The places of the key of an instance (none when it has no key places). -/
def kLen (w : World) (J : Instance) : Nat := ((keyPlaces w.ctx.prog J).getD []).length

/-- Raw key positions visited for one element, including intern hits.
The heap ledger charges the change in cell count at each position. -/
noncomputable def keyCount (w : World) (t : Thunk) : Nat :=
  ∑ᶠ J ∈ {J : Instance | ForceOut w t (.val (.inst J))}, kLen w J

/-- `keyCount` by a list of the instances, each once. -/
theorem keyCount_eq {w : World} {t : Thunk} {Js : List Instance} (hJ : Js.Nodup)
    (hm : ∀ J, J ∈ Js ↔ ForceOut w t (.val (.inst J))) :
    keyCount w t = (Js.map (kLen w)).sum := by
  unfold keyCount
  have e : {J : Instance | ForceOut w t (.val (.inst J))} = ((Js.toFinset : Finset Instance) : Set Instance) := by
    ext J
    simp [hm]
  rw [e, finsum_mem_coe_finset, List.sum_toFinset _ hJ]

/-- A list related one to one to a list with no repeats has no repeats. -/
theorem nodup_of_forall₂ {α β : Type} {R : α → β → Prop} (hinj : ∀ a a' b, R a b → R a' b → a = a')
    {l1 : List α} {l2 : List β} (h : List.Forall₂ R l1 l2) (hn : l1.Nodup) : l2.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons a b l1 l2 hab _ ih =>
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun hb => ?_, ih hn.2⟩
    obtain ⟨a', ha', hr⟩ := forall₂_mem_right ‹List.Forall₂ R l1 l2› hb
    exact hn.1 (hinj a a' b hab hr ▸ ha')

variable {nodes : List ir.program.Node}

/-- The instances of the parts of a rep are distinct. -/
theorem repRep_insts_nodup {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {r : eval.query.table.Rep} {B : ARep} (h : RepRep nodes heap r B) : B.parts.insts.Nodup := by
  have hinj : ∀ (a a' : Nat) (j : Instance), ValueRep nodes heap a (.inst j) →
      ValueRep nodes heap a' (.inst j) → a = a' :=
    fun a a' j h1 h2 => (wfHeap_iff.mp hw).2.1.value _ _ _ h1 h2
  have hp : ∀ {p : eval.query.table.Parts} {q : AParts}, PartsRep nodes heap p q → q.insts.Nodup := by
    intro p q hp
    obtain ⟨-, ⟨is, his, hf⟩, -⟩ := hp
    exact nodup_of_forall₂ hinj hf his.2.1
  cases r with
  | Top p => cases B with
    | top q => exact hp h
    | single _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Single v => cases B with
    | single _ => simp [ARep.parts, AParts.empty]
    | top _ => exact absurd h (by simp [RepRep])
    | plain _ _ => exact absurd h (by simp [RepRep])
  | Plain f p => cases B with
    | plain _ q => exact hp h.2
    | top _ => exact absurd h (by simp [RepRep])
    | single _ => exact absurd h (by simp [RepRep])

/-- The elements of a record are distinct. -/
theorem recordRep_elems_nodup {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {ps : List Place}
    {r : eval.query.table.Record} {a : ARec} (h : RecordRep nodes heap ps r a) : a.elems.Nodup := by
  obtain ⟨-, ⟨ts, hts, hf⟩, -⟩ := h
  exact nodup_of_forall₂ (R := fun i t => ThunkRep nodes heap i t)
    (fun i i' t h1 h2 => (wfHeap_iff.mp hw).2.1.thunk _ _ _ h1 h2) hf hts.2.1

variable {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## `forced_insts` -/

/-- **`World::forced_insts` in the ledger** (`forced_insts_walk` with `rep_L`): the instances the
element may force to, exactly and each once, and the place forcing it reads; no cell of its own. -/
theorem forced_insts_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hU : ∀ x Ψ, τ = .pending x Ψ → (⟨Ψ, x⟩ : Place) ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.forced_insts W heap t ⦃ q =>
      (P.queryRoom A N ≤ roomCap → ∀ C, BufferFunding C → InstanceWork C W heap t q) ∧
      CellsSmall q.2.2 ∧ ∃ ps',
      ReadSlots nodes W.ctx w wid T (fun q => pendingPlace τ = some q) ps ps' ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ fs, q.1 = .Ok fs → ForcedOk nodes w q.2.2 τ fs.val ∧
        ∃ Js : List Instance, List.Forall₂ (fun x J => InstanceRep nodes q.2.2 x.1.val J) fs.val Js ∧
          Js.Nodup ∧ ∀ J, J ∈ Js ↔ ForceOut w τ (.val (.inst J))) ∧
      (∀ e, q.1 = .Err e → ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ∧
      (∀ fs, q.1 = .Ok fs → ∀ x Ψ, τ = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2 ps' ⟨Ψ, x⟩ a) ⦄ := by
  have hL := wl_load h hw hf
  unfold wlR at hL
  unfold eval.query.world.World.forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, x = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      obtain ⟨j', rfl, hjr'⟩ := hjr
      dsimp only
      obtain ⟨out, ho, hov⟩ := vpush_ok (alloc.vec.Vec.new (Usize × Option eval.outcome.Place))
        (j', none) (by simp; omega)
      rw [ho, bind_ok, spec_ok]
      refine ⟨fun _ _ fund => .ready hc hj ho (fund.vec (by rw [hov]; simp) (by decide)),
        hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, fun fs hfs => ?_, fun e he => (by cases he),
        fun _ _ _ _ hτ => by cases hτ⟩
      injection hfs with hfs
      subst hfs
      rw [hov]
      refine ⟨⟨fun y hy => ?_, fun J hJ => ?_, fun y hy p hp => ?_, ?_, fun _ _ _ => rfl⟩,
        [I], by simpa using hjr', List.nodup_singleton _, fun J => ?_⟩
      · simp at hy
        subst hy
        exact ⟨I, hjr', .ready⟩
      · cases hJ
        exact ⟨(j', none), by simp, hjr'⟩
      · simp at hy
        subst hy
        cases hp
      · have := (List.getElem?_eq_some_iff.mp (by cases hjr'; assumption)).1
        simp
        omega
      · simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact .ready
        · intro hJ; cases hJ; rfl
    · rw [instance_of_value_none hv (fun I e => hx ⟨I, e⟩), bind_ok, spec_ok]
      refine ⟨fun _ _ fund => .none hc (instance_of_value_none hv (fun I e => hx ⟨I,e⟩))
          (fund.vec (by decide) (by decide)),
        hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, fun fs hfs => ?_, fun e he => (by cases he),
        fun _ _ _ _ hτ => by cases hτ⟩
      injection hfs with hfs
      subst hfs
      refine ⟨⟨fun y hy => by simp at hy, fun J hJ => ?_, fun y hy => by simp at hy, by simp,
        fun y hy => by simp at hy⟩, [], by simp, List.nodup_nil, fun J => ?_⟩
      · cases hJ
        exact absurd ⟨J, rfl⟩ hx
      · simp only [List.not_mem_nil, false_iff]
        intro hJ
        cases hJ
        exact hx ⟨J, rfl⟩
  | @pending _ e f x Φ hc hex hf' =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf', hex⟩
    step with with_call (rep_source_L E h64 hf hwe hw hcs h hp (hU x Φ rfl) hroom) as
      ⟨r, W1, heap1,repCall,source, hcs1, ps1, recalled, hst, hmem, hl, hok, herr, _⟩
    have growth := recalled.readSlots (S := fun q => pendingPlace (.pending x Φ) = some q) rfl
      hst.ctx hst.wf hl.rep hl.choose_spec.fams
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      obtain ⟨rfl, hu⟩ := herr q rfl
      refine ⟨fun _ _ fund => .miss hc repCall (fund.vec (by decide) (by decide)),
        hcs1, ps1, growth, hst, hl, fun fs hfs => ?_, fun e' he' => ?_, fun fs hfs => by cases hfs⟩
      · cases hfs
      · injection he' with he'
        subst he'
        exact ⟨x, Φ, rfl, heapExtends_place hst.1.ext hp, hu⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, hfin⟩ := hok val rfl
      have har : ARec.Rep w ⟨Φ, x⟩ a := finRec_exact hst.1.rep hfin
      step with with_call (insts_of_spec hra) as ⟨js,instCall, hjs, hjsl⟩
      refine spec_bind (with_call (forced_loop_spec W1 f e js)) ?_
      rintro _ ⟨loopCall,out, rfl, hov⟩
      simp only [tup]
      have hnd : a.rep.parts.insts.Nodup := repRep_insts_nodup hst.1.wf hra
      refine (spec_ok _).mpr ⟨fun plan B fund => by
        obtain ⟨rc,call,eq,child⟩ := source val rfl
        have cap := hjsl.trans (givenCounts hf hl hst.wf plan).1
        exact .hit hc ⟨repCall,rc,call,eq,fund.copy (child plan)⟩ instCall
          (fund.vec cap (by decide)) loopCall hov
          (fund.vec (by rw [hov,List.length_map]; exact cap) (by decide)),
        hcs1, ps1, growth, hst, hl, fun fs hfs => ?_, fun e he => (by cases he),
        fun _ _ x' Ψ' hτ => by cases hτ; exact ⟨a, hfin⟩⟩
      injection hfs with hfs
      subst hfs
      dsimp only
      rw [hov]
      have hpr1 : PlaceRep nodes heap1 { frame := f, expr := e } ⟨Φ, x⟩ :=
        heapExtends_place hst.1.ext hp
      have hfo : ∀ J, J ∈ a.rep.parts.insts ↔ ForceOut w (.pending x Φ) (.val (.inst J)) := by
        intro J
        constructor
        · intro hJ; exact .pending ((har.insts J).mpr hJ)
        · intro hJ; cases hJ with
          | pending hm => exact (har.insts J).mp hm
      refine ⟨⟨fun y hy => ?_, fun J hJ => ?_, fun y hy p hp' => ?_, ?_, fun y hy hn => ?_⟩,
        a.rep.parts.insts, ?_, hnd, hfo⟩
      rotate_right 2
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        cases hn
      · rw [List.forall₂_map_left_iff]
        exact hjs
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hj
        have hkl : k < js.val.length := (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨j1, J, hj1, hJ, hrel⟩ := forall₂_getElem?_both hjs hkl
        rw [hk] at hj1
        cases hj1
        exact ⟨J, hrel, (hfo J).mp (List.mem_of_getElem? hJ)⟩
      · have hmem' := (hfo J).mpr hJ
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem'
        have hkl : k < js.val.length := by
          rw [hjs.length_eq]; exact (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨j1, J1, hj1, hJ1, hrel⟩ := forall₂_getElem?_both hjs hkl
        rw [hk] at hJ1
        cases hJ1
        exact ⟨(j1, _), List.mem_map.mpr ⟨j1, List.mem_of_getElem? hj1, rfl⟩, hrel⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
        cases hp'
        exact ⟨x, Φ, rfl, hpr1⟩
      · rw [List.length_map]
        exact hjsl

/-! ## The loops of `key_reads` -/

/-- A sum over a prefix is at most the sum over the list. -/
theorem sum_take_le {α : Type} (f : α → Nat) (l : List α) (k : Nat) :
    ((l.take k).map f).sum ≤ (l.map f).sum := by
  have e := congrArg (fun l' => (l'.map f).sum) (List.take_append_drop k l)
  simp only [List.map_append, List.sum_append] at e
  omega

/-- A new key cell consumes one previously absent frame. On an intern
hit the physical delta is zero, even across distinct forcing thunks. -/
theorem key_fresh {heap heap' : eval.heap.Heap} {X : List SObj} {u cap : Nat}
    (ext : HeapExtends heap heap') (growth : Grow nodes X 0 heap heap') (paid : u + unheld nodes heap X ≤ cap) :
    u + (heap'.cells.val.length - heap.cells.val.length) + unheld nodes heap' X ≤ cap := by
  have := held_mono (nodes := nodes) ext X
  have := held_le nodes heap' X
  unfold Grow at growth
  unfold unheld at *
  omega

/-- The raw index is bounded by the translated key length. Only the change
in heap length is added to the open run. -/
theorem key_inner_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) {ctx : eval.context.Ctx}
    (hc : WCtx nodes ctx w) (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hctx : W.ctx = ctx) (hw : WfHeap nodes heap)
    {π : Place} {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    (hcs : CellsSmall heap)
    (fs : alloc.vec.Vec (Usize × Option eval.outcome.Place)) (j : Usize)
    {x : Usize × Option eval.outcome.Place} (hj : fs.val[j.val]? = some x) {J : Instance}
    (hJ : InstanceRep nodes heap x.1.val J) {kps : List Place}
    (hk : keyPlaces w.ctx.prog J = some kps) (n : Usize) (hn : n.val = kps.length)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    {X : List SObj} {cap : Nat} (paid : u + unheld nodes heap X ≤ cap) (fit : cap ≤ U.dr π)
    (hUk : ∀ σ ∈ kps, σ ∈ U.places ∧ SObj.frame σ.frame ∈ X)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_reads_loop0_loop0 W heap reads ctx.program ctx.annotations
      ctx.tables ctx.request fs j n 0#usize ⦃ s => ∃ W' heap' reads', s = sdone W' heap' reads' ∧
        (P.queryRoom A N ≤ roomCap → KeyFrames ctx heap x.1 n.val heap') ∧
        CellsSmall heap' ∧ ∃ ps', ReadSlots nodes W.ctx w wid T (· ∈ kps) ps ps' ∧ ReadStep P A N nodes w wid T W heap ps W' heap' ps' ∧
          ∃ v, v + unheld nodes heap' X ≤ cap ∧
          WL nodes P A N U heapB w wid T (rs ++ [(π, v)]) W' heap' ps' ∧
          PlacesOf ps' reads' (fun σ => S0 σ ∨ σ ∈ kps) ⦄ := by
  have hn' := hc.nodes
  obtain ⟨xi, xo⟩ := x
  unfold eval.query.world.World.key_reads_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) =>
      n.val - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ n.val ∧
      (P.queryRoom A N ≤ roomCap → KeyFrames ctx heap xi q.2.2.2.val q.2.1) ∧ CellsSmall q.2.1 ∧ ∃ ps', ReadSlots nodes W.ctx w wid T (· ∈ kps) ps ps' ∧
      ReadStep P A N nodes w wid T W heap ps q.1 q.2.1 ps' ∧
      ∃ v, v + unheld nodes q.2.1 X ≤ cap ∧
      WL nodes P A N U heapB w wid T (rs ++ [(π, v)]) q.1 q.2.1 ps' ∧
      PlacesOf ps' q.2.2.1 (fun σ => S0 σ ∨ σ ∈ kps.take q.2.2.2.val))
  · rintro ⟨W1, heap1, reads1, q⟩ ⟨hq, frames, hcs1, ps1, prior, hS1, v, hv, hl1, hrd1⟩
    dsimp only at hq hS1 hl1 hcs1 hrd1 hv ⊢
    unfold eval.query.world.World.key_reads_loop0_loop0.body
    by_cases hlt : q < n
    · simp only [hlt, ↓reduceIte]
      have hqk : q.val < kps.length := by have : q.val < n.val := hlt; omega
      have hix : alloc.vec.Vec.index_usize fs j ⦃ y => y = (xi, xo) ⦄ := by
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hj]; exact ok_eq_spec _
      step with hix as ⟨xa, xb, hxa, hxb⟩
      subst hxa hxb
      have hJ1 : InstanceRep nodes heap1 xa.val J := gv_instanceRep_ext hS1.1.ext hJ
      have hL1 := wl_load hl1 hS1.1.wf hf
      unfold wlR at hL1
      subst hn'
      obtain ⟨kp, heap2, ekp, hst, hsm, hkp, hone, growthKey⟩ := key_place_step (ctx := ctx) (heap := heap1)
        hc.agree.prog hc.agree.tables hwe hS1.1.wf (by omega) hJ1 hk hqk
      have ekp' : eval.keyed.key_place ⟨ctx.program, ctx.annotations, ctx.tables, ctx.request⟩
          heap1 xa q = ok (kp, heap2) := ekp
      rw [ekp', bind_ok]
      have hS2 := ReadStep.of_stp_same (P := P) (A := A) (N := N) (stpF_heap hS1.1.rep hst).1.toStp
      obtain ⟨slot,frame⟩ := hUk _ (List.getElem_mem hqk)
      have spent := key_fresh hst.1 (growthKey X frame) hv
      have hl2 := wl_bump (c := heap2.cells.val.length - heap1.cells.val.length)
        hl1 hst.1 (by omega) (by omega)
      have hcs2 := hsm hcs1
      have hL2 := wl_load hl2 hS2.1.wf hf
      unfold wlR at hL2
      refine spec_bind (with_call (id_slots_L hf hwe hS2.1.wf hl2 hkp slot (by omega))) ?_
      rintro ⟨i3, W3⟩ ⟨lookup, ps3, change, hS3, hid3, hl3⟩
      dsimp only at lookup hS3 hid3 hl3 ⊢
      have growth : ReadSlots ctx.program.exprs.nodes.val W.ctx w wid T (· ∈ kps) ps ps3 := by
        intro p mem
        rcases change with rfl | ⟨fresh,rfl⟩
        · exact prior p mem
        rcases List.mem_append.mp mem with old | newSlot
        · exact prior p old
        cases List.mem_singleton.mp newSlot
        exact .inr ⟨_,List.getElem_mem hqk,.inl ⟨rfl,W1,heap2,ps1,kp,i3,W3,hS1.ctx,hl2.rep,
          hkp,lookup,fresh,hid3,hl3.rep⟩⟩
      have hL3 := wl_load hl3 hS2.1.wf hf
      unfold wlR at hL3
      have hrd2 := placesOf_mono (hS2.1.pre.trans hS3.1.pre) hrd1
      refine spec_bind (placesOf_insert hrd2 hid3 (by omega)) ?_
      rintro ⟨u', reads3⟩ hrd3
      simp only [uncurry_apply_pair] at hrd3 ⊢
      have hqn : q.val < n.val := hlt
      obtain ⟨q1, hq1e, hq1v⟩ := usize_add_ok (x := q) (y := 1#usize) (by simp; scalar_tac)
      have hq1' : q1.val = q.val + 1 := by simpa using hq1v
      rw [hq1e, bind_ok, spec_ok]
      dsimp only
      have advanced : P.queryRoom A N ≤ roomCap → KeyFrames ctx heap xa q1.val heap2 := by
        intro plan
        rw [hq1']
        exact .next (frames plan) (keyPlaceWrite ekp (givenCounts hf hl2 hS2.1.wf plan).1)
      refine ⟨by omega, advanced, hcs2, ⟨ps3, growth, (hS1.trans hS2).trans hS3,
        _, spent, hl3, ?_⟩, by omega⟩
      rw [hq1', List.take_add_one, List.getElem?_eq_getElem hqk]
      refine placesOf_iff hrd3 (fun σ => ?_)
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      exact or_assoc
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hqe : q.val = kps.length := by
        have : ¬ q.val < n.val := hlt
        omega
      rw [hqe, List.take_length] at hrd1
      subst hctx
      exact ⟨W1, heap1, reads1, rfl, by rw [hn,← hqe]; exact frames, hcs1, ps1, prior, hS1, v, hv, hl1, hrd1⟩
  · exact ⟨by simp, fun _ => .start, hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, u, paid, h, placesOf_iff hS (fun σ => by simp)⟩

/-- The forced instance vector uses the same frame account throughout. -/
theorem key_fs_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) {ctx : eval.context.Ctx}
    (hc : WCtx nodes ctx w) (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hctx : W.ctx = ctx) (hw : WfHeap nodes heap)
    {π : Place} {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    (hcs : CellsSmall heap)
    (fs : alloc.vec.Vec (Usize × Option eval.outcome.Place)) {Js : List Instance}
    (hJs : List.Forall₂ (fun x J => InstanceRep nodes heap x.1.val J) fs.val Js)
    {X : List SObj} (hK : ∀ J ∈ Js, ∃ kps, keyPlaces w.ctx.prog J = some kps ∧
      ∀ σ ∈ kps, σ ∈ U.places ∧ SObj.frame σ.frame ∈ X)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    {cap : Nat} (paid : u + unheld nodes heap X ≤ cap) (fit : cap ≤ U.dr π)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_reads_loop0 W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting
      W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals
      W.global_sets heap reads ctx.program ctx.annotations ctx.tables ctx.request fs 0#usize
      ⦃ s => ∃ W' heap' reads', s = sdone W' heap' reads' ∧
        (P.queryRoom A N ≤ roomCap → KeyBatches ctx heap fs fs.val.length heap') ∧ CellsSmall heap' ∧
        ∃ ps', ReadSlots nodes W.ctx w wid T (KeysOf nodes w heap fs.val) ps ps' ∧ ReadStep P A N nodes w wid T W heap ps W' heap' ps' ∧
          ∃ v, v + unheld nodes heap' X ≤ cap ∧
          WL nodes P A N U heapB w wid T (rs ++ [(π, v)]) W' heap' ps' ∧
          PlacesOf ps' reads' (fun σ => S0 σ ∨ KeysOf nodes w heap fs.val σ) ⦄ := by
  have hfl : fs.val.length ≤ Usize.max := by scalar_tac
  unfold eval.query.world.World.key_reads_loop0
  apply loop.spec_decr_nat (measure := fun s => fs.val.length - sIdx s)
    (inv := fun s => ∃ W' heap' reads' j, s = stup W' heap' reads' j ∧ j.val ≤ fs.val.length ∧
      W'.ctx = ctx ∧ (P.queryRoom A N ≤ roomCap → KeyBatches ctx heap fs j.val heap') ∧
      CellsSmall heap' ∧ ∃ ps', ReadSlots nodes W.ctx w wid T (KeysOf nodes w heap fs.val) ps ps' ∧ ReadStep P A N nodes w wid T W heap ps W' heap' ps' ∧
        ∃ v, v + unheld nodes heap' X ≤ cap ∧
        WL nodes P A N U heapB w wid T (rs ++ [(π, v)])
          W' heap' ps' ∧
        PlacesOf ps' reads' (fun σ => S0 σ ∨ KeysOf nodes w heap (fs.val.take j.val) σ))
  · rintro s ⟨W1, heap1, reads1, j, rfl, hj, hctx1, batches, hcs1, ps1, prior, hS1, v, hv, hl1, hrd1⟩
    dsimp only [stup]
    unfold eval.query.world.World.key_reads_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < fs.val.length := by simpa using hlt
      obtain ⟨⟨xi, xo⟩, J, hx, hJj, hJ⟩ := forall₂_getElem?_both hJs hlt'
      have hix : alloc.vec.Vec.index_usize fs j ⦃ y => y = (xi, xo) ⦄ := by
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx]; exact ok_eq_spec _
      step with hix as ⟨xa, xb, hxa, hxb⟩
      subst hxa hxb
      obtain ⟨kps, hk, hUk⟩ := hK J (List.mem_of_getElem? hJj)
      have hJ1 : InstanceRep nodes heap1 xa.val J := gv_instanceRep_ext hS1.1.ext hJ
      have hn' := hc.nodes
      subst hn'
      have hkl := Lemma.Ir.QueryDepthW.TS.keyPlaces_len hk
      have hkl' : (eval.keyed.key_len ⟨ctx.program, ctx.annotations, ctx.tables, ctx.request⟩
          heap1 xa) ⦃ r => r.val = kps.length ⦄ :=
        spec_mono (kd_key_len_spec ctx heap1 w.ctx.prog hc.agree.prog xa J hJ1 (by rw [hkl]; rfl))
          fun r hr => by rw [hkl] at hr; exact (Option.some.inj hr).symm
      step with with_call hkl' as ⟨n, lengthCall, hn⟩
      step with key_inner_L (W := W1) hf hc hwe hctx1 hS1.1.wf hl1 hcs1 fs j hx hJ1 hk
        n hn hrd1 hv fit hUk hroom as ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14,
          y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, W2, heap2, reads2, hz, frames, hcs2, ps2, inner, hS2, v2, hv2, hl2,
          hrd2⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have hj1s : (j + 1#usize) ⦃ y => y = j1 ⦄ := by rw [hj1e]; exact ok_eq_spec j1
      step with hj1s as ⟨j2, hj2⟩
      subst j2
      have added := inner.map (R := KeysOf ctx.program.exprs.nodes.val w heap fs.val)
        (fun _ mem => ⟨_,List.mem_of_getElem? hx,J,kps,hJ,hk,mem⟩)
      have covered := prior.trans (hS1.ctx ▸ added)
      refine ⟨⟨W2, y23, y24, j1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, hS2.1.ctx.trans hctx1,
        (by rw [hj1']; exact fun plan => .next (batches plan) hx lengthCall (frames plan)), hcs2,
        ps2, covered, hS1.trans hS2, v2, hv2, hl2, ?_⟩, by
          show fs.val.length - j1.val < fs.val.length - j.val; omega⟩
      rw [hj1', List.take_add_one, List.getElem?_eq_getElem hlt']
      refine placesOf_iff hrd2 (fun σ => ?_)
      have hxe : fs.val[j.val] = (xa, xb) := by
        rw [List.getElem?_eq_getElem hlt'] at hx; exact Option.some.inj hx
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · obtain ⟨y, hy, hyr⟩ := h1
          exact Or.inr ⟨y, List.mem_append_left _ hy, hyr⟩
        · exact Or.inr ⟨(xa, xb), List.mem_append_right _ (by simp [hxe]), J, kps, hJ, hk, h1⟩
      · rintro (h1 | ⟨y, hy, J', kps', hJ', hk', hσ⟩)
        · exact Or.inl (Or.inl h1)
        · rcases List.mem_append.mp hy with hy | hy
          · exact Or.inl (Or.inr ⟨y, hy, J', kps', hJ', hk', hσ⟩)
          · simp only [Option.toList_some, List.mem_singleton, hxe] at hy
            subst hy
            have := Lists.instanceFun hJ J' hJ'
            subst this
            rw [hk] at hk'
            cases hk'
            exact Or.inr hσ
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hje : j.val = fs.val.length := by
        have : ¬ j.val < fs.val.length := by simpa using hlt
        omega
      rw [hje, List.take_length] at hrd1
      exact ⟨W1, heap1, reads1, rfl, by rw [← hje]; exact batches, hcs1, ps1, prior, hS1, v, hv, hl1, hrd1⟩
  · exact ⟨W, heap, reads, 0#usize, rfl, by simp, hctx, fun _ => .start, hcs, ps, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, u, paid, h,
      placesOf_iff hS (fun σ => by simp [KeysOf])⟩

/-! ## `key_reads` -/

set_option maxHeartbeats 600000 in
/-- **`World::key_reads` in the ledger** at the element `τ`: on `Ok`, its place and the places of the
keys of the instances it may force to added to the reads, and the place of `τ`, when pending,
finished; on `Err`, the place of `τ`, pending and not finished. A recall can only decrease the number of unheld frames. -/
theorem key_reads_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {π : Place} {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hKey : ∀ J, ForceOut w τ (.val (.inst J)) → ∃ kps, keyPlaces w.ctx.prog J = some kps)
    (hU : ∀ σ, KeyReadsF w τ σ → σ ∈ U.places)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    {X : List SObj} {cap : Nat} (paid : u + unheld nodes heap X ≤ cap) (fit : cap ≤ U.dr π)
    (frames : ∀ J, ForceOut w τ (.val (.inst J)) → ∀ kps, keyPlaces w.ctx.prog J = some kps →
      ∀ σ ∈ kps, SObj.frame σ.frame ∈ X) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_reads W heap t reads ⦃ q =>
      RuleBudget P A N reads (fun C => KeyForce C W heap t reads q) ∧ CellsSmall q.2.2.1 ∧ ∃ ps', ReadSlots nodes W.ctx w wid T (KeyReadsF w τ) ps ps' ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2.1 ps' ∧
      ∃ v, v + unheld nodes q.2.2.1 X ≤ cap ∧
      WL nodes P A N U heapB w wid T (rs ++ [(π, v)]) q.2.1 q.2.2.1 ps' ∧
      (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ KeyReadsF w τ σ)) ∧
      (∀ e, q.1 = .Err e → (∃ S, PlacesOf ps' q.2.2.2 S) ∧
      ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2.1 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ∧
      (q.1 = .Ok () → ∀ x Ψ, τ = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨Ψ, x⟩ a) ⦄ := by
  have hUp : ∀ x Ψ, τ = .pending x Ψ → (⟨Ψ, x⟩ : Place) ∈ U.places := by
    rintro x Ψ rfl
    exact hU _ (Or.inl (by simp [pendingPlace]))
  unfold eval.query.world.World.key_reads
  step with with_call (forced_insts_L E h64 hf hwe hw hcs h ht hUp hroom) as
    ⟨r, W1, heap1,forceCall,work, hcs1, ps1, forced, hS1, hl1, hok, herr, hfin⟩
  have paid1 : u + unheld nodes heap1 X ≤ cap := by
    have := held_mono (nodes := nodes) hS1.1.ext X
    unfold unheld at *
    omega
  have fromThunk := forced.map (R := KeyReadsF w τ) (fun p eq => .inl (by simp [eq]))
  have hctx1 : W1.ctx = W.ctx := hS1.1.ctx
  cases r with
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun plan B fund _ => ⟨_,_,_,forceCall,work plan B fund,rfl⟩,
      hcs1, ps1, fromThunk, hS1, u, paid1, hl1,
      fun h => (nomatch h), fun e' he' => ?_, fun h => (nomatch h)⟩
    injection he' with he'
    subst he'
    exact ⟨⟨_,placesOf_mono hS1.1.pre hS⟩,herr e rfl⟩
  | Ok fs =>
    rw [branch_ok', bind_ok]
    obtain ⟨hF, Js, hJs, -, hJm⟩ := hok fs rfl
    have hK : ∀ J ∈ Js, ∃ kps, keyPlaces w.ctx.prog J = some kps ∧
        ∀ σ ∈ kps, σ ∈ U.places ∧ SObj.frame σ.frame ∈ X := by
      intro J hJ
      obtain ⟨kps, hk⟩ := hKey J ((hJm J).mp hJ)
      exact ⟨kps, hk, fun σ hσ => ⟨hU σ (Or.inr ⟨J, kps, (hJm J).mp hJ, hk, hσ⟩),
        frames J ((hJm J).mp hJ) kps hk σ hσ⟩⟩
    have ht1 : ThunkRep nodes heap1 t.val τ := heapExtends_thunk hS1.1.ext ht
    step with with_call (pending_place_spec ht1) as ⟨o,pending, ho1, ho2⟩
    cases o with
    | none =>
      have hτ : pendingPlace τ = none := by
        cases τ with
        | ready v => rfl
        | pending x Ψ => obtain ⟨p, hp, -⟩ := ho2 x Ψ rfl; cases hp
      step with with_call (key_fs_L hf hc hwe hctx1 hS1.1.wf hl1 hcs1 fs hJs hK (placesOf_mono hS1.1.pre hS)
        paid1 fit hroom) as ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17,
          y18, y19, y20, y21, y22, y23, y24,loopCall, W3, heap3, reads3, hz, batches, hcs3, ps3, keys, hS3, v3, hv3, hl3, hrd3⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      refine ⟨fun plan B fund start => ⟨_,_,_,forceCall,work plan B fund,rfl,_,_,_,pending,
        rfl,start,loopCall,batches plan⟩,
        hcs3, ps3, fromThunk.trans (hctx1 ▸ keys.map (fun q k => .inr ((keysOf_forced hF q).mp k))), hS1.trans hS3, v3, hv3, hl3, fun _ => ?_, fun e he => (nomatch he),
        fun _ x Ψ hxΨ => ?_⟩
      · refine placesOf_iff hrd3 (fun σ => ?_)
        rw [keysOf_forced hF σ]
        simp [KeyReadsF, hτ]
      · subst hxΨ
        simp [pendingPlace] at hτ
    | some p =>
      obtain ⟨x, Ψ, rfl, hpr⟩ : ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes heap1 p ⟨Ψ, x⟩ := by
        cases τ with
        | ready v => cases ho1 v rfl
        | pending x Ψ =>
          obtain ⟨p', hp', hpr⟩ := ho2 x Ψ rfl
          cases hp'
          exact ⟨x, Ψ, rfl, hpr⟩
      have hL1 := wl_load hl1 hS1.1.wf hf
      unfold wlR at hL1
      step with with_call (id_hit_L hf hwe hS1.1.wf hl1 hpr (hUp x Ψ rfl) (by omega)) as ⟨r2,lookup, ps2, hit, hS2, hid2, hl2⟩
      obtain ⟨a,atA⟩ := hfin fs rfl x Ψ rfl
      obtain ⟨j,atJ,_⟩ := finRec_fin atA
      have same : ps2 = ps1 := hit (List.mem_of_getElem? atJ)
      obtain ⟨i2, W2⟩ := r2
      dsimp only at hS2 hid2 hl2
      have hL2 := wl_load hl2 hS1.1.wf hf
      unfold wlR at hL2
      step with with_call (placesOf_insert (placesOf_mono (hS1.1.pre.trans hS2.1.pre) hS) hid2 (by omega)) as
        ⟨ur,inserted, hrd2⟩
      obtain ⟨u2, reads2⟩ := ur
      have hctx2 : W2.ctx = W.ctx := hS2.1.ctx.trans hctx1
      step with with_call (key_fs_L hf hc hwe hctx2 hS2.1.wf hl2 hcs1 fs (hJs.imp fun _ _ hx =>
          gv_instanceRep_ext (heapExtends_refl _) hx) hK hrd2 paid1 fit hroom) as
        ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17,
          y18, y19, y20, y21, y22, y23, y24,loopCall, W3, heap3, reads3, hz, batches, hcs3, ps3, keys, hS3, v3, hv3, hl3, hrd3⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      refine ⟨fun plan B fund start => ⟨_,_,_,forceCall,work plan B fund,rfl,_,_,_,pending,
        ⟨i2,u2,lookup,inserted⟩,fund.insert start inserted hrd2 (givenCounts hf hl2 hS2.wf plan).2,loopCall,batches plan⟩,
        hcs3, ps3, fromThunk.trans (by rw [← same]; exact hctx2 ▸ keys.map (fun q k => .inr ((keysOf_forced hF q).mp k))), (hS1.trans hS2).trans hS3, v3, hv3, hl3, fun _ => ?_, fun e he => (nomatch he),
        fun _ x' Ψ' hxΨ => ?_⟩
      · refine placesOf_iff hrd3 (fun σ => ?_)
        rw [keysOf_forced hF σ]
        simp only [KeyReadsF, pendingPlace, Option.toList_some, List.mem_singleton]
        simp only [or_assoc]
      · cases hxΨ
        obtain ⟨a, ha⟩ := hfin fs rfl x Ψ rfl
        exact ⟨a, finRec_stpR (hS2.trans hS3).toR ha⟩

/-! ## The loop of `key_rules` -/

/-- The visited elements determine the reads. The remaining cell charge
depends on the frames absent from the current heap, independently of order. -/
def KLoopInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (π : Place)
    (X : List SObj) (cap : Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (is reads0 : eval.query.table.IdSet) (ts : List Thunk) (S0 : Place → Prop)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reads : eval.query.table.IdSet) (k : Usize),
    x = (W, heap, reads, k) ∧ k.val ≤ ts.length ∧
    RuleBudget P A N reads0 (fun C => KeyPrefix C is W0 heap0 reads0 k.val W heap reads) ∧
    ReadSlots nodes W0.ctx w wid T (fun q => ∃ t ∈ ts, KeyReadsF w t q) ps0 ps ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    ∃ v, v + unheld nodes heap X ≤ cap ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, v)]) W heap ps ∧
    PlacesOf ps reads (fun σ => S0 σ ∨ ∃ t ∈ ts.take k.val, KeyReadsF w t σ) ∧
    ∀ t ∈ ts.take k.val, ∀ x Ψ, t = .pending x Ψ → ∃ a, FinRec nodes W heap ps ⟨Ψ, x⟩ a

def KLoopPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (π : Place)
    (cap : Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (ts : List Thunk) (S0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ cap ∧
    ReadSlots nodes W0.ctx w wid T (fun q => ∃ t ∈ ts, KeyReadsF w t q) ps0 ps' ∧
    ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, u')]) q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ ∃ t ∈ ts, KeyReadsF w t σ)) ∧
    (∀ e, q.1 = .Err e → (∃ S, PlacesOf ps' q.2.2.2 S) ∧
      ∃ σ ∈ pendingPlaces ts, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ) ∧
    (q.1 = .Ok () → ∀ t ∈ ts, ∀ x Ψ, t = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨Ψ, x⟩ a)

/-- **The loop of `key_rules` in the ledger** over the ids of the elements `ts` of a list. -/
theorem key_rules_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hc : WCtx nodes W0.ctx w) (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    {π : Place} {u : Nat} (h0 : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W0 heap0 ps0)
    (is : eval.query.table.IdSet) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) (is.items.val.map (·.val)) ts)
    (hKey : ∀ τ ∈ ts, ∀ J, ForceOut w τ (.val (.inst J)) → ∃ kps, keyPlaces w.ctx.prog J = some kps)
    (hU : ∀ τ ∈ ts, ∀ σ, KeyReadsF w τ σ → σ ∈ U.places)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    {X : List SObj} {cap : Nat} (paid : u + unheld nodes heap0 X ≤ cap) (fit : cap ≤ U.dr π)
    (frames : ∀ τ ∈ ts, ∀ J, ForceOut w τ (.val (.inst J)) → ∀ kps,
      keyPlaces w.ctx.prog J = some kps → ∀ σ ∈ kps, SObj.frame σ.frame ∈ X) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_rules_loop0 W0 heap0 reads0 is 0#usize
      ⦃ q => RuleBudget P A N reads0 (fun C => KeyLoop C is W0 heap0 reads0 q) ∧
        KLoopPostL nodes P A N U heapB w wid T rs π cap W0 heap0 ps0 ts S0 q ⦄ := by
  have hlen : is.items.val.length = ts.length := by
    have := hts.length_eq; simpa using this
  have hmax := alloc.vec.Vec.len_ineq is.items
  unfold eval.query.world.World.key_rules_loop0
  apply loop.spec_decr_nat
    (measure := fun q => ts.length + 1 - q.2.2.2.val)
    (inv := KLoopInvL nodes P A N U heapB w wid T rs π X cap W0 heap0 ps0 is reads0 ts S0)
  · rintro x ⟨W1, heap1, ps1, reads1, k, rfl, hk, trace, prior, hS1, hcs1, v1, hv1, hl1, hrd1, hfn1⟩
    dsimp only
    unfold eval.query.world.World.key_rules_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len is.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < ts.length := by
        have : k.val < is.items.val.length := by simpa using hlt
        omega
      obtain ⟨t, τ, ht, hτ, htτ⟩ :=
        forall₂_getElem?_both hts (i := k.val) (by rw [List.length_map]; omega)
      simp only [List.getElem?_map] at ht
      obtain ⟨v, hv, rfl⟩ : ∃ v, is.items.val[k.val]? = some v ∧ v.val = t := by
        cases e : is.items.val[k.val]? with
        | none => rw [e] at ht; cases ht
        | some v => rw [e] at ht; cases ht; exact ⟨v, rfl, rfl⟩
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hv, bind_ok]
      have hτ1 : ThunkRep nodes heap1 v.val τ := heapExtends_thunk hS1.1.ext htτ
      have hmem : τ ∈ ts := List.mem_of_getElem? hτ
      have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
      step with with_call (key_reads_L E h64 hf hwe hc1 hS1.1.wf hcs1 hl1 hτ1 (hKey τ hmem) (hU τ hmem) hrd1
        hv1 fit (frames τ hmem) hroom) as ⟨r2, W2, heap2, reads2,call,work, hcs2, ps2, slots, hS2, v2, hv2, hl2, hok, herr, hfin⟩
      have covered := prior.trans (hS1.ctx ▸ slots.map (R := fun q => ∃ t ∈ ts, KeyReadsF w t q) (fun _ h => ⟨τ,hmem,h⟩))
      cases r2 with
      | Ok val =>
        cases val
        rw [branch_ok', bind_ok]
        dsimp only
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        refine ⟨⟨W2, heap2, ps2, reads2, k2, rfl, by omega, ?_, covered, hS1.trans hS2, hcs2,
          v2, hv2, hl2, ?_, ?_⟩, ?_⟩
        · intro plan B fund start
          rw [hk2']
          have old := trace plan B fund start
          exact .next old hv call (work plan B fund old.stored)
            (fund.key old.stored call (hok rfl) (givenCounts hf hl2 hS2.wf plan).2)
        · rw [hk2', take_succ_of hτ]
          refine placesOf_iff (hok rfl) (fun σ => ?_)
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | ⟨t, ht, hσ⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨t, Or.inl ht, hσ⟩
            · exact Or.inr ⟨τ, Or.inr rfl, h⟩
          · rintro (h | ⟨t, ht | rfl, hσ⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨t, ht, hσ⟩)
            · exact Or.inr hσ
        · rw [hk2', take_succ_of hτ]
          intro t ht x Ψ hxΨ
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨a, ha⟩ := hfn1 t ht x Ψ hxΨ
            exact ⟨a, finRec_stpR hS2.toR ha⟩
          · rw [List.mem_singleton] at ht
            subst ht
            exact hfin rfl x Ψ hxΨ
        · show ts.length + 1 - k2.val < ts.length + 1 - k.val
          omega
      | Err e =>
        obtain ⟨buffers,x, Ψ, rfl, hpe, hu'⟩ := herr e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨fun plan B fund start => by
          have old := trace plan B fund start
          obtain ⟨S,rep⟩ := buffers
          exact .miss old hv call (work plan B fund old.stored)
            (fund.key old.stored call rep (givenCounts hf hl2 hS2.wf plan).2),
          hcs2, ps2, _, by omega, covered, hS1.trans hS2, hl2, fun h => (nomatch h),
          fun e' he' => ?_, fun h => (nomatch h)⟩
        injection he' with he'
        subst he'
        refine ⟨buffers,⟨Ψ, x⟩, ?_, hpe, hu'⟩
        simp only [pendingPlaces, List.mem_filterMap]
        exact ⟨_, hmem, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = ts.length := by
        have : ¬ k.val < is.items.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrd1 hfn1
      exact ⟨fun plan B fund start => .done (by rw [hlen,← hie]; exact trace plan B fund start),
        hcs1, ps1, v1, by omega, prior, hS1, hl1, fun _ => hrd1, fun e he => (nomatch he), fun _ => hfn1⟩
  · refine ⟨W0, heap0, ps0, reads0, 0#usize, rfl, by simp, (fun _ _ _ start => .start start), (fun _ mem => .inl mem), ReadStep.refl hw0 h0.rep, hcs0,
      u, paid, h0, ?_, by simp⟩
    exact placesOf_iff hS0 (fun σ => by simp)

/-! ## `key_rules` -/

/-- **The places `key_rules` at `π` gives ids**: the list of a `unique` or `index`, and, at an exact
record of it that is `Top`, what `key_reads` reads at each of its elements. -/
def KeyTouch (w : World) (π σ : Place) : Prop :=
  ∃ l, keyList? π.expr = some l ∧ (σ = ⟨π.frame, l⟩ ∨
    ∃ a, ARec.Rep w ⟨π.frame, l⟩ a ∧ a.rep.isTop = true ∧ ∃ t ∈ a.elems, KeyReadsF w t σ)

/-- A single list of key frames covers all forcing thunks of the record. -/
def KeyDrLe (w : World) (π : Place) (Dk : Nat) : Prop :=
  ∀ l a, keyList? π.expr = some l → ARec.Rep w ⟨π.frame, l⟩ a → a.rep.isTop = true →
    a.elems.Nodup → ∃ X : List SObj, X.length ≤ Dk ∧
      ∀ τ ∈ a.elems, ∀ J, ForceOut w τ (.val (.inst J)) → ∀ kps,
        keyPlaces w.ctx.prog J = some kps → ∀ σ ∈ kps, SObj.frame σ.frame ∈ X

open Lemma.Ir.Record in
/-- **What `key_rules` gives in the ledger**: `KeyPost` with the world ledger in place of the bound on
the load, the heap small, and its cells (at most `Dk`) charged to the open run at `π`. -/
def KeyPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (u Dk : Nat)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (π : Place) (S0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u + Dk ∧
    ReadSlots nodes W0.ctx w wid T (fun σ => (∃ l, keyList? π.expr = some l ∧ σ = ⟨π.frame,l⟩) ∨
      KeyRd w (recOf nodes q.2.1 q.2.2.1 ps') π σ) ps0 ps' ∧ ReadStep P A N nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid T (rs ++ [(π, u')]) q.2.1 q.2.2.1 ps' ∧
    (q.1 = .Ok () →
      (∀ l, keyList? π.expr = some l → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ a) ∧
      PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ KeyRd w (recOf nodes q.2.1 q.2.2.1 ps') π σ) ∧
      KeyExact w (recOf nodes q.2.1 q.2.2.1 ps') π) ∧
    (∀ e, q.1 = .Err e → (∃ S, PlacesOf ps' q.2.2.2 S) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      ∃ l, keyList? π.expr = some l ∧
        (σ = ⟨π.frame, l⟩ ∨ ((recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩).rep.isTop = true ∧
          σ ∈ pendingPlaces (recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩).elems)))

open Lemma.Ir.Record in
/-- **`key_rules` in the ledger at a `unique` or `index`** whose list is at the expression `u`. -/
theorem key_list_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {K : Nat} (hKF : KeyFit w A' K) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {p : eval.outcome.Place} {Φ : Frame} {x l : Expr} {ul : Usize} {u Dk : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(⟨Φ, x⟩, u)]) W heap ps)
    (hkl : keyList? x = some l) (hgπ : GoodP w A' ⟨Φ, x⟩)
    (hnu : W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Unique ul) ∨
      W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Index ul))
    (hlp : PlaceRep nodes heap { p with expr := ul } ⟨Φ, l⟩)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    (hU : ∀ σ, KeyTouch w ⟨Φ, x⟩ σ → σ ∈ U.places) (hDk : KeyDrLe w ⟨Φ, x⟩ Dk)
    (hu : u + Dk ≤ U.dr ⟨Φ, x⟩) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_rules W heap p reads
      ⦃ q => RuleBudget P A N reads (fun C => KeyWork C W heap p reads q) ∧
        KeyPostL nodes P A N U heapB w wid T rs u Dk W heap ps ⟨Φ, x⟩ S0 q ⦄ := by
  have hUl : (⟨Φ, l⟩ : Place) ∈ U.places := hU _ ⟨l, hkl, Or.inl rfl⟩
  unfold eval.query.world.World.key_rules
  have node := hnu
  rcases hnu with hn | hn <;> rw [s1_node_index W.ctx p _ hn, bind_ok] <;> dsimp only <;>
    try rw [key_rules_loop1_eq]
  all_goals
    step with with_call (recall_source_L E h64 hf hwe hw hcs h hlp hUl hroom) as
      ⟨r, W1, heap1,recallCall,source, hcs1, ps1, slots, hS1, hmem1, hl1, hok1, herr1, hfin1⟩
    have fromList {S : Place → Prop} (source : S ⟨Φ,l⟩) :=
      slots.readSlots source hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    clear hfin1
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ _ => .inr ⟨ul,_,_,_,node,recallCall,rfl⟩,
        hcs1, ps1, u, by omega, fromList (.inl ⟨l,hkl,rfl⟩), hS1, hl1, fun h => (nomatch h), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨⟨_,placesOf_mono hS1.1.pre hS⟩,⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, l, hkl, Or.inl rfl⟩
    | Ok val =>
      obtain ⟨a, hra, hex, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hnd1 := hS1.1.rep.table.2.1
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
      step with with_call (rep_is_top_spec hra.1) as ⟨b,topCall, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        have hts := recordRep_elems hra
        have hnde := recordRep_elems_nodup hS1.1.wf hra
        obtain ⟨X,len,frames⟩ := hDk l a hkl hex htop hnde
        have paid := Nat.add_le_add_left ((unheld_le_length nodes heap1 X).trans len) u
        have hKey : ∀ τ ∈ a.elems, ∀ J, ForceOut w τ (.val (.inst J)) →
            ∃ kps, keyPlaces w.ctx.prog J = some kps := by
          intro τ hτ J hfo
          obtain ⟨kps, hk, -⟩ := hKF Φ x l τ J hkl hgπ ((hex.elems τ).mpr (Or.inl hτ)) hfo
          exact ⟨kps, hk⟩
        have hUe : ∀ τ ∈ a.elems, ∀ σ, KeyReadsF w τ σ → σ ∈ U.places :=
          fun τ hτ σ hσ => hU σ ⟨l, hkl, Or.inr ⟨a, hex, htop, τ, hτ, hσ⟩⟩
        have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
        refine spec_mono (with_call (key_rules_loop_L E h64 hf hwe hc1 hS1.1.wf hcs1 hl1 val.elems
          hts hKey hUe (placesOf_mono hS1.1.pre hS) paid hu frames hroom)) ?_
        rintro ⟨r2, W2, heap2, reads2⟩ ⟨loopCall,trace,hcs2, ps2, u2, hu2, keys, hS2, hl2, hok2, herr2, hfn2⟩
        dsimp only at hS2 hl2 hcs2 hok2 herr2 hfn2 ⊢
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Φ, l⟩ = a := recOf_eq hnd2 hF2
        refine ⟨fun plan B fund start => .inr ⟨ul,_,_,_,node,recallCall,fund.copy (source plan val rfl),
          true,topCall.trans (congrArg ok hbt),loopCall,trace plan B fund start⟩,
          hcs2, ps2, u2, by omega, (fromList (.inl ⟨l,hkl,rfl⟩)).trans (hS1.ctx ▸ keys.map
          (fun q ⟨t,mem,src⟩ => .inr ⟨l,hkl,by rw [hRa]; exact htop,t,by rw [hRa]; exact mem,src⟩)), hS1.trans hS2, hl2, fun hO => ⟨fun l' hl' => ?_, ?_, ?_⟩,
          fun e he => ?_⟩
        · rw [hkl] at hl'
          cases hl'
          exact ⟨a, hF2⟩
        · refine placesOf_iff (hok2 hO) (fun σ => ?_)
          constructor
          · rintro (h | ⟨t, ht, hσ⟩)
            · exact Or.inl h
            · exact Or.inr ⟨l, hkl, by rw [hRa]; exact htop, by rw [hRa]; exact ⟨t, ht, hσ⟩⟩
          · rintro (h | ⟨l', hl', -, t, ht, hσ⟩)
            · exact Or.inl h
            · simp only [hkl, Option.some.injEq] at hl'
              subst hl'
              rw [hRa] at ht
              exact Or.inr ⟨t, ht, hσ⟩
        · intro l' hl' _ t ht e Ψ hte
          simp only [hkl, Option.some.injEq] at hl'
          subst hl'
          rw [hRa] at ht
          obtain ⟨a', ha'⟩ := hfn2 hO t ht e Ψ hte
          rw [recOf_eq hnd2 ha']
          exact finRec_exact hS2.1.rep ha'
        · obtain ⟨buffers,σ, hσ, hpe, hu'⟩ := herr2 e he
          exact ⟨buffers,σ, hpe, hu', l, hkl, Or.inr ⟨by rw [hRa]; exact htop, by rw [hRa]; exact hσ⟩⟩
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨fun plan B fund _ => .inr ⟨ul,_,_,_,node,recallCall,fund.copy (source plan val rfl),
          false,topCall.trans (congrArg ok hbf),rfl⟩,
          hcs1, ps1, u, by omega, fromList (.inl ⟨l,hkl,rfl⟩), hS1, hl1, fun _ => ⟨fun l' hl' => ?_, ?_, ?_⟩,
          fun e he => (nomatch he)⟩
        · rw [hkl] at hl'
          cases hl'
          exact ⟨a, hFa⟩
        · refine placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => ?_)
          constructor
          · exact Or.inl
          · rintro (h | ⟨l', hl', htop', -⟩)
            · exact h
            · simp only [hkl, Option.some.injEq] at hl'
              subst hl'
              rw [hRa1, hntop] at htop'
              cases htop'
        · intro l' hl' htop'
          simp only [hkl, Option.some.injEq] at hl'
          subst hl'
          rw [hRa1, hntop] at htop'
          cases htop'

open Lemma.Ir.Record in
/-- **`World::key_rules` in the ledger** (`key_rules_R` without a bound on the load): on `Ok`, the
list place of a `unique` or `index` finished, and the reads `KeyRd` added; on `Err`, the list place
or a pending element of it, not finished; the cells, at most `Dk` (`KeyDrLe`), charged to the open
run at `π`. -/
theorem key_rules_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {K : Nat} (hKF : KeyFit w A' K) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {π : Place} {u Dk : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps)
    {p : eval.outcome.Place} (hp : PlaceRep nodes heap p π) (hgπ : GoodP w A' π)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS : PlacesOf ps reads S0)
    (hU : ∀ σ, KeyTouch w π σ → σ ∈ U.places) (hDk : KeyDrLe w π Dk)
    (hu : u + Dk ≤ U.dr π) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.key_rules W heap p reads
      ⦃ q => RuleBudget P A N reads (fun C => KeyWork C W heap p reads q) ∧
        KeyPostL nodes P A N U heapB w wid T rs u Dk W heap ps π S0 q ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hk⟩ := key_node hp.2
  have hN : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := hc.nodes ▸ hn
  rcases hk with ⟨ul, l, rfl, rfl, hl⟩ | ⟨ul, l, rfl, rfl, hl⟩ | ⟨hnone, hUn, hI⟩
  · exact key_list_L E h64 hf hwe hKF hc hw hcs h (l := l) rfl hgπ (Or.inl hN) ⟨hp.1, hl⟩ hS hU hDk
      hu hroom
  · exact key_list_L E h64 hf hwe hKF hc hw hcs h (l := l) rfl hgπ (Or.inr hN) ⟨hp.1, hl⟩ hS hU hDk
      hu hroom
  · rw [key_rules_other hN hUn hI, spec_ok]
    refine ⟨fun _ _ _ _ => .inl ⟨n,hN,hUn,hI,rfl⟩,
      hcs, ps, u, by omega, (fun _ mem => .inl mem), ReadStep.refl hw h.rep, h, fun _ => ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩,
      fun e he => (nomatch he)⟩
    · simp [hnone] at hl
    · refine placesOf_iff hS (fun σ => ?_)
      simp [KeyRd, hnone]
    · simp [hnone] at hl

end Lemma.Link.QueryWorld
