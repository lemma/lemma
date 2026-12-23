module

public import Proofs.Query.WalkSteps
public import Proofs.Paths.Above

/-! **The walk along a path** (`World::walk`): the walk along the key of any path whose lists of rows
are typed (`RowsTyped`), made from the nearest walk above it, with the walks along the paths between
them. -/

@[expose] public section

open Classical Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.PathsSpec

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The index of the walks -/

/-- The walks of a rule. -/
theorem At.walks (A : At nodes c (wide c) R E id.val π pi W heap ps) :
    ∃ wps, WalksRep nodes heap ps W.ways (c.widening c.ann) W.walk_index W.walks.val wps := by
  refine A.known.core.walks ?_
  cases h : W.kind with
  | Widening => rfl
  | Accepting => exact (A.known.core.kind.mp h).elim

/-- The walks are those of the same paths after a step that keeps them. -/
theorem At.walks_same {W' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place}
    (A : At nodes c (wide c) R E id.val π pi W' heap' ps') (hsame : SameWalks W W') {wps : List Usize}
    (h : IxRep W.walk_index wps) :
    WalksRep nodes heap' ps' W'.ways (c.widening c.ann) W'.walk_index W'.walks.val wps := by
  obtain ⟨wps', h'⟩ := A.walks
  have := h'.1
  rw [hsame.1] at this
  rw [Lemma.Machine.IxRep.unique h this]
  exact h'

/-- Every path with a walk is a cell of the heap, so there is room for the walks. -/
theorem walks_length {ws : eval.query.ways.Ways} {w : World} {ix : eval.paths.PathIndex}
    {walks : List eval.query.world.Walk} {wps : List Usize}
    (h : WalksRep nodes heap ps ws w ix walks wps) : wps.length ≤ heap.cells.val.length := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have hnd : (wps.map (·.val)).Nodup := h1.nodup.map fun a b h => UScalar.eq_of_val_eq h
  have := nodup_lt_length (n := heap.cells.val.length) hnd fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hp
    have hkl : k < walks.length := by rw [h2]; exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨K, hK, -⟩ := h3 k p _ hk (List.getElem?_eq_getElem hkl)
    cases hK with
    | nil h => exact (List.getElem?_eq_some_iff.mp h).1
    | push h _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  simpa using this

/-- A world with other walks. -/
theorem At.with_walks (A : At nodes c (wide c) R E id.val π pi W heap ps) {ix : eval.paths.PathIndex}
    {v : alloc.vec.Vec eval.query.world.Walk} {wps : List Usize}
    (h : WalksRep nodes heap ps W.ways (c.widening c.ann) ix v.val wps) :
    Move nodes c (wide c) id.val W heap ps { W with walk_index := ix, walks := v } heap ps 0 ∧
      At nodes c (wide c) R E id.val π pi { W with walk_index := ix, walks := v } heap ps := by
  have hC : WorldCore nodes c (wide c) { W with walk_index := ix, walks := v } heap ps := by
    exact { A.known.core with walks := fun _ => ⟨wps, h⟩ }
  have M : Move nodes c (wide c) id.val W heap ps { W with walk_index := ix, walks := v } heap ps 0 :=
    ⟨⟨heapExtends_refl _, A.known.wf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl,
      rfl, rfl, by simp, by simp, List.prefix_refl _, hC⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

/-- One more walk, after the others. -/
theorem walks_push {ws : eval.query.ways.Ways} {w : World} {ix ix' : eval.paths.PathIndex}
    {walks : List eval.query.world.Walk} {wps : List Usize}
    (h : WalksRep nodes heap ps ws w ix walks wps) {p : Usize} (hix : IxRep ix' (wps ++ [p]))
    {K : Key} (hp : PathRep heap p.val K) {wk : eval.query.world.Walk}
    (hwk : WalkRep nodes heap ps ws w K wk)
    (habove : ∀ o s, heap.cells.val[p.val]? = some (.PathPush o s) → o ∈ wps) :
    WalksRep nodes heap ps ws w ix' (walks ++ [wk]) (wps ++ [p]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hix, by simp [h2], fun k q wk' hq hk => ?_, fun q hq o s hc => ?_⟩
  · by_cases hkl : k < wps.length
    · rw [List.getElem?_append_left hkl] at hq
      rw [List.getElem?_append_left (by omega)] at hk
      exact h3 k q wk' hq hk
    · have hkl' := (List.getElem?_eq_some_iff.mp hq).1
      simp at hkl'
      obtain rfl : k = wps.length := by omega
      simp only [List.getElem?_concat_length, Option.some.injEq] at hq
      rw [← h2] at hk
      simp only [List.getElem?_concat_length, Option.some.injEq] at hk
      subst hq hk
      exact ⟨K, hp, hwk⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (h4 q hq o s hc)
    · rw [List.mem_singleton] at hq
      subst hq
      exact List.mem_append_left _ (habove o s hc)

/-! ## The loop -/

/-- The walk `k` made is along the key `K`. -/
def Walked (nodes : List ir.program.Node) (c : Ctx) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (K : Key) (k : Usize) (ps : List Place) : Prop :=
  Fit heap 8 ∧ ∃ wk, W.walks.val[k.val]? = some wk ∧
    WalkRep nodes heap ps W.ways (c.widening c.ann) K wk

theorem wayRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap') {K : Key}
    {above : List (Usize × Usize × eval.heap.Seg)} (h : WayRep heap K above) :
    WayRep heap' K above :=
  ⟨h.1, fun i st hi => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.2 i st hi
    exact ⟨Lemma.Link.HeapSpec.pathRep_mono he h1, Lemma.Link.HeapSpec.pathRep_mono he h2, he.cell h3, h4, h5, h6⟩⟩

theorem walk_loop_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (c.widening c.ann) π) {K : Key} (hT : ∀ n, RowsTyped c (K.take n))
    {steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)} :
    ∀ (n : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
      (k i : Usize) (wps : List Usize), i.val = n → At nodes c (wide c) R E id.val π pi W heap ps →
      Fit heap 8 → WayRep heap K steps.val → n ≤ steps.val.length →
      IxRep W.walk_index wps → (∀ m st, m < n → steps.val[m]? = some st → st.1 ∉ wps) →
      (∃ p0 wk, wps[k.val]? = some p0 ∧ W.walks.val[k.val]? = some wk ∧
        PathRep heap p0.val (K.take (K.length - n)) ∧
        WalkRep nodes heap ps W.ways (c.widening c.ann) (K.take (K.length - n)) wk) →
      eval.query.world.try_walk_loop0
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
        W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
        W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals W.global_sets heap () k steps i
        ⦃ r => Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun k' ps' =>
          Walked nodes c r.2.1 r.2.2.1 K k' ps' ⦄ := by
  have hbig := usize_big
  intro n
  induction n with
  | zero =>
    intro W heap ps k i wps hi A hfit hway hle hix hnot ⟨p0, wk, hp0, hk, hpath, hwk⟩
    unfold eval.query.world.try_walk_loop0
    rw [loop.eq_def]
    refine spec_bind ?_ (fun _ h => h)
    dsimp only
    unfold eval.query.world.try_walk_loop0.body
    have hlt : ¬ (i > 0#usize) := by rw [usize_pos_iff]; omega
    simp only [hlt, ↓reduceIte, spec_ok]
    simp only [Nat.sub_zero, List.take_length] at hwk
    exact A.ok ⟨hfit, wk, hk, hwk⟩
  | succ n ih =>
    intro W heap ps k i wps hi A hfit hway hle hix hnot ⟨p0, wk, hp0, hk, hpath, hwk⟩
    unfold eval.query.world.try_walk_loop0
    rw [loop.eq_def]
    refine spec_bind ?_ (fun _ h => h)
    dsimp only
    unfold eval.query.world.try_walk_loop0.body
    have hgt : i > 0#usize := by rw [usize_pos_iff]; omega
    simp only [hgt, ↓reduceIte]
    obtain ⟨i3, hi3, hi3v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
    rw [hi3, bind_ok]
    have hi3' : i3.val = n := by simp at hi3v; omega
    refine spec_bind (world_room_spec (W := W) A.known.core) ?_
    intro r hr
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      subst hr
      rfl
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hfit0 : Fit heap 0 := hr.1
    obtain ⟨st, hst⟩ : ∃ st, steps.val[n]? = some st :=
      ⟨_, List.getElem?_eq_getElem (show n < steps.val.length by omega)⟩
    rw [HeapSpec.vec_index_ok (by rw [hi3']; exact hst), bind_ok]
    obtain ⟨p2, before, s⟩ := st
    obtain ⟨h1, h2, h3, ⟨g, hg, hsg⟩, -, -⟩ := hway.2 n _ hst
    dsimp only at h1 h2 h3 hsg
    simp only [uncurry]
    obtain rfl : before = p0 :=
      UScalar.eq_of_val_eq (given_pathRep_inj A.known.wf h2 hpath)
    have hKl := hway.1
    have htake : K.take (K.length - (n + 1)) ++ [g] = K.take (K.length - n) := by
      rw [show K.length - n = (K.length - (n + 1)) + 1 by omega, List.take_add_one, hg]
      rfl
    have HW := A.walks_same (.refl W) hix
    refine spec_bind (walk_step_spec hS hrep A (hfit0.mono (by omega)) hnl HW hpath
      (List.mem_of_getElem? hp0) hsg (by rw [htake]; exact hT _) hk hwk) ?_
    rintro ⟨r, W1, heap1, ⟨⟩⟩ hr1
    simp only [uncurry]
    cases r with
    | Err x =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr1.err
    | Ok wk1 =>
    conv => lhs; simp only [bind_ok,Lemma_irEvalPathsPathBuffer.register,Lemma_irPlanTypingSlot.store,
                        Std.bind_assoc,uncurry,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨ps1, n1, M1, K1, hg1, hsame, hwk1⟩ := hr1
    dsimp only at M1 K1 hg1 hsame hwk1
    rw [htake] at hwk1
    have A1 := A.next M1 K1
    have hfit1 : Fit heap1 5 := by simpa using hfit0.grew hg1
    have HW1 := A1.walks_same hsame hix
    have hlen := walks_length HW1
    have hlen' : heap1.cells.val.length ≤ heapRoom + 5 := hfit1
    have hnew : p2 ∉ wps := hnot n _ (by omega) hst
    refine spec_bind (ix_insert HW1.1 p2 (alloc.vec.Vec.len W1.walks) hnew (by omega)
      (by simpa using HW1.2.1)) ?_
    rintro ⟨_, ix'⟩ ⟨-, hix'⟩
    dsimp only at hix'
    have hwl : W1.walks.val.length = wps.length := HW1.2.1
    refine spec_bind (alloc.vec.Vec.push_spec W1.walks wk1 (by omega)) ?_
    intro v hv
    rw [spec_ok]
    have h1' := Lemma.Link.HeapSpec.pathRep_mono hg1.1 h1
    have HW2 := walks_push HW1 hix' h1' hwk1 (fun o s' hc => by
      rw [hg1.1.cell h3] at hc
      cases hc
      exact List.mem_of_getElem? hp0)
    rw [← hv] at HW2
    obtain ⟨M2, A2⟩ := A1.with_walks HW2
    refine spec_mono (ih { W1 with walk_index := ix', walks := v } heap1 ps1
      (alloc.vec.Vec.len W1.walks) i3 (wps ++ [p2]) hi3' A2 (hfit1.mono (by omega))
      (wayRep_mono hg1.1 hway) (by omega) hix' ?_ ⟨p2, wk1, ?_, ?_, h1', hwk1⟩) ?_
    · intro m st' hm hst' hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnot m st' (by omega) hst' hmem
      · rw [List.mem_singleton] at hmem
        have := hway.lt (n - m - 1) m st' _ hst'
          (by rw [show m + (n - m - 1) + 1 = n by omega]; exact hst)
        rw [hmem] at this
        exact lt_irrefl _ this
    · simp [hwl]
    · rw [hv]; simp
    · intro r hr
      exact hr.after (M1.trans M2)

/-- **`World::walk`**: the walk along a path whose lists of rows are typed. -/
theorem walk_spec (hS : Setup c c.ann) (hrep : c.Fits)
    (A : At nodes c (wide c) R E id.val π pi W heap ps) (hnl : ¬ LeafW (c.widening c.ann) π) {K : Key}
    (hT : ∀ n, RowsTyped c (K.take n)) {path : Usize} (hpath : PathRep heap path.val K) :
    Link.WorldStorage.directWalk W heap path ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2 fun k ps' =>
        Walked nodes c r.2.1 r.2.2 K k ps' ⦄ := by
  have hbig := usize_big
  have hca := (A.env (stage_wide hS)).agree
  unfold Link.WorldStorage.directWalk
  refine spec_bind (Pₘ := fun r => Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun k ps' =>
        Walked nodes c r.2.1 r.2.2.1 K k ps') ?_ ?_
  case refine_2 =>
    rintro ⟨v,u,g,⟨⟩⟩ post
    exact (spec_ok _).mpr post
  unfold eval.query.world.try_walk
  refine spec_bind (world_room_spec A.known.core) ?_
  intro r hr
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr
    rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hfit : Fit heap 0 := hr.1
  obtain ⟨wps, HW⟩ := A.walks
  refine spec_bind (ix_get HW.1 0#usize) ?_
  intro o ho
  have follow : ∀ (ix : eval.paths.PathIndex) (v : alloc.vec.Vec eval.query.world.Walk)
      (heap1 : eval.heap.Heap) (wps' : List Usize), Grew nodes heap heap1 1 →
      0#usize ∈ wps' → WalksRep nodes heap1 ps W.ways (c.widening c.ann) ix v.val wps' →
      ∃ k steps, eval.paths.ascend_to_known Lemma_irEvalPathsPathBuffer heap1 ix 0#usize path () =
        ok (.Ok (k,steps),()) ∧ (eval.query.world.try_walk_loop0
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
      W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
      W.gives W.stack W.paths W.named W.met W.ways ix v W.globals W.global_sets heap1 () k steps steps.len) ⦃ r => Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun k ps' =>
        Walked nodes c r.2.1 r.2.2.1 K k ps' ⦄ := by
    intro ix v heap1 wps' hg h0 HW'
    obtain ⟨M1, A1⟩ := A.grew hg
    obtain ⟨M2, A2⟩ := A1.with_walks HW'
    obtain ⟨⟨res,⟨⟩⟩,run,ok⟩ := spec_imp_exists (ascend_spec directPaths (state := ()) trivial
      hg.2.1 (· ∈ wps') (fun p i => wps'[i.val]? = some p) (ix_get HW'.1) h0 path K
      (Lemma.Link.HeapSpec.pathRep_mono hg.1 hpath) heap1.cells.property)
    rcases res with ⟨⟨k,steps⟩⟩ | err
    case Err => exact False.elim ok
    obtain ⟨-, -, hway, hnot, p0, hp0, hpr, -⟩ := ok
    refine ⟨k,steps,run,?_⟩
    have hkl : k.val < v.val.length := by
      rw [HW'.2.1]; exact (List.getElem?_eq_some_iff.mp hp0).1
    have hk := List.getElem?_eq_getElem hkl
    obtain ⟨Q, hQ, hwk⟩ := HW'.2.2.1 _ _ _ hp0 hk
    obtain rfl := Lists.pathFun hQ _ hpr
    refine spec_mono (walk_loop_spec hS hrep hnl hT (steps := steps) steps.val.length
      { W with walk_index := ix, walks := v } heap1 ps k (alloc.vec.Vec.len steps) wps' (by simp) A2
      ((hfit.grew hg).mono (by omega)) hway le_rfl HW'.1
      (fun m st _ hm => hnot st (List.mem_of_getElem? hm)) ⟨p0, _, hp0, hk, hpr, hwk⟩) ?_
    intro r hr
    exact hr.after (M1.trans M2)

  cases o with
  | some i =>
      obtain ⟨k,steps,run,result⟩ := follow W.walk_index W.walks heap wps
        ((Grew.refl A.known.wf).mono (by omega)) (List.mem_of_getElem? ho) HW
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        run,uncurry,bind_ok,eval.query.astep.lists.allocated]
      exact result
  | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
        Lemma_irEvalStepsApplicationBuffer.instance,Lemma_irEvalPathsPathBuffer.register,
        Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
      have h0 : PathRep heap (0#usize).val [] := .nil A.known.wf.1
      obtain ⟨root, heap1, hmk, hext, hlen, hwf, hroot, hsm⟩ := Machine.make_instance_small
        (Machine.gvInternAt_of A.exprs) A.known.wf (by unfold Fit at hfit; omega)
        A.known.core.small hca.prog.2.2.1 h0
      rw [hmk, bind_ok]
      have hg : Grew nodes heap heap1 1 := ⟨hext, hwf, hlen, fun _ => hsm⟩
      have HW1 := WorldMono.walksRep_mono hext HW
      have hwl := walks_length HW
      unfold Fit at hfit
      refine spec_bind (ix_insert HW.1 0#usize (alloc.vec.Vec.len W.walks) ho (by omega)
        (by simpa using HW.2.1)) ?_
      rintro ⟨_, ix'⟩ ⟨-, hix'⟩
      dsimp only at hix'
      have hl := HW.2.1
      refine spec_bind (alloc.vec.Vec.push_spec W.walks _ (by omega)) ?_
      intro v hv
      have ready : WalksRep nodes heap1 ps W.ways (c.widening c.ann) ix' v.val
          (wps ++ [0#usize]) := by
        rw [hv]
        have hz := A.known.core.wayZero
        refine walks_push HW1 hix' (Lemma.Link.HeapSpec.pathRep_mono hext h0)
          ⟨Or.inr ⟨_, _, [], rfl, .root, hroot, hz.congr (by simp)⟩,
            hz.congr fun σ => ⟨False.elim, Walk.listsOnWay_nil⟩⟩ fun o s hc => ?_
        have h00 : heap1.cells.val[(0#usize).val]? = some .PathEnd := hext.cell A.known.wf.1
        rw [h00] at hc
        cases hc
      obtain ⟨k,steps,run,result⟩ := follow ix' v heap1 _ hg (by simp) ready
      simp only [run,uncurry,bind_ok]
      exact result

/-- The lists of rows on the way along a key with a site are typed. -/
theorem rowsTyped_of_site (hS : Setup c c.ann) {K : Key} {d : Nat}
    (hs : Site c.prog c.evidence K d) (n : Nat) : RowsTyped c (K.take n) := by
  intro P l j hP I rs D m hi hD hm
  have hK : K = P ++ [.label l, .position j] ++ K.drop n := by rw [hP, List.take_append_drop]
  obtain ⟨d', hd'⟩ := RKP.site_row_prefix hs P l j _ hK
  obtain ⟨d0, D0, m0, h0, hD0, hm0, hty⟩ := FramesSitedProof.site_row_inv c.sitesRight ((c.sitesRight _ _).mpr hd')
  have h1 := Walk.ainst_site (planned_of hS) hS.intake hi
  rw [show c.evidence.site P = some I.definition from h1] at h0
  cases h0
  rw [hD] at hD0
  cases hD0
  rw [hm] at hm0
  cases hm0
  exact ⟨d', hty⟩

end Lemma.Link.WorldEnsure
