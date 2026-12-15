module
public import Proofs.Apply.Rule
public import Proofs.Steps.GrowS1

/-! sl-run-13: the cells the rule of `apply` adds, relative to the objects it interns
(`StepRefinesGrow.apply`): the paths of the frame's instance with the application and with each
of the positions of the frame, the pending thunk of each argument, the instance and its value
(`GrowObjs.apply`), and no other cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Machine
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- `Heap::intern` of a draft, with the case of its cells (the same heap, or one cell more at the
id). -/
theorem intern_grew_case {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (d : eval.heap.Draft) (hwf : WfHeap nodes heap) (hwe : HeapSpec.NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : ∀ j ∈ HeapSpec.draftParts d, j < heap.cells.val.length) (hd : HeapSpec.DraftValid heap d)
    (hr : HeapSpec.DraftInRange nodes.length d) (hk : HeapSpec.KeysFit d)
    (hs : HeapSpec.DraftSmall heap.cells.val.length d) :
    eval.heap.Heap.intern heap d ⦃ r => Grew nodes heap r.2 1 ∧
      (∃ c, r.2.cells.val[r.1.val]? = some c ∧ eval.heap.view r.2 c = ok d) ∧
      (r.2 = heap ∨ ∃ c, r.2.cells.val = heap.cells.val ++ [c] ∧
        r.1.val = heap.cells.val.length) ⦄ := by
  obtain ⟨id, heap', hint, hext, hwf', hlen, hcell, -, hcase⟩ :=
    HeapSpec.heap_intern_spec heap d hwf hwe hroom hd hp hr hk
  rw [hint, spec_ok]
  exact ⟨⟨hext, hwf', hlen, fun h => HeapSpec.cellsSmall_intern h hs hcell hcase⟩, hcell, hcase⟩

/-- `path_push` of a key of `S`: no cell relative to `S`. -/
theorem path_push_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap} {p : Usize}
    {s : eval.heap.Seg} {k : Key} {g : Segment} {S : List SObj}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) (hS : SObj.key (k ++ [g]) ∈ S) :
    eval.cells.path_push heap p s ⦃ r => Grew nodes heap r.2 1 ∧
      PathRep r.2 r.1.val (k ++ [g]) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.path_push
  apply spec_mono (intern_grew_case heap (.PathPush p s) hw (fun h => False.elim h) hr
    (by simpa [HeapSpec.draftParts] using Lists.path_lt hp) trivial trivial trivial trivial)
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : PathRep r.2 r.1.val (k ++ [g]) :=
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lists.pathMono hg.1 hp, hs⟩
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .key (k ++ [g])) hrep hS⟩

/-- `thunk_pending` of a thunk of `S`: no cell relative to `S`. -/
theorem thunk_pending_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap) (e f : Usize)
    (x : Expr) (Φ : Frame) {S : List SObj} (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap f.val Φ)
    (hS : SObj.thunk (.pending x Φ) ∈ S) :
    eval.cells.thunk_pending heap e f ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2 r.1.val (.pending x Φ) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.thunk_pending
  apply spec_mono (intern_grew_case heap (.Pending e f) hwf (fun _ => hprog) hroom
    (by simpa [HeapSpec.draftParts] using Lists.frame_lt hf) trivial (Lists.expr_lt he) trivial
    trivial)
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : ThunkRep nodes r.2 r.1.val (.pending x Φ) :=
    (HeapSpec.thunkRep_iff_view hc hv).mpr ⟨he, Lists.frameMono hg.1 hf⟩
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .thunk (.pending x Φ)) hrep hS⟩

/-- `make_instance` of an instance of `S`: no cell relative to `S`. -/
theorem make_instance_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap} {d p : Usize}
    {args : alloc.vec.Vec eval.heap.Arg} {dl : Nat} {k : Key} {al : List (Nat × Thunk)}
    {S : List SObj} (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k)
    (ha : InstArgsRep nodes heap args.val al) (hal : args.val.length ≤ 2 ^ 28)
    (hS : SObj.inst (.mk dl k al) ∈ S) :
    eval.cells.make_instance heap d p args ⦃ r => Grew nodes heap r.2 1 ∧
      InstanceRep nodes r.2 r.1.val (.mk dl k al) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.make_instance
  have hlt := Lists.path_lt hp
  apply spec_mono (intern_grew_case heap (.Instance d p (alloc.vec.Vec.deref args)) hw
    (fun h => False.elim h) hr
    (by
      intro j hj
      simp only [HeapSpec.draftParts, List.mem_cons, s1_deref_val] at hj
      rcases hj with rfl | hj
      · exact hlt
      · exact instArgs_lt ha j hj)
    trivial trivial trivial
    (by simpa [HeapSpec.DraftSmall, s1_deref_val] using hal))
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : InstanceRep nodes r.2 r.1.val (.mk dl k al) :=
    (HeapSpec.instanceRep_iff_view hc hv).mpr ⟨hd, Lists.pathMono hg.1 hp, by
      simpa [s1_deref_val] using
        HeapSpec.instArgsRep_mono (HeapSpec.nodesMono_refl nodes) hg.1 ha⟩
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .inst (.mk dl k al)) hrep hS⟩

/-- `value_inst` of a value of `S`: no cell relative to `S`. -/
theorem value_inst_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap) (i : Usize)
    (I : Instance) {S : List SObj} (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hi : InstanceRep nodes heap i.val I)
    (hS : SObj.val (.inst I) ∈ S) :
    eval.cells.value_inst heap i ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val (.inst I) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.value_inst
  apply spec_mono (intern_grew_case heap (.Inst i) hwf (fun h => False.elim h) hroom
    (by simpa [HeapSpec.draftParts] using Lists.instance_lt hi) trivial trivial trivial trivial)
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : ValueRep nodes r.2 r.1.val (.inst I) :=
    (HeapSpec.valueRep_iff_view hc hv).mpr (Lists.instanceMono hg.1 hi)
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .val (.inst I)) hrep hS⟩

/-- The positions loop of `apply`, relative to the paths it pushes. -/
theorem apply_loop0_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (positions : alloc.vec.Vec Usize) (pl : List Nat)
    (hpl : List.Forall₂ NatRep positions.val pl) (k0 : Key) {S : List SObj}
    (hS : ∀ i ≤ pl.length, SObj.key (k0 ++ (pl.take i).map Segment.position) ∈ S)
    (hlen : heap0.cells.val.length + pl.length < Usize.max)
    (heap : eval.heap.Heap) (path : Usize) (j : Usize) (hj : j.val ≤ pl.length)
    (hg : Grew nodes heap0 heap j.val) (hgS : Grow nodes S 0 heap0 heap)
    (hp : PathRep heap path.val (k0 ++ (pl.take j.val).map Segment.position)) :
    eval.steps.step_apply_loop0 heap path positions j ⦃ r => Grew nodes heap0 r.1 pl.length ∧
      Grow nodes S 0 heap0 r.1 ∧ PathRep r.1 r.2.val (k0 ++ pl.map Segment.position) ⦄ := by
  have hlp : positions.val.length = pl.length := hpl.length_eq
  unfold eval.steps.step_apply_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => pl.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ pl.length ∧ Grew nodes heap0 q.1 q.2.2.val ∧
      Grow nodes S 0 heap0 q.1 ∧
      PathRep q.1 q.2.1.val (k0 ++ (pl.take q.2.2.val).map Segment.position))
  · rintro ⟨h1, p1, k⟩ ⟨hk, hgp, hgS1, hpp⟩
    simp only at hk hgp hgS1 hpp ⊢
    unfold eval.steps.step_apply_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len positions
    · have hlt' : k.val < pl.length := by
        have := alloc.vec.Vec.len_val positions
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hkp : k.val < positions.val.length := by omega
      have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions k
          = ok positions.val[k.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          List.getElem?_eq_getElem hkp]
      rw [hx]
      simp only [bind_ok]
      have hrep : NatRep positions.val[k.val] pl[k.val] := by
        have := List.forall₂_iff_get.mp hpl
        exact this.2 k.val hkp hlt'
      have hl1 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hgp.2.2.1
        omega
      have hmap : (pl.take (k.val + 1)).map Segment.position =
          (pl.take k.val).map Segment.position ++ [Segment.position pl[k.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', List.map_append]
        simp
      have hSk : SObj.key ((k0 ++ (pl.take k.val).map Segment.position) ++
          [Segment.position pl[k.val]]) ∈ S := by
        rw [List.append_assoc, ← hmap]
        exact hS (k.val + 1) (by omega)
      step with path_push_grow hgp.2.1 hl1 hpp (s := .Position positions.val[k.val])
        (g := .position pl[k.val]) (by simpa [SegRep] using hrep) hSk as ⟨p2, h2, hg2, hp2, hgS2⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, grow_trans hgS1 hgS2, ?_, by omega⟩
      rw [hk', hmap, ← List.append_assoc]
      exact hp2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = pl.length := by
        have := alloc.vec.Vec.len_val positions
        scalar_tac
      rw [this, List.take_length] at hpp
      rw [this] at hgp
      exact ⟨hgp, hgS1, hpp⟩
  · exact ⟨hj, hg, hgS, hp⟩

/-- The arguments loop of `apply`, relative to the thunks it interns. -/
theorem apply_loop1_grow {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (frame : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr)) (Φ : Frame)
    {S : List SObj} (hS : ∀ a ∈ ars, SObj.thunk (.pending a.2 Φ) ∈ S)
    (hprog : WfExprs nodes) (hlen : heap0.cells.val.length + args.val.length < Usize.max)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hars : ArgsRep nodes args.val ars)
    (heap : eval.heap.Heap) (arguments : alloc.vec.Vec eval.heap.Arg) (a : Usize)
    (ha : a.val ≤ args.val.length) (hg : Grew nodes heap0 heap a.val)
    (hgS : Grow nodes S 0 heap0 heap)
    (hth : InstArgsRep nodes heap arguments.val
      ((ars.take a.val).map fun x => (x.1, Thunk.pending x.2 Φ))) :
    eval.steps.step_apply_loop1 heap frame args arguments a ⦃ r =>
      Grew nodes heap0 r.1 args.val.length ∧ Grow nodes S 0 heap0 r.1 ∧
      InstArgsRep nodes r.1 r.2.val (ars.map fun x => (x.1, Thunk.pending x.2 Φ)) ⦄ := by
  have hfa := List.forall₂_iff_get.mp (argsRep_forall₂ hars)
  have hlen' : args.val.length = ars.length := hfa.1
  unfold eval.steps.step_apply_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.heap.Arg × Usize) =>
      args.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ args.val.length ∧ Grew nodes heap0 q.1 q.2.2.val ∧
      Grow nodes S 0 heap0 q.1 ∧
      InstArgsRep nodes q.1 q.2.1.val
        ((ars.take q.2.2.val).map fun x => (x.1, Thunk.pending x.2 Φ)))
  · rintro ⟨hp, c, k⟩ ⟨hk, hgp, hgS1, hc⟩
    simp only at hk hgp hgS1 hc ⊢
    unfold eval.steps.step_apply_loop1.body
    dsimp only
    by_cases hlt : k < Slice.len args
    · have hlt' : k.val < args.val.length := by
        have := Slice.len_val args
        scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [slice_index_ok args k _ (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hkx : k.val < ars.length := by omega
      have hrel := hfa.2 k.val hlt' hkx
      have hl1 : hp.cells.val.length + 2 ≤ Usize.max := by have := hgp.2.2.1; omega
      have hΦ' := Lists.frameMono hgp.1 hΦ
      have hpd := thunk_pending_grow hp args.val[k.val].expr frame ars[k.val].2 Φ hgp.2.1
        hprog hl1 hrel.2 hΦ' (hS _ (List.getElem_mem hkx))
      step with hpd as ⟨i3, h2, hg2, hpt, hgS2⟩
      have hl3 : c.val.length < Usize.max := by
        have := instArgs_length hc
        simp only [List.length_map, List.length_take] at this
        omega
      step as ⟨c', hc'⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, grow_trans hgS1 hgS2, ?_, by omega⟩
      have hmono := HeapSpec.instArgsRep_mono (HeapSpec.nodesMono_refl nodes) hg2.1 hc
      have hs := instArgs_snoc hmono (x := ({ label := args.val[k.val].label, thunk := i3 } :
        eval.heap.Arg)) hrel.1 hpt
      have hmap : (ars.take (k.val + 1)).map (fun x => (x.1, Thunk.pending x.2 Φ)) =
          (ars.take k.val).map (fun x => (x.1, Thunk.pending x.2 Φ)) ++
            [(ars[k.val].1, Thunk.pending ars[k.val].2 Φ)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkx, List.map_append]
        simp
      rw [hk', hmap, hc']
      exact hs
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = args.val.length := by
        have := Slice.len_val args
        scalar_tac
      rw [this, hlen', List.take_length] at hc
      rw [this] at hgp
      exact ⟨hgp, hgS1, hc⟩
  · exact ⟨ha, hg, hgS, hth⟩

/-- **The rule of `apply`, relative to the objects it interns.** -/
theorem step_apply_grow {nodes : List ir.program.Node}
    (heap : eval.heap.Heap) (place : eval.outcome.Place) (f n : Usize)
    (args : Slice ir.program.Argument) (fl nl : Nat) (ars : List (Nat × Expr)) (Φ : Frame)
    {S : List SObj} (hS : ∀ x ∈ GrowObjs.apply ⟨Φ, .apply fl nl ars⟩, x ∈ S)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length + args.val.length + Φ.positions.length + 4 < Usize.max)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hf : NatRep f fl) (hn : NatRep n nl) (hars : ArgsRep nodes args.val ars)
    (hal : args.val.length ≤ 2 ^ 28) :
    eval.steps.step_apply heap place f n args ⦃ r => Grow nodes S 0 heap r.2 ⦄ := by
  have hk : ∀ i ≤ Φ.positions.length, SObj.key (Φ.instance.path ++ [.application nl] ++
      (Φ.positions.take i).map Segment.position) ∈ S := fun i hi =>
    hS _ (by
      simp only [GrowObjs.apply]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)))
  have hth : ∀ a ∈ ars, SObj.thunk (.pending a.2 Φ) ∈ S := fun a ha =>
    hS _ (by
      simp only [GrowObjs.apply]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
  have hi : SObj.inst (OutcomeChain.appInstW Φ fl nl ars) ∈ S :=
    hS _ (by simp [GrowObjs.apply])
  have hv : SObj.val (.inst (OutcomeChain.appInstW Φ fl nl ars)) ∈ S :=
    hS _ (by simp [GrowObjs.apply])
  unfold eval.steps.step_apply
  step with gv_frame_instance hΦ as ⟨inst, hinst⟩
  step with gv_instance_path hinst as ⟨p0, hp0⟩
  step with path_push_grow hwf (by omega) hp0 (s := .Application n) (g := .application nl)
    (by simpa [SegRep] using hn) (by simpa using hk 0 (by omega)) as ⟨p1, h1, hg1, hp1, hgS1⟩
  have hΦ1 := Lists.frameMono hg1.1 hΦ
  step with frame_positions_spec hg1.2.1 (by have := hg1.2.2.1; omega) hΦ1 as ⟨ps, hps⟩
  have hl1 : h1.cells.val.length ≤ heap.cells.val.length + 1 := hg1.2.2.1
  have hloop0 := apply_loop0_grow h1 ps Φ.positions hps (Φ.instance.path ++ [.application nl])
    hk (by omega) h1 p1 0#usize (by simp) ((Grew.refl hg1.2.1).mono (by simp))
    (grow_refl _ _ _) (by simpa using hp1)
  step with hloop0 as ⟨h2, p2, hg2, hgS2, hp2⟩
  have hΦ2 := Lists.frameMono (HeapSpec.heapExtends_trans hg1.1 hg2.1) hΦ
  have hl2 : h2.cells.val.length ≤ h1.cells.val.length + Φ.positions.length := hg2.2.2.1
  have hloop1 := apply_loop1_grow h2 place.frame args ars Φ hth hprog (by omega) hΦ2 hars h2
    (alloc.vec.Vec.new eval.heap.Arg) 0#usize (by simp) ((Grew.refl hg2.2.1).mono (by simp))
    (grow_refl _ _ _) (by simpa [alloc.vec.Vec.new] using InstArgsRep.nil)
  step with hloop1 as ⟨h3, arguments, hg3, hgS3, hargs⟩
  have hl3 : h3.cells.val.length ≤ h2.cells.val.length + args.val.length := hg3.2.2.1
  have hinst3 := Lists.instanceMono
    (HeapSpec.heapExtends_trans hg1.1 (HeapSpec.heapExtends_trans hg2.1 hg3.1)) hinst
  have hp3 := Lists.pathMono hg3.1 hp2
  have hal3 : arguments.val.length ≤ 2 ^ 28 := by
    rw [instArgs_length hargs, List.length_map, ← (argsRep_forall₂ hars).length_eq]
    exact hal
  step with make_instance_grow hg3.2.1 (by omega) hf hp3 hargs hal3 hi as
    ⟨made, h4, hg4, hmade, hgS4⟩
  have hl4 : h4.cells.val.length ≤ h3.cells.val.length + 1 := hg4.2.2.1
  step with value_inst_grow h4 made _ hg4.2.1 (by omega) hmade hv as ⟨v, h5, hg5, hv5, hgS5⟩
  exact grow_trans (grow_trans (grow_trans (grow_trans hgS1 hgS2) hgS3) hgS4) hgS5

end Lemma.Link.Apply

namespace Lemma.Link

open Lemma.Ir

/-- **`apply` interns its paths, the thunks of its arguments, its instance and its value, and adds
no other cell.** -/
theorem stepGrow_apply : StepRefinesGrow.apply := by
  rintro ctx heap c L memo es place π henv hπ hfam - hhas hE s heap' hstep S hS
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | apply fl nl ars =>
    have hh : c.prog.HasExpr (.apply fl nl ars) := by
      rcases hhas with h | ⟨m, u, h⟩
      · exact h
      · cases h
    have hwe : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
    have hwf : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
    have hroomE := henv.2.2.2.2.2.2.2.1
    unfold HeapRoom at hroomE
    have hR := henv.2.2.1
    have hcnt := Apply.counted_expr hR hh
    have harsl : ars.length < nameLimit := by
      have := hcnt.1
      simpa [Expr.parts] using this
    have hpos : Φ.positions.length < nameLimit := hE.positions _ _ _ rfl
    cases hex with
    | @apply i d n args _ _ _ hn hd hnn ha =>
      have hal : args.val.length = ars.length := by
        have := Apply.argsRep_forall₂ ha
        exact this.length_eq
      have hlen : heap.cells.val.length + (alloc.vec.Vec.deref args).val.length +
          Φ.positions.length + 4 < Usize.max := by
        rw [s1_deref_val]
        unfold nameLimit at harsl hpos
        omega
      obtain ⟨⟨s1, heap1⟩, hrun, hgS⟩ := s1_spec_exists
        (Apply.step_apply_grow heap place d n (alloc.vec.Vec.deref args) fl nl ars Φ
          (fun x hx => hS x hx) hwf hwe (by simpa using hlen) hfr hd hnn
          (by simpa [s1_deref_val] using ha)
          (by
            rw [s1_deref_val, hal]
            simpa [Expr.parts] using hR.1.2.2.1.2.2.2.2.2.2.2.1 _ hh))
      have hexec : eval.steps.step ctx heap memo place 0#usize = ok (s1, heap1) := by
        unfold eval.steps.step
        rw [f1_node_index ctx place _ hn]
        simp only [bind_ok]
        exact hrun
      rw [s1_heap_of_exec hexec hstep]
      exact hgS
  | _ => exact absurd hfam (by simp [Fam.apply])

end Lemma.Link
