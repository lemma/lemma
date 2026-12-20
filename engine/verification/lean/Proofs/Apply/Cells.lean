module
public import Proofs.Steps.ListsStepList
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenArg
public import Proofs.Steps.StepKit
public import Proofs.Machine.Intern
public import Proofs.Steps.StepRaise

/-! The cells that the rule of `apply` makes: a path with the application and the
positions, a thunk for each argument, the instance, and its value. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Apply

open Lemma.Ir Lemma.Link Lemma.Link.Lists Lemma.Machine

theorem path_push_grew {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) :
    eval.cells.path_push heap p s ⦃ r => Grew nodes heap r.2 1 ∧
      PathRep r.2 r.1.val (k ++ [g]) ⦄ := by
  unfold eval.cells.path_push
  have hlt := Lemma.Link.PathRep.lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, -⟩ :=
    hI heap (.PathPush p s) hw hr (by simpa [HeapSpec.draftParts] using hlt) trivial trivial trivial
  rw [hint]
  simp only [spec_ok]
  exact ⟨⟨hext, hwf, hlen, fun hcs => HeapSpec.cellsSmall_intern hcs
    (show HeapSpec.DraftSmall heap.cells.val.length (.PathPush p s) from trivial) ⟨c, hc, hv⟩ hcase⟩,
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lemma.Link.HeapSpec.pathRep_mono hext hp, hs⟩⟩

theorem instArgs_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {a : List eval.heap.Arg} {b : List (Nat × Thunk)} (h : InstArgsRep nodes heap a b) :
    ∀ x ∈ a.map (·.thunk.val), x < heap.cells.val.length := by
  induction a generalizing b with
  | nil => simp
  | cons y ys ih =>
    cases h with
    | cons hl ht hr =>
      intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lemma.Link.ThunkRep.lt ht
      · exact ih hr x hx

/-- An instance with arguments. -/
theorem make_instance_grew {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {d p : Usize} {args : alloc.vec.Vec eval.heap.Arg} {dl : Nat} {k : Key}
    {al : List (Nat × Thunk)}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k)
    (ha : InstArgsRep nodes heap args.val al) (hal : args.val.length ≤ partRoom) :
    eval.cells.make_instance heap d p args ⦃ r => Grew nodes heap r.2 1 ∧
      InstanceRep nodes r.2 r.1.val (.mk dl k al) ⦄ := by
  unfold eval.cells.make_instance
  have hlt := Lemma.Link.PathRep.lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, -⟩ :=
    hI heap (.Instance d p (alloc.vec.Vec.deref args)) hw hr
      (by
        intro j hj
        simp only [HeapSpec.draftParts, List.mem_cons, Lemma.Proofs.deref_val] at hj
        rcases hj with rfl | hj
        · exact hlt
        · exact instArgs_lt ha j hj)
      trivial trivial trivial
  rw [hint]
  simp only [spec_ok]
  exact ⟨⟨hext, hwf, hlen, fun hcs => HeapSpec.cellsSmall_intern hcs
    (show HeapSpec.DraftSmall heap.cells.val.length (.Instance d p (alloc.vec.Vec.deref args)) by
      simpa [HeapSpec.DraftSmall, Lemma.Proofs.deref_val] using hal) ⟨c, hc, hv⟩
      hcase⟩,
    (HeapSpec.instanceRep_iff_view hc hv).mpr ⟨hd, Lemma.Link.HeapSpec.pathRep_mono hext hp, by
      simpa [Lemma.Proofs.deref_val] using
        HeapSpec.instArgsRep_mono (HeapSpec.nodesMono_refl nodes) hext ha⟩⟩


theorem binds_positions {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {bs : List eval.heap.Bind} {bl : List ((Thunk × Nat) × Expr)}
    (h : List.Forall₂ (S1BindRep nodes heap) bs bl) :
    List.Forall₂ WordRep (bs.map (·.position)) (bl.map (·.1.2)) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx.2.1 ih

theorem frame_positions_loop_spec (binds : alloc.vec.Vec eval.heap.Bind)
    (positions : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ binds.val.length)
    (hk : positions.val.length ≤ i.val) :
    eval.cells.frame_positions_loop binds positions i ⦃ r =>
      r.val = positions.val ++ (binds.val.drop i.val).map (·.position) ⦄ := by
  unfold eval.cells.frame_positions_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      binds.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ binds.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val ++ (binds.val.drop q.2.val).map (·.position) =
        positions.val ++ (binds.val.drop i.val).map (·.position))
  · rintro ⟨kp, j⟩ ⟨hj, hl, hq⟩
    simp only at hj hl hq ⊢
    unfold eval.cells.frame_positions_loop.body
    by_cases hlt : j < alloc.vec.Vec.len binds
    · have hlt' : j.val < binds.val.length := by
        have := alloc.vec.Vec.len_val binds
        scalar_tac
      simp only [hlt, ↓reduceIte]
      have hx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Bind) binds j
          = ok binds.val[j.val] := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          List.getElem?_eq_getElem hlt']
      rw [hx]
      simp only [bind_ok]
      have hlen : kp.val.length < Usize.max := by
        have : binds.val.length ≤ Usize.max := binds.property
        omega
      step as ⟨kp', hkp'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
      rw [hj', hkp', ← hq, List.drop_eq_getElem_cons hlt']
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = binds.val.length := by
        have := alloc.vec.Vec.len_val binds
        scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hk, rfl⟩

theorem frame_positions_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Usize}
    {Φ : Frame} (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length < Usize.max)
    (h : FrameRep nodes heap f.val Φ) :
    eval.cells.frame_positions heap f ⦃ r => List.Forall₂ WordRep r.val Φ.positions ⦄ := by
  unfold eval.cells.frame_positions
  step with s1_frame_binds hwf hroom h as ⟨bs, hbs⟩
  have := frame_positions_loop_spec bs (alloc.vec.Vec.new Usize) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new])
  refine spec_mono this (fun r hr => ?_)
  rw [hr]
  simpa [alloc.vec.Vec.new, Frame.positions] using binds_positions hbs


theorem apply_loop0_spec {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    (heap0 : eval.heap.Heap) (positions : alloc.vec.Vec Usize) (pl : List Nat)
    (hpl : List.Forall₂ WordRep positions.val pl) (k0 : Key)
    (hlen : heap0.cells.val.length + pl.length < Usize.max)
    (heap : eval.heap.Heap) (path : Usize) (j : Usize) (hj : j.val ≤ pl.length)
    (hg : Grew nodes heap0 heap j.val)
    (hp : PathRep heap path.val (k0 ++ (pl.take j.val).map Segment.position)) :
    eval.steps.step_apply_loop0 heap path positions j ⦃ r => Grew nodes heap0 r.1 pl.length ∧
      PathRep r.1 r.2.val (k0 ++ pl.map Segment.position) ⦄ := by
  have hlp : positions.val.length = pl.length := hpl.length_eq
  unfold eval.steps.step_apply_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => pl.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ pl.length ∧ Grew nodes heap0 q.1 q.2.2.val ∧
      PathRep q.1 q.2.1.val (k0 ++ (pl.take q.2.2.val).map Segment.position))
  · rintro ⟨h1, p1, k⟩ ⟨hk, hgp, hpp⟩
    simp only at hk hgp hpp ⊢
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
      have hrep : WordRep positions.val[k.val] pl[k.val] := by
        have := List.forall₂_iff_get.mp hpl
        exact this.2 k.val hkp hlt'
      have hl1 : h1.cells.val.length + 2 ≤ Usize.max := by
        have := hgp.2.2.1
        omega
      step with path_push_grew hI hgp.2.1 hl1 hpp (s := .Position positions.val[k.val])
        (g := .position pl[k.val]) (by simpa [SegRep] using hrep) as ⟨p2, h2, hg2, hp2⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, ?_, by omega⟩
      have hmap : (pl.take (k.val + 1)).map Segment.position =
          (pl.take k.val).map Segment.position ++ [Segment.position pl[k.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', List.map_append]
        simp
      rw [hk', hmap, ← List.append_assoc]
      exact hp2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = pl.length := by
        have := alloc.vec.Vec.len_val positions
        scalar_tac
      rw [this, List.take_length] at hpp
      rw [this] at hgp
      exact ⟨hgp, hpp⟩
  · exact ⟨hj, hg, hp⟩


theorem instArgs_snoc {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {a : List eval.heap.Arg} {b : List (Nat × Thunk)} (h : InstArgsRep nodes heap a b)
    {x : eval.heap.Arg} {l : Nat} {t : Thunk} (hl : NatRep x.label l)
    (ht : ThunkRep nodes heap x.thunk.val t) :
    InstArgsRep nodes heap (a ++ [x]) (b ++ [(l, t)]) := by
  induction a generalizing b with
  | nil => cases h; exact .cons hl ht .nil
  | cons y ys ih =>
    cases h with
    | cons hl' ht' hr => exact .cons hl' ht' (ih hr)

theorem instArgs_length {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {a : List eval.heap.Arg} {b : List (Nat × Thunk)} (h : InstArgsRep nodes heap a b) :
    a.length = b.length := by
  induction a generalizing b with
  | nil => cases h; rfl
  | cons y ys ih =>
    cases h with
    | cons hl ht hr => simp [ih hr]

theorem argsRep_forall₂ {nodes : List ir.program.Node} {xs : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes xs ars) :
    List.Forall₂ (fun (a : ir.program.Argument) (p : Nat × Expr) =>
      NatRep a.label p.1 ∧ ExprRep nodes a.expr.val p.2) xs ars := by
  induction xs generalizing ars with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | cons hl he hr => exact .cons ⟨hl, he⟩ (ih hr)

theorem apply_loop1_spec {nodes : List ir.program.Node} (heap0 : eval.heap.Heap)
    (frame : Usize) (args : Slice ir.program.Argument) (ars : List (Nat × Expr)) (Φ : Frame)
    (hprog : WfExprs nodes) (hlen : heap0.cells.val.length + args.val.length < Usize.max)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hars : ArgsRep nodes args.val ars)
    (heap : eval.heap.Heap) (arguments : alloc.vec.Vec eval.heap.Arg) (a : Usize)
    (ha : a.val ≤ args.val.length) (hg : Grew nodes heap0 heap a.val)
    (hth : InstArgsRep nodes heap arguments.val
      ((ars.take a.val).map fun x => (x.1, Thunk.pending x.2 Φ))) :
    eval.steps.step_apply_loop1 heap frame args arguments a ⦃ r =>
      Grew nodes heap0 r.1 args.val.length ∧
      InstArgsRep nodes r.1 r.2.val (ars.map fun x => (x.1, Thunk.pending x.2 Φ)) ⦄ := by
  have hfa := List.forall₂_iff_get.mp (argsRep_forall₂ hars)
  have hlen' : args.val.length = ars.length := hfa.1
  unfold eval.steps.step_apply_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.heap.Arg × Usize) =>
      args.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ args.val.length ∧ Grew nodes heap0 q.1 q.2.2.val ∧
      InstArgsRep nodes q.1 q.2.1.val
        ((ars.take q.2.2.val).map fun x => (x.1, Thunk.pending x.2 Φ)))
  · rintro ⟨hp, c, k⟩ ⟨hk, hgp, hc⟩
    simp only at hk hgp hc ⊢
    unfold eval.steps.step_apply_loop1.body
    dsimp only
    by_cases hlt : k < Slice.len args
    · have hlt' : k.val < args.val.length := by
        have := Slice.len_val args
        scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [Lemma.Link.typ_slice_index args k _ (List.getElem?_eq_getElem hlt')]
      simp only [bind_ok]
      have hkx : k.val < ars.length := by omega
      have hrel := hfa.2 k.val hlt' hkx
      have hl1 : hp.cells.val.length + 2 ≤ Usize.max := by have := hgp.2.2.1; omega
      have hΦ' := Lemma.Link.HeapSpec.heapExtends_frame hgp.1 hΦ
      have hpd := Lists.thunk_pending_spec hp args.val[k.val].expr frame ars[k.val].2 Φ hgp.2.1
        hprog hl1 hrel.2 hΦ'
      step with hpd as ⟨i3, h2, hg2, hpt⟩
      have hl3 : c.val.length < Usize.max := by
        have := instArgs_length hc
        simp only [List.length_map, List.length_take] at this
        omega
      step as ⟨c', hc'⟩
      step as ⟨k', hk'⟩
      have hg3 : Grew nodes heap0 h2 k'.val := by
        have := (hgp.trans hg2).mono (k := k.val + 1) (l := k'.val) (by omega)
        exact this
      refine ⟨by omega, hg3, ?_, by omega⟩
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
      exact ⟨hgp, hc⟩
  · exact ⟨ha, hg, hth⟩


/-- The rule of `apply`: what it makes and what it gives. -/
theorem step_apply_char {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    (heap : eval.heap.Heap) (place : eval.outcome.Place) (f n : Usize)
    (args : Slice ir.program.Argument) (fl nl : Nat) (ars : List (Nat × Expr)) (Φ : Frame)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hlen : heap.cells.val.length + args.val.length + Φ.positions.length + 4 < Usize.max)
    (hΦ : FrameRep nodes heap place.frame.val Φ)
    (hf : NatRep f fl) (hn : NatRep n nl) (hars : ArgsRep nodes args.val ars)
    (hal : args.val.length ≤ partRoom) :
    eval.steps.step_apply heap place f n args ⦃ r =>
      Grew nodes heap r.2 (3 + args.val.length + Φ.positions.length) ∧
      ∃ rs o, r.1 = .Done rs o ∧ DoneRep nodes r.2 rs o []
        (.val (.inst (.mk fl (Φ.instance.path ++ [.application nl] ++
          Φ.positions.map Segment.position)
          (ars.map fun a => (a.1, Thunk.pending a.2 Φ))))) ⦄ := by
  unfold eval.steps.step_apply
  step with gv_frame_instance hΦ as ⟨inst, hinst⟩
  step with gv_instance_path hinst as ⟨p0, hp0⟩
  step with path_push_grew hI hwf (by omega) hp0 (s := .Application n) (g := .application nl)
    (by simpa [SegRep] using hn) as ⟨p1, h1, hg1, hp1⟩
  have hΦ1 := Lemma.Link.HeapSpec.heapExtends_frame hg1.1 hΦ
  step with frame_positions_spec hg1.2.1 (by have := hg1.2.2.1; omega) hΦ1 as ⟨ps, hps⟩
  have hpl := hps.length_eq
  have hl1 : h1.cells.val.length ≤ heap.cells.val.length + 1 := hg1.2.2.1
  have hloop0 := apply_loop0_spec hI h1 ps Φ.positions hps (Φ.instance.path ++ [.application nl])
    (by omega) h1 p1 0#usize (by simp) ((Grew.refl hg1.2.1).mono (by simp)) (by simpa using hp1)
  step with hloop0 as ⟨h2, p2, hg2, hp2⟩
  have hΦ2 := Lemma.Link.HeapSpec.heapExtends_frame (HeapSpec.heapExtends_trans hg1.1 hg2.1) hΦ
  have hl2 : h2.cells.val.length ≤ h1.cells.val.length + Φ.positions.length := hg2.2.2.1
  have hloop1 := apply_loop1_spec h2 place.frame args ars Φ hprog (by omega) hΦ2 hars h2
    (alloc.vec.Vec.new eval.heap.Arg) 0#usize (by simp) ((Grew.refl hg2.2.1).mono (by simp))
    (by simpa [alloc.vec.Vec.new] using InstArgsRep.nil)
  step with hloop1 as ⟨h3, arguments, hg3, hargs⟩
  have hl3 : h3.cells.val.length ≤ h2.cells.val.length + args.val.length := hg3.2.2.1
  have hinst3 := Lemma.Link.HeapSpec.heapExtends_instance
    (HeapSpec.heapExtends_trans hg1.1 (HeapSpec.heapExtends_trans hg2.1 hg3.1)) hinst
  have hp3 := Lemma.Link.HeapSpec.pathRep_mono hg3.1 hp2
  have hal3 : arguments.val.length ≤ partRoom := by
    rw [instArgs_length hargs, List.length_map, ← (argsRep_forall₂ hars).length_eq]
    exact hal
  step with make_instance_grew hI hg3.2.1 (by omega) hf hp3 hargs hal3 as ⟨made, h4, hg4, hmade⟩
  have hl4 : h4.cells.val.length ≤ h3.cells.val.length + 1 := hg4.2.2.1
  step with Lists.value_inst_spec h4 made _ hg4.2.1 (by omega) hmade as ⟨v, h5, hg5, hv⟩
  have hl5 : h5.cells.val.length ≤ h4.cells.val.length + 1 := hg5.2.2.1
  have hgall : Grew nodes heap h5 (3 + args.val.length + Φ.positions.length) := by
    have := (((hg1.trans hg2).trans hg3).trans hg4).trans hg5
    exact this.mono (by omega)
  refine ⟨hgall, _, _, rfl, ?_, .val hv⟩
  simp [alloc.vec.Vec.new]

end Lemma.Link.Apply
