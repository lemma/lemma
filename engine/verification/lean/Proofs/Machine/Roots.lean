module
public import Proofs.Machine.RunPlace
public import Proofs.Machine.Intern
public import Proofs.Steps.GivenOps

/-! `Ctx::root_places` gives the places of the members of the root
definition at the root instance (`Ctx.RootPlace`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem make_instance_small {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hcs : CellsSmall heap) (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ InstanceRep nodes heap' id.val (.mk dl k []) ∧
      CellsSmall heap' := by
  obtain ⟨id, heap', hmk, hext, hlen, hwf, hrep, hsm⟩ := gv_make_instance_small hI hw hr hd hp
  exact ⟨id, heap', hmk, hext, hlen, hwf, hrep, hsm hcs⟩

theorem make_frame_small {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hcs : CellsSmall heap) (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ FrameRep nodes heap' id.val (.mk I [] ol) ∧
      CellsSmall heap' := by
  obtain ⟨id, heap', hmk, hext, hlen, hwf, hrep, hsm⟩ := gv_make_frame_small hI hw hr hi ho
  exact ⟨id, heap', hmk, hext, hlen, hwf, hrep, hsm hcs⟩

theorem member_place_spec {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {inst label expr : Usize} {I : Instance} {l : Nat} {e : Expr}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hcs : CellsSmall heap) (hi : InstanceRep nodes heap inst.val I) (hl : NatRep label l)
    (he : ExprRep nodes expr.val e) :
    eval.cells.member_place heap inst label expr ⦃ r => HeapExtends heap r.2 ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧ WfHeap nodes r.2 ∧
      CellsSmall r.2 ∧ PlaceRep nodes r.2 r.1 ⟨I.frame l, e⟩ ⦄ := by
  unfold eval.cells.member_place
  obtain ⟨id, heap', hmk, hext, hlen, hwf, hfr, hsm⟩ := make_frame_small hI hw hr hcs hi
    (o := some label) (ol := some l) hl
  rw [hmk]
  simp only [bind_ok]
  exact (spec_ok _).mpr ⟨hext, hlen, hwf, hsm, hfr, he⟩

theorem forall₂_get? {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (i : Nat) (x : β) (hx : l2[i]? = some x) :
    ∃ y, l1[i]? = some y ∧ R y x := by
  have hl := List.Forall₂.length_eq h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hi' : i < l1.length := by omega
  exact ⟨l1[i], List.getElem?_eq_getElem hi', (List.forall₂_iff_get.mp h).2 i hi' hi⟩

/-- The places of the members, as the Lean makes them. -/
def memberPlaces (I : Instance) (ms : List MemberDecl) : List Place :=
  ms.map fun m => ⟨I.frame m.label, m.expr⟩

theorem root_places_loop_spec {nodes : List ir.program.Node} (hI : GvInternAt nodes) {inst : Usize}
    {definition : ir.program.Definition} {D : Definition} {I : Instance}
    (hdef : List.Forall₂ (MemberRep nodes) definition.members.val D.members)
    {hs : eval.heap.Heap} (hroom : hs.cells.val.length + D.members.length + 1 < Usize.max)
    (heap : eval.heap.Heap) (places : alloc.vec.Vec eval.outcome.Place) (j : Usize)
    (hj : j.val ≤ D.members.length) (hext : HeapExtends hs heap)
    (hlen : heap.cells.val.length ≤ hs.cells.val.length + j.val)
    (hwf : WfHeap nodes heap) (hi : InstanceRep nodes heap inst.val I)
    (hcs' : CellsSmall heap) (hpl : List.Forall₂ (PlaceRep nodes heap) places.val
      (memberPlaces I (D.members.take j.val))) :
    eval.context.Ctx.root_places_loop heap inst definition.members places j ⦃ r =>
      HeapExtends hs r.2 ∧ r.2.cells.val.length ≤ hs.cells.val.length + D.members.length ∧
        WfHeap nodes r.2 ∧ CellsSmall r.2 ∧
        List.Forall₂ (PlaceRep nodes r.2) r.1.val (memberPlaces I D.members) ⦄ := by
  have hn : definition.members.val.length = D.members.length := List.Forall₂.length_eq hdef
  unfold eval.context.Ctx.root_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      D.members.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ D.members.length ∧ HeapExtends hs q.1 ∧
      q.1.cells.val.length ≤ hs.cells.val.length + q.2.2.val ∧ WfHeap nodes q.1 ∧
      CellsSmall q.1 ∧ InstanceRep nodes q.1 inst.val I ∧
      List.Forall₂ (PlaceRep nodes q.1) q.2.1.val
        (memberPlaces I (D.members.take q.2.2.val)))
  · rintro ⟨h, pl, k⟩ ⟨hk, hext', hlen', hwf', hcs'', hi', hpl'⟩
    simp only at hk hext' hlen' hwf' hcs'' hi' hpl' ⊢
    unfold eval.context.Ctx.root_places_loop.body
    by_cases hlt : k < alloc.vec.Vec.len definition.members
    · have hk' : k.val < D.members.length := by simp at hlt; omega
      simp only [hlt, ite_true]
      obtain ⟨d, hd⟩ : ∃ d, D.members[k.val]? = some d :=
        ⟨D.members[k.val], List.getElem?_eq_getElem hk'⟩
      obtain ⟨m, hm, hmd⟩ := forall₂_get? hdef k.val d hd
      have hm' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member)
          definition.members k = ok m := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hm]
      simp only [hm', bind_ok]
      have hroom' : h.cells.val.length + 2 ≤ Usize.max := by omega
      step with member_place_spec hI hwf' hroom' hcs'' hi' hmd.1 hmd.2.2.2 as ⟨p, heap1, hp1, hp2, hp3, hp3s, hp4⟩
      have hpllen : pl.val.length = k.val := by
        have := List.Forall₂.length_eq hpl'
        simp only [memberPlaces, List.length_map, List.length_take] at this
        omega
      step with alloc.vec.Vec.push_spec pl p (by omega) as ⟨pl1, hpl1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, HeapSpec.heapExtends_trans hext' hp1, by omega, hp3, hp3s, instanceMono hp1 hi', ?_, by omega⟩
      have hgood : memberPlaces I (D.members.take (k1.val)) =
          memberPlaces I (D.members.take k.val) ++ [⟨I.frame d.label, d.expr⟩] := by
        rw [hk1, List.take_add_one, hd]
        simp [memberPlaces]
      rw [hgood, hpl1]
      exact List.rel_append (placesMono hp1 hpl') (List.Forall₂.cons hp4 List.Forall₂.nil)
    · have hk' : D.members.length ≤ k.val := by simp at hlt; omega
      simp only [hlt, ite_false, spec_ok]
      have hkk : k.val = D.members.length := by omega
      rw [hkk, List.take_length] at hpl'
      exact ⟨hext', by omega, hwf', hcs'', hpl'⟩
  · exact ⟨hj, hext, hlen, hwf, hcs', hi, hpl⟩

theorem root_places_spec_ordered {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hrep : CtxRep ctx heap c) (hw : WfCtx ctx heap) (hcs : CellsSmall heap)
    (hroot : c.prog.root < c.prog.definitions.length)
    (hroom : ∀ D, c.prog.definitions[c.prog.root]? = some D →
      heap.cells.val.length + D.members.length + 2 < Usize.max) :
    eval.context.Ctx.root_places ctx heap ⦃ r => HeapExtends heap r.2 ∧
      WfHeap ctx.program.exprs.nodes.val r.2 ∧ CellsSmall r.2 ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        r.2.cells.val.length ≤ heap.cells.val.length + D.members.length + 1 ∧
        r.1.val.length = D.members.length) ∧
      ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) r.1.val ps ∧
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  obtain ⟨hdefs, -, hrt, -⟩ := hrep.1
  obtain ⟨D, hD⟩ : ∃ D, c.prog.definitions[c.prog.root]? = some D :=
    ⟨c.prog.definitions[c.prog.root], List.getElem?_eq_getElem hroot⟩
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hw.2.2.1
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hw.1.1
  have hroom' := hroom D hD
  unfold eval.context.Ctx.root_places alloc.vec.Vec.with_capacity
  have hp0 : PathRep heap (0#usize).val [] := PathRep.nil hwf.1
  obtain ⟨inst, heap1, hmk, hext1, hlen1, hwf1, hinst, hcs1⟩ :=
    make_instance_small hI hwf (by omega) hcs hrt hp0 (d := ctx.program.root)
  rw [hmk]
  simp only [bind_ok]
  obtain ⟨d1, hd1, hdr⟩ := forall₂_get? hdefs c.prog.root D hD
  have hdef : eval.context.Ctx.definition ctx ctx.program.root = ok (some d1) := by
    unfold eval.context.Ctx.definition
    have hlt : ctx.program.root < alloc.vec.Vec.len ctx.program.definitions := by
      have := (List.getElem?_eq_some_iff.mp hd1).1
      have h2 := hrt.1
      scalar_tac
    simp only [hlt, ite_true]
    have h2 := hrt.1
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h2, hd1]
  rw [hdef]
  simp only [bind_ok]
  have hloop := root_places_loop_spec hI (D := D) (I := .mk c.prog.root [] []) hdr.1
    (hs := heap1) (by omega) heap1 (alloc.vec.Vec.new eval.outcome.Place) 0#usize (by simp)
    (HeapSpec.heapExtends_refl _) (by simp) hwf1 (by simpa using hinst) hcs1 (by simp [memberPlaces])
  refine spec_mono hloop ?_
  rintro ⟨pls, heap2⟩ ⟨hx1, hxl, hx2, hx2s, hx3⟩
  refine ⟨HeapSpec.heapExtends_trans hext1 hx1, hx2, hx2s, ⟨D, hD, by omega, ?_⟩,
    memberPlaces (.mk c.prog.root [] []) D.members, hx3, ⟨D,hD,rfl⟩, fun π => ?_⟩
  · have := List.Forall₂.length_eq hx3
    simpa [memberPlaces] using this
  constructor
  · rintro ⟨D', m, hD', hm, rfl⟩
    rw [hD] at hD'
    cases hD'
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  · intro h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨D, m, hD, hm, rfl⟩

theorem root_places_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hrep : CtxRep ctx heap c) (hw : WfCtx ctx heap) (hcs : CellsSmall heap)
    (hroot : c.prog.root < c.prog.definitions.length)
    (hroom : ∀ D, c.prog.definitions[c.prog.root]? = some D →
      heap.cells.val.length + D.members.length + 2 < Usize.max) :
    eval.context.Ctx.root_places ctx heap ⦃ r => HeapExtends heap r.2 ∧
      WfHeap ctx.program.exprs.nodes.val r.2 ∧ CellsSmall r.2 ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        r.2.cells.val.length ≤ heap.cells.val.length + D.members.length + 1 ∧
        r.1.val.length = D.members.length) ∧
      ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) r.1.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  refine spec_mono (root_places_spec_ordered hrep hw hcs hroot hroom) ?_
  rintro r ⟨a,b,c,d,ps,rep,-,iff⟩
  exact ⟨a,b,c,d,ps,rep,iff⟩

end Lemma.Machine
