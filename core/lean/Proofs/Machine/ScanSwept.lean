module
public import Proofs.Machine.ScanWith

/-! Package M3 (the sweep scan): `with_member_places` of an instance of a definition of the
program, and the loop of `swept_by_value` over the instances. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem with_member_places_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val) {P : Program}
    (hp : ProgramRep ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (heap : eval.heap.Heap) (found : alloc.vec.Vec eval.outcome.Place) (inst : Usize)
    {J : Instance} {D : Definition} {ps0 : List Place}
    (hD : P.definitions[J.definition]? = some D)
    (hw : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap.cells.val inst.val J)
    (hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) found.val ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) →
      l.length ≤ ps0.length + Bd) :
    eval.machine.with_member_places ctx heap found inst ⦃ r =>
      ∃ ps', List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.cells.val) r.1.val ps' ∧
        ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) ∧
        HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧
        CellsSmall r.2 ∧ r.2.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  unfold eval.machine.with_member_places
  step with gv_instance_definition hi as ⟨d, hd⟩
  step with scan_ctx_definition hp hd hD as ⟨o, rd, ho, hrd⟩
  subst ho
  simp only
  exact wmp_loop_spec hI hrd.1 hn heap found hw hcs hi hps hnd hBd hBp hcard

/-- The places of the members of the instance that a cell of the heap is. -/
def InstPlaces (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (P : Program)
    (y : Usize) (π : Place) : Prop :=
  ∃ (J : Instance) (D : Definition), InstanceRep nodes cells y.val J ∧
    P.definitions[J.definition]? = some D ∧ π ∈ memberPlacesS J D.members

theorem instPlaces_iff {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {P : Program}
    {y : Usize} {J : Instance} {D : Definition} (hy : InstanceRep nodes cells y.val J)
    (hD : P.definitions[J.definition]? = some D) {π : Place} :
    InstPlaces nodes cells P y π ↔ π ∈ memberPlacesS J D.members := by
  constructor
  · rintro ⟨J', D', hJ', hD', hm⟩
    have hJJ : J' = J := instanceFun hJ' J hy
    subst hJJ
    rw [hD] at hD'
    cases hD'
    exact hm
  · intro hm
    exact ⟨J, D, hy, hD, hm⟩

theorem swept_loop_spec {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val) {P : Program}
    (hp : ProgramRep ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (heap0 : eval.heap.Heap) (v : alloc.vec.Vec Usize) (places : alloc.vec.Vec eval.outcome.Place)
    {ps0 : List Place} (hw : WfHeap ctx.program.exprs.nodes.val heap0.cells.val)
    (hcs : CellsSmall heap0)
    (hv : ∀ y ∈ v.val, ∃ (J : Instance) (D : Definition),
      InstanceRep ctx.program.exprs.nodes.val heap0.cells.val y.val J ∧
      P.definitions[J.definition]? = some D)
    (hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0.cells.val) places.val ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap0.cells.val.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup →
      (∀ π ∈ l, π ∈ ps0 ∨ ∃ y ∈ v.val, InstPlaces ctx.program.exprs.nodes.val heap0.cells.val P y π) →
      l.length ≤ Bd) :
    eval.machine.swept_by_value_loop ctx heap0 v places 0#usize ⦃ r =>
      ∃ ps', List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.cells.val) r.1.val ps' ∧
        ps'.Nodup ∧
        (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ ∃ y ∈ v.val,
          InstPlaces ctx.program.exprs.nodes.val heap0.cells.val P y π) ∧
        HeapExtends heap0 r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧
        CellsSmall r.2 ∧ r.2.cells.val.length ≤ heap0.cells.val.length + Bd ⦄ := by
  unfold eval.machine.swept_by_value_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      v.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ v.val.length ∧ HeapExtends heap0 q.1 ∧
      WfHeap ctx.program.exprs.nodes.val q.1.cells.val ∧ CellsSmall q.1 ∧
      ∃ psk, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1.cells.val) q.2.1.val psk ∧
        psk.Nodup ∧
        (∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ y ∈ v.val.take q.2.2.val,
          InstPlaces ctx.program.exprs.nodes.val heap0.cells.val P y π) ∧
        q.1.cells.val.length + ps0.length ≤ heap0.cells.val.length + psk.length)
  · rintro ⟨h1, pl1, k⟩ ⟨hk, hext1, hw1, hcs1, psk, hpsk, hndk, hmem, hlenk⟩
    simp only at hk hext1 hw1 hcs1 hpsk hndk hmem hlenk ⊢
    unfold eval.machine.swept_by_value_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ ∃ y ∈ v.val,
        InstPlaces ctx.program.exprs.nodes.val heap0.cells.val P y π := by
      intro π hπ
      rcases (hmem π).mp hπ with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_of_mem_take hy, h⟩
    have hpskle : psk.length ≤ Bd := hcard psk hndk hsubk
    by_cases hlt : k.val < v.val.length
    · have hkl : k < alloc.vec.Vec.len v := by simpa using hlt
      simp only [hkl, ite_true]
      obtain ⟨y, hy⟩ : ∃ y, v.val[k.val]? = some y := ⟨v.val[k.val], List.getElem?_eq_getElem hlt⟩
      have hymem : y ∈ v.val := List.mem_of_getElem? hy
      simp only [scan_vec_index_ok _ _ _ hy, bind_ok]
      obtain ⟨J, D, hyJ, hD⟩ := hv y hymem
      have hyJ1 : InstanceRep ctx.program.exprs.nodes.val h1.cells.val y.val J :=
        Lists.instanceMono hext1 hyJ
      have hcard' : ∀ l : List Place, l.Nodup →
          (∀ π ∈ l, π ∈ psk ∨ π ∈ memberPlacesS J D.members) →
          l.length ≤ psk.length + (Bd - psk.length) := by
        intro l hl hsub
        have := hcard l hl (fun π hπ => by
          rcases hsub π hπ with h | h
          · exact hsubk π h
          · exact Or.inr ⟨y, hymem, (instPlaces_iff hyJ hD).mpr h⟩)
        omega
      step with with_member_places_spec hI hp hn h1 pl1 y hD hw1 hcs1 hyJ1 hpsk hndk
        (Bd := Bd - psk.length) (by omega) (by omega) hcard' as
        ⟨pl2, h2, ps', hps', hnd', hmem', hext12, hw2, hcs2, hlen2⟩
      step as ⟨k1, hk1⟩
      have htake : v.val.take k1.val = v.val.take k.val ++ [y] := by
        rw [hk1, List.take_add_one, hy]; simp
      refine ⟨by omega, List.IsPrefix.trans hext1 hext12, hw2, hcs2, ⟨ps', hps', hnd', fun π => ?_,
        by omega⟩, by omega⟩
      rw [hmem' π, hmem π, htake]
      constructor
      · intro h
        rcases h with (h | ⟨y', hy', h⟩) | h
        · exact Or.inl h
        · exact Or.inr ⟨y', List.mem_append_left _ hy', h⟩
        · exact Or.inr ⟨y, List.mem_append_right _ (by simp), (instPlaces_iff hyJ hD).mpr h⟩
      · intro h
        rcases h with h | ⟨y', hy', h⟩
        · exact Or.inl (Or.inl h)
        · rcases List.mem_append.mp hy' with hy' | hy'
          · exact Or.inl (Or.inr ⟨y', hy', h⟩)
          · simp only [List.mem_singleton] at hy'
            subst hy'
            exact Or.inr ((instPlaces_iff hyJ hD).mp h)
    · have hkl : ¬ k < alloc.vec.Vec.len v := by simpa using hlt
      simp only [hkl, ite_false, spec_ok]
      have hkn : k.val = v.val.length := by omega
      refine ⟨psk, hpsk, hndk, fun π => ?_, hext1, hw1, hcs1, by omega⟩
      rw [hmem π, hkn, List.take_length]
  · refine ⟨by simp, List.prefix_refl _, hw, hcs, ⟨ps0, hps, hnd, fun π => ?_, by simp⟩⟩
    simp

end Lemma.Machine
