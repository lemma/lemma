module
public import Proofs.Machine.BodyWriter
public import Proofs.Machine.PlaceWriter
public import Proofs.Encode.IntakeParts
public import Proofs.Machine.PlacedSize
public import Proofs.Steps.ListsElement
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.ListsOperand

/-! The loops of `placed_from` that add places to the places found so far:
a list of places (`rule_places`, `add_value_places`), the parts of an expression in a frame, and the
body of a list operator in the frame of each element of its list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A place added to a set of places that stands for `psk`: the set stands for `psk`, or for `psk`
and the place after it. -/
theorem add_one_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {s : eval.machine.PlaceSet} {psk : List Place}
    (hs : PlaceSetRep nodes heap s psk) (hnd : psk.Nodup) {p : eval.outcome.Place} {q : Place}
    (hp : PlaceRep nodes heap p q) {B : Nat} (hB : B < Usize.max)
    (hcard : q ∉ psk → psk.length + 1 ≤ B) :
    directAdd s p ⦃ r =>
      ∃ ps', PlaceSetRep nodes heap r.2 ps' ∧ ps'.Nodup ∧ ∀ π, π ∈ ps' ↔ π ∈ psk ∨ π = q ⦄ := by
  refine spec_mono (placeSet_add_spec hn hw hs hp (fun h => by have := hcard h; omega)) ?_
  rintro r (⟨rfl, hin⟩ | ⟨-, hout, hr⟩)
  · refine ⟨psk, hs, hnd, fun π => ⟨Or.inl, ?_⟩⟩
    rintro (h | rfl)
    · exact h
    · exact hin
  · refine ⟨psk ++ [q], hr, scan_nodup_snoc hnd hout, fun π => ?_⟩
    simp

variable {M : Type} {bound : Nat}

/-- The loop of `rule_places` over the reads kept for the entry of a place: each place of `new`
that the set does not have, after its places. -/
theorem reads_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (writer : PlaceWriter M bound) (state : M) (live : writer.live state)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (places : eval.machine.PlaceSet)
    (new : alloc.vec.Vec eval.outcome.Place) {ps0 qs : List Place}
    (hps : PlaceSetRep nodes heap places ps0) (hnd : ps0.Nodup)
    (hqs : List.Forall₂ (PlaceRep nodes heap) new.val qs) {B : Nat} (hB : B < Usize.max)
    (budget : B ≤ bound)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ qs) → l.length ≤ B) :
    eval.machine.add_reads writer.table writer.slot places (alloc.vec.Vec.deref new) state ⦃ r =>
      writer.ResultOf r fun out => ∃ ps', PlaceSetRep nodes heap out ps' ∧ ps'.Nodup ∧ ∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ qs ⦄ := by
  have hql : new.val.length = qs.length := List.Forall₂.length_eq hqs
  unfold eval.machine.add_reads eval.machine.add_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.machine.PlaceSet × M × Usize) => qs.length - q.2.2.val)
    (inv := fun q => writer.live q.2.1 ∧ q.2.2.val ≤ qs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
        ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ π ∈ qs.take q.2.2.val)
  · rintro ⟨pl1, st, k⟩ ⟨active, hk, psk, hpsk, hndk, hmem⟩
    simp only at hk hpsk hndk hmem ⊢
    unfold eval.machine.add_reads_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ π ∈ qs := by
      intro π hπ
      rcases (hmem π).mp hπ with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_take h)
    by_cases hlt : k.val < qs.length
    · have hkl : k < Slice.len (alloc.vec.Vec.deref new) := by simpa [hql, deref_val] using hlt
      simp only [show ¬ _ ≤ k from not_le.mpr hkl, ite_false]
      obtain ⟨q, hq⟩ : ∃ q, qs[k.val]? = some q := ⟨qs[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨p, hp, hpq⟩ := scan_forall₂_get? hqs k.val q hq
      have hi : (alloc.vec.Vec.deref new).val[k.val]? = some p := by rwa [deref_val]
      simp only [HeapSpec.slice_index_ok hi, bind_ok]
      have hcq : q ∉ psk → psk.length + 1 ≤ B := by
        intro hout
        have := hcard (psk ++ [q]) (scan_nodup_snoc hndk hout) (by
          intro π hπ
          rcases List.mem_append.mp hπ with hπ | hπ
          · exact hsubk π hπ
          · simp only [List.mem_singleton] at hπ
            subst hπ
            exact Or.inr (List.mem_of_getElem? hq))
        simpa using this
      obtain ⟨⟨added,pl2⟩,call,ps',hps',hnd',hmem'⟩ :=
        spec_imp_exists (add_one_spec hn hw hpsk hndk hpq hB hcq)
      have small := (hcard psk hndk hsubk).trans budget
      refine spec_bind (writer.add active (by rwa [hpsk.1.length_eq])
        (by rw [tableHolds_length hpsk.2.1,List.length_map]) call) ?_
      rintro ⟨result,out,next⟩ post
      cases result
      case Err reason =>
        simp [PlaceWriter.ResultOf, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      obtain ⟨alive,rfl,rfl⟩ := post
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k1, hk1⟩
      have htake : qs.take k1.val = qs.take k.val ++ [q] := by
        rw [hk1, List.take_add_one, hq]; simp
      refine ⟨alive, by omega, ⟨ps', hps', hnd', fun π => ?_⟩, by omega⟩
      rw [hmem' π, hmem π, htake, List.mem_append, List.mem_singleton]
      tauto
    · have hkl : ¬ k < Slice.len (alloc.vec.Vec.deref new) := by simpa [hql, deref_val] using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok, PlaceWriter.ResultOf]
      have hkn : k.val = qs.length := by omega
      refine ⟨active, psk, hpsk, hndk, fun π => ?_⟩
      rw [hmem π, hkn, List.take_length]
  · exact ⟨live, by simp, ps0, hps, hnd, fun π => by simp⟩

/-- The loop over the parts of an expression in its frame, of `rule_places`. -/
theorem parts_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (writer : PlaceWriter M bound) (state : M) (live : writer.live state)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (frame : Usize) {Φ : Frame}
    (hΦ : FrameRep nodes heap frame.val Φ) (places : eval.machine.PlaceSet)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize) (view : ids parts = partsOutside node)
    {ps0 : List Place} {xs : List Expr}
    (hps : PlaceSetRep nodes heap places ps0) (hnd : ps0.Nodup)
    (hxs : List.Forall₂ (fun (j : Usize) x => ExprRep nodes j.val x) parts.val xs) {B : Nat}
    (hB : B < Usize.max)
    (budget : B ≤ bound)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ ∃ x ∈ xs, π = ⟨Φ, x⟩) →
      l.length ≤ B) :
    eval.machine.add_parts writer.table writer.slot places node frame parts.len state ⦃ r =>
      writer.ResultOf r fun out => ∃ ps', PlaceSetRep nodes heap out ps' ∧ ps'.Nodup ∧
        ∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ ∃ x ∈ xs, π = ⟨Φ, x⟩ ⦄ := by
  have hql : parts.val.length = xs.length := List.Forall₂.length_eq hxs
  unfold eval.machine.add_parts eval.machine.add_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.machine.PlaceSet × M × Usize) => xs.length - q.2.2.val)
    (inv := fun q => writer.live q.2.1 ∧ q.2.2.val ≤ xs.length ∧ ∃ psk, PlaceSetRep nodes heap q.1 psk ∧ psk.Nodup ∧
        ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ∃ x ∈ xs.take q.2.2.val, π = ⟨Φ, x⟩)
  · rintro ⟨pl1, st, k⟩ ⟨active, hk, psk, hpsk, hndk, hmem⟩
    simp only at hk hpsk hndk hmem ⊢
    unfold eval.machine.add_parts_loop.body
    have hsubk : ∀ π ∈ psk, π ∈ ps0 ∨ ∃ x ∈ xs, π = ⟨Φ, x⟩ := by
      intro π hπ
      rcases (hmem π).mp hπ with h | ⟨x, hx, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_of_mem_take hx, h⟩
    by_cases hlt : k.val < xs.length
    · have hkl : k < alloc.vec.Vec.len parts := by simpa [hql] using hlt
      simp only [show ¬ _ ≤ k from not_le.mpr hkl, ite_false]
      obtain ⟨x, hx⟩ : ∃ x, xs[k.val]? = some x := ⟨xs[k.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨j, hj, hjx⟩ := scan_forall₂_get? hxs k.val x hx
      simp only [Encode.outside_read view k hj, bind_ok]
      have hpq : PlaceRep nodes heap { frame := frame, expr := j } ⟨Φ, x⟩ := ⟨hΦ, hjx⟩
      have hcq : (⟨Φ, x⟩ : Place) ∉ psk → psk.length + 1 ≤ B := by
        intro hout
        have := hcard (psk ++ [⟨Φ, x⟩]) (scan_nodup_snoc hndk hout) (by
          intro π hπ
          rcases List.mem_append.mp hπ with hπ | hπ
          · exact hsubk π hπ
          · simp only [List.mem_singleton] at hπ
            exact Or.inr ⟨x, List.mem_of_getElem? hx, hπ⟩)
        simpa using this
      obtain ⟨⟨added,pl2⟩,call,ps',hps',hnd',hmem'⟩ :=
        spec_imp_exists (add_one_spec hn hw hpsk hndk hpq hB hcq)
      have small := (hcard psk hndk hsubk).trans budget
      refine spec_bind (writer.add active (by rwa [hpsk.1.length_eq])
        (by rw [tableHolds_length hpsk.2.1,List.length_map]) call) ?_
      rintro ⟨result,out,next⟩ post
      cases result
      case Err reason =>
        simp [PlaceWriter.ResultOf, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      obtain ⟨alive,rfl,rfl⟩ := post
      simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k1, hk1⟩
      have htake : xs.take k1.val = xs.take k.val ++ [x] := by
        rw [hk1, List.take_add_one, hx]; simp
      refine ⟨alive, by omega, ⟨ps', hps', hnd', fun π => ?_⟩, by omega⟩
      rw [hmem' π, hmem π, htake]
      constructor
      · rintro ((h | ⟨y, hy, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_append_left _ hy, h⟩
        · exact Or.inr ⟨x, List.mem_append_right _ (List.mem_singleton_self x), h⟩
      · rintro (h | ⟨y, hy, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_append.mp hy with hy | hy
          · exact Or.inl (Or.inr ⟨y, hy, h⟩)
          · simp only [List.mem_singleton] at hy
            subst hy
            exact Or.inr h
    · have hkl : ¬ k < alloc.vec.Vec.len parts := by simpa [hql] using hlt
      simp only [le_of_not_gt hkl, ite_true, spec_ok, PlaceWriter.ResultOf]
      have hkn : k.val = xs.length := by omega
      refine ⟨active, psk, hpsk, hndk, fun π => ?_⟩
      rw [hmem π, hkn, List.take_length]
  · exact ⟨live, by simp, ps0, hps, hnd, fun π => by simp⟩

/-- The places of the body of a list operator in the frame of each element of its list, before the
`j`-th element. -/
def ElemPlaces (Φ : Frame) (e b : Expr) (ts : List Thunk) (j : Nat) (π : Place) : Prop :=
  ∃ k t, k < j ∧ ts[k]? = some t ∧ π = ⟨Φ.extend e t (k + 1), b⟩

/-- The loop over the elements of the list of a list operator, of `add_element_places`: at most
three cells for each element. -/
theorem element_loop_spec {nodes : List ir.program.Node} (hn : WfExprs nodes)
    (heap : eval.heap.Heap) (frame op b v n : Usize) {Φ : Frame} {e B : Expr} {w : Value}
    {ts : List Thunk} (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap nodes heap)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes op.val e)
    (hb : ExprRep nodes b.val B) (hv : ValueRep nodes heap v.val w)
    (hts : w.asList? = some ts) (hnl : n.val = ts.length)
    (hroom : heap.cells.val.length + 3 * ts.length + 3 < Usize.max)
    (hps : PlaceSetRep nodes heap places ps0) (hnd : ps0.Nodup)
    (hpsroom : ps0.length + ts.length < Usize.max)
    (writer : BodyWriter M (heap.cells.val.length + 3 * ts.length) (ps0.length + ts.length))
    (state : M) (live : writer.live state) :
    eval.machine.add_bodies_loop writer.rows writer.table writer.slot heap places
        ⟨frame,op⟩ b v n state 0#usize ⦃ z => writer.Returns z fun r =>
      Grew nodes heap r.1 (3 * ts.length) ∧
      ∃ ps', PlaceSetRep nodes r.1 r.2 ps' ∧ ps'.Nodup ∧ ps'.length ≤ ps0.length + ts.length ∧
        ∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ ElemPlaces Φ e B ts ts.length π ⦄ := by
  unfold eval.machine.add_bodies_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.machine.PlaceSet × M × Usize) =>
      ts.length - q.2.2.2.val)
    (inv := fun q => writer.live q.2.2.1 ∧ q.2.2.2.val ≤ ts.length ∧ Grew nodes heap q.1 (3 * q.2.2.2.val) ∧
      ∃ psk, PlaceSetRep nodes q.1 q.2.1 psk ∧ psk.Nodup ∧ psk.length ≤ ps0.length + q.2.2.2.val ∧
        ∀ π, π ∈ psk ↔ π ∈ ps0 ∨ ElemPlaces Φ e B ts q.2.2.2.val π)
  · rintro ⟨h1, pl1, host, k⟩ ⟨active,hk, hg1, psk, hpsk, hndk, hpskl, hmem⟩
    simp only at active hk hg1 hpsk hndk hpskl hmem ⊢
    unfold eval.machine.add_bodies_loop.body
    have hext1 := hg1.1
    have hw1 := hg1.2.1
    have hl1 : h1.cells.val.length ≤ heap.cells.val.length + 3 * k.val := hg1.2.2.1
    by_cases hlt : k.val < ts.length
    · have hkl : k < n := by
        have : k.val < n.val := by omega
        exact this
      simp only [not_le.mpr hkl, ite_false]
      have hv1 := Lemma.Link.HeapSpec.heapExtends_value hext1 hv
      obtain ⟨⟨t,h2⟩,pick,hg2,ht2⟩ := spec_imp_exists (element_spec h1 v k w ts hw1 (by omega) hv1 hts hlt)
      dsimp only at hg2 ht2
      obtain ⟨k1,inc,eq⟩ := HeapSpec.usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      have hk1 : k1.val = k.val + 1 := by rw [eq]; simp
      have hext2 := hg2.1
      have hl2 : h2.cells.val.length ≤ h1.cells.val.length + 2 := hg2.2.2.1
      have hΦ2 := Lemma.Link.HeapSpec.heapExtends_frame (HeapSpec.heapExtends_trans hext1 hext2) hΦ
      have hk1n : WordRep k1 (k.val + 1) := hk1 ▸ WordRep.of_val k1
      obtain ⟨⟨f,h3⟩,made,hg3,hf3⟩ := spec_imp_exists
        (frame_extend_spec h2 frame op t k1 Φ e ts[k.val] (k.val + 1) hg2.2.1 hn (by omega)
          hΦ2 hop ht2 hk1n)
      dsimp only at hg3 hf3
      have bound : eval.reads.element_place h2 op frame t k1 b = ok (⟨f,b⟩,h3) := by
        simp [eval.reads.element_place,made]
      refine spec_bind (writer.body (p := ⟨frame,op⟩) active hw1 (by omega) (by omega)
        (HeapSpec.heapExtends_frame hext1 hΦ) hv1 hts hlt pick inc bound) ?_
      rintro ⟨result,dst,mid⟩ post
      cases result
      case Err =>
        simp [SweepWriter.Returns,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      rename_i pair
      obtain ⟨granted,eq,same⟩ := post
      dsimp only at same granted
      subst pair dst
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

      have hext3 := hg3.1
      have hw3 := hg3.2.1
      have hl3 : h3.cells.val.length ≤ h2.cells.val.length + 1 := hg3.2.2.1
      have hext13 : HeapExtends h1 h3 := HeapSpec.heapExtends_trans hext2 hext3
      have hpsk3 := placeSetRep_mono hext13 hpsk
      have hp3 : PlaceRep nodes h3 { frame := f, expr := b }
          ⟨Φ.extend e ts[k.val] (k.val + 1), B⟩ := ⟨hf3, hb⟩
      have hcq : (⟨Φ.extend e ts[k.val] (k.val + 1), B⟩ : Place) ∉ psk →
          psk.length + 1 ≤ ps0.length + ts.length := fun _ => by omega
      obtain ⟨⟨added,pl2⟩,call,ps',hps',hnd',hmem'⟩ :=
        spec_imp_exists (add_one_spec hn hw3 hpsk3 hndk hp3 hpsroom hcq)
      dsimp only at hps'
      have few : pl1.places.val.length ≤ ps0.length + ts.length := by
        rw [List.Forall₂.length_eq hpsk.1]; omega
      refine spec_bind (writer.add granted few (by rw [tableHolds_length hpsk.2.1,List.length_map]) call) ?_
      rintro ⟨result,found,next⟩ post
      cases result
      case Err =>
        simp [SweepWriter.Returns,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      obtain ⟨alive,_,same⟩ := post
      dsimp only at same alive
      subst found
      simp only [uncurry,bind_ok,spec_ok]

      have hps'l : ps'.length ≤ psk.length + 1 := by
        have := nodup_length_le_add (a := psk)
          (b := [(⟨Φ.extend e ts[k.val] (k.val + 1), B⟩ : Place)]) hnd'
          (fun π hπ => by
            rcases (hmem' π).mp hπ with h | h
            · exact Or.inl h
            · exact Or.inr (by simp [h]))
        simpa using this
      have hg13 : Grew nodes heap h3 (3 * k1.val) :=
        ((hg1.trans hg2).trans hg3).mono (by rw [hk1]; omega)
      have hnew : ∀ π, ElemPlaces Φ e B ts k1.val π ↔
          ElemPlaces Φ e B ts k.val π ∨ π = ⟨Φ.extend e ts[k.val] (k.val + 1), B⟩ := by
        intro π
        constructor
        · rintro ⟨k', t', hk', ht', rfl⟩
          by_cases hkk : k' < k.val
          · exact Or.inl ⟨k', t', hkk, ht', rfl⟩
          · have hkk' : k' = k.val := by omega
            subst hkk'
            rw [List.getElem?_eq_getElem hlt] at ht'
            cases ht'
            exact Or.inr rfl
        · rintro (⟨k', t', hk', ht', rfl⟩ | rfl)
          · exact ⟨k', t', by omega, ht', rfl⟩
          · exact ⟨k.val, ts[k.val], by omega, List.getElem?_eq_getElem hlt, rfl⟩
      refine ⟨⟨alive, by omega, hg13, ⟨ps', hps', hnd', by omega, fun π => ?_⟩⟩, by omega⟩
      rw [hmem' π, hmem π, hnew π]
      exact or_assoc
    · have hkl : ¬ k < n := by
        intro h
        have : k.val < n.val := h
        omega
      simp only [le_of_not_gt hkl, ite_true, spec_ok, SweepWriter.Returns]
      have hkn : k.val = ts.length := by omega
      rw [hkn] at hg1 hmem hpskl
      exact ⟨active,hg1, psk, hpsk, hndk, hpskl, hmem⟩
  · refine ⟨live,by simp, (Grew.refl hw).mono (by simp), ps0, hps, hnd, by simp, fun π => ?_⟩
    simp only [ElemPlaces]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨k, t, hk, -⟩)
      · exact h
      · simp at hk

end Lemma.Machine
