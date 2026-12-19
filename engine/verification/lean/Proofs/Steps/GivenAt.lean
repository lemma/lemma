module
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenOps
public import Proofs.Steps.HeapReads

/-! The parts of a key by position, and the loop that appends the places that a thunk read to the
places read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The part of the key at a position, and the rest of the key. -/
theorem gv_seg_split {segs : List eval.heap.Seg} {k pre rest : Key}
    (hs : List.Forall₂ SegRep segs k) (hk : k = pre ++ rest) {i : Nat} (hi : pre.length = i) :
    (rest = [] ∧ segs.length = i) ∨
      ∃ (s : eval.heap.Seg) (g : Segment) (rest' : Key), segs[i]? = some s ∧ SegRep s g ∧
        rest = g :: rest' ∧ ∃ rest'' , rest'' = rest' := by
  have hlen := hs.length_eq
  have h1 := given_forall₂_getElem? hs i
  subst hk
  cases rest with
  | nil => left; simp at hlen; exact ⟨rfl, by omega⟩
  | cons g rest' =>
    right
    have hg : (pre ++ g :: rest')[i]? = some g := by
      rw [List.getElem?_append_right (by omega)]; simp [hi]
    rw [hg] at h1
    cases hsi : segs[i]? with
    | none => rw [hsi] at h1; simp at h1
    | some s =>
      rw [hsi] at h1
      exact ⟨s, g, rest', rfl, h1, rfl, rest', rfl⟩

theorem gv_index_ok {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

/-- The loop that appends the places that a thunk read to the places read. -/
theorem gv_places_loop (reads rt : alloc.vec.Vec eval.outcome.Place) (r : Usize)
    (hr : r.val ≤ rt.val.length) (hroom : reads.val.length + (rt.val.length - r.val) ≤ Usize.max) :
    eval.given.reads_amount_loop0_loop0 reads rt r ⦃ out => out.val = reads.val ++ rt.val.drop r.val ⦄ := by
  unfold eval.given.reads_amount_loop0_loop0 eval.given.reads_amount_loop0_loop0.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) =>
      rt.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rt.val.length ∧
      q.1.val.length + (rt.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ rt.val.drop q.2.val = reads.val ++ rt.val.drop r.val)
  · rintro ⟨rd, j⟩ ⟨hj, hl, he⟩
    simp only at hj hl he ⊢
    by_cases hlt : j.val < rt.val.length
    · have hcmp : j < alloc.vec.Vec.len rt := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : rt.val[j.val]? = some rt.val[j.val] := List.getElem?_eq_getElem hlt
      rw [gv_index_ok hx]
      simp only [bind_ok]
      have hpush : rd.val.length < Usize.max := by omega
      step as ⟨rd1, hrd1⟩
      step as ⟨j1, hj1⟩
      have hl1 : rd1.val.length = rd.val.length + 1 := by rw [hrd1]; simp
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hrd1, ← he, hj1]
      have : rt.val.drop j.val = rt.val[j.val] :: rt.val.drop (j.val + 1) := by
        exact List.drop_eq_getElem_cons hlt
      rw [this]; simp
    · have hcmp : ¬ (j < alloc.vec.Vec.len rt) := by simp [alloc.vec.Vec.len]; scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = rt.val.length := by omega
      rw [← he, this]; simp
  · exact ⟨hr, by omega, rfl⟩

/-- Places appended to places. -/
theorem extend_places_spec (v : alloc.vec.Vec eval.outcome.Place) (s : Slice eval.outcome.Place)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice eval.outcome.Place.Insts.CoreCloneClone v s
      ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := eval.outcome.Place.Insts.CoreCloneClone.clone) (l := s.val)
    (fun x _ => rfl)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

/-- `copy_places` gives the places it is given. -/
theorem copy_places_spec (places : Slice eval.outcome.Place) :
    eval.reads.copy_places places ⦃ r => r.val = places.val ⦄ := by
  unfold eval.reads.copy_places eval.reads.copy_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => places.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ places.val.length ∧ q.1.val = places.val.take q.2.val)
  · rintro ⟨cp, i⟩ ⟨hi, hcp⟩
    dsimp only at hi hcp ⊢
    unfold eval.reads.copy_places_loop.body
    have hlen : (Slice.len places).val = places.val.length := Slice.len_val places
    by_cases hlt : i < Slice.len places
    · have hlt' : i.val < places.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      rw [HeapSpec.slice_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cp
        places.val[i.val] (by rw [hcp]; simp; scalar_tac))
      rw [hv, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      rw [hi1, bind_ok, spec_ok]
      dsimp only
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvv, hcp, hi1', List.take_add_one, List.getElem?_eq_getElem hlt']
      rfl
    · have hge : i.val = places.val.length := by
        have : ¬ i.val < (Slice.len places).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hcp, hge, List.take_length]
  · exact ⟨by simp, by simp⟩

/-- A key is no longer than the id of its cell in a well formed heap. -/
theorem pathRep_length_le {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {k : Key} (h : PathRep heap i k) : k.length ≤ i := by
  induction h with
  | nil => simp
  | @push i p s k g hc hp hs ih =>
    have := hw.2.1 _ _ hc p.val (by simp [cellParts])
    simp only [List.length_append, List.length_singleton]
    omega

end Lemma.Link
